/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
import WowiiWave9Proofs

/-!
# Written on the Wall II: Complete `0`-Placeholder Solution Module (`Solution.lean`)

Matches `Challenge.lean` declaration-for-declaration and discharges all six target theorems
(`conjecture255.variants.fixed_total_domination_sharp`, `conjecture95`, `conjecture104`,
`conjecture105`, `conjecture110`, and `conjecture447b`) via `WowiiWave9Proofs`.
-/

@[expose] public section

namespace SimpleGraph

section Domination

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

end Domination

section Independence

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- A vertex set is 2-independent when its induced graph has maximum degree
at most one. -/
def IsTwoIndependent (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ 1

/-- Maximum cardinality of a 2-independent vertex set. -/
noncomputable def alphaTwo (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  open scoped Classical in
  (Finset.univ.powerset.filter fun S => IsTwoIndependent G S).sup Finset.card

end Independence

section InducedTreesAndForests

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`.
A tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

end InducedTreesAndForests

section InducedPaths

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: The number of vertices of a largest induced path of the graph. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

end InducedPaths

section ResidueAndAnnihilation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Performs one step of the Havel-Hakimi reduction on a descending degree sequence. -/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    let (to_decrement, remaining) := rest.splitAt d
    let decremented := to_decrement.map (· - 1)
    (decremented ++ remaining).mergeSort (· ≥ ·)

/-- Structural fuel-bounded Havel-Hakimi reduction (`havelHakimiStep` drops length by `1` each step). -/
def residueFuel : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, 0 :: s => 1 + s.length
  | fuel + 1, (k + 1) :: rest => residueFuel fuel (havelHakimiStep ((k + 1) :: rest))

/-- Auxiliary recursive Havel-Hakimi residue calculation (`l.length` steps suffice since each step
strictly reduces the list length by `1`). -/
def residueAux (l : List ℕ) : ℕ :=
  residueFuel l.length l

/-- Computes the Havel-Hakimi residue of a graph `G`. -/
noncomputable def residue (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The annihilation number of a graph: the largest number of degrees that can be added
together without going over the total number of edges of that graph. -/
def annihilationNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI limit := G.edgeFinset.card
  Finset.Iic (degreeMultiset G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card

end ResidueAndAnnihilation

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture255

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maximum of `|N(e)|` over the edges `e = uv` of `G`, where `N(e) = N(u) ∪ N(v)` is the
union of the open neighborhoods of the two ends (WOWII definition 28). -/
def maxEdgeNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).sup
    fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card

/--
The constant `t/(t-1)` of `conjecture255.variants.fixed_total_domination` is best possible
for every `t ≥ 2`: for every `c > t/(t-1)` there is a connected graph `G` with
`γ_t(G) = t` and `γ_t(G) · max_e |N(e)| < c |C|`.
-/
theorem conjecture255.variants.fixed_total_domination_sharp
    (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : (t : ℝ) / ((t : ℝ) - 1) < c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.Connected ∧ G.totalDominationNumber = t ∧
        (t * maxEdgeNeighborhood G : ℝ) < c * G.center.ncard := by
  exact WowiiWave9Proofs.conjecture255_sharp_proof
    (fun {V} [_] [_] (G : SimpleGraph V) => G.totalDominationNumber)
    (fun {V} [_] [_] (G : SimpleGraph V) (m : ℕ) ⟨D, hcard, hdom⟩ hlow => le_antisymm
      (Nat.sInf_le ⟨D, ⟨fun v => by
        obtain ⟨w, hw, ha⟩ := hdom v; exact ⟨w, Finset.mem_coe.mpr hw, ha⟩, hcard⟩⟩)
      (le_csInf ⟨m, D, ⟨fun v => by
        obtain ⟨w, hw, ha⟩ := hdom v; exact ⟨w, Finset.mem_coe.mpr hw, ha⟩, hcard⟩⟩
        (fun b ⟨D', hD'⟩ => hD'.card_eq ▸ hlow D' (fun v => by
          obtain ⟨w, hw, ha⟩ := hD'.isTotalDominating v
          exact ⟨w, Finset.mem_coe.mp hw, ha⟩))))
    t ht c hc

end WrittenOnTheWallII.GraphConjecture255

namespace WrittenOnTheWallII.GraphConjecture95

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 95 claims that for a simple connected graph `G`,
`α(G) ≤ ⌈f(G) - ln path(G)⌉`, where `α(G)` is the independence number, `f(G)` is the order of a
largest induced forest, and `path(G)` is the order of a largest induced path.
-/
theorem conjecture95 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := by
  exact WowiiWave9Proofs.conjecture95_proof

end WrittenOnTheWallII.GraphConjecture95

namespace WrittenOnTheWallII.GraphConjecture104

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 104 claims that for a simple connected graph `G` on at least two vertices,
`α(G) ≤ rad(G) + λ_max(G) + |N_{Gᶜ}(S) \ S| - 1`.
-/
theorem conjecture104 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.minDegree
      let NS := Finset.univ.filter fun v => ∃ u ∈ S, Gᶜ.Adj u v
      (G.indepNum : ℤ) ≤
        G.radius.toNat + Finset.univ.sup (fun v => indepNeighborsCard G v) + (NS \ S).card - 1 := by
  exact WowiiWave9Proofs.conjecture104_proof

end WrittenOnTheWallII.GraphConjecture104

namespace WrittenOnTheWallII.GraphConjecture105

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 105 claims that for a simple connected graph `G` on at least two vertices,
`α(G) ≤ tree(G) √γ(G) - 1`.
-/
theorem conjecture105 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℝ) ≤ G.largestInducedTreeSize * Real.sqrt G.dominationNumber - 1 := by
  exact WowiiWave9Proofs.conjecture105_proof
    (fun G D hD => Nat.sInf_le ⟨D, ⟨fun v => by
      rcases hD v with hv | ⟨w, hw, ha⟩
      · exact Or.inl (Finset.mem_coe.mpr hv)
      · exact Or.inr ⟨w, Finset.mem_coe.mpr hw, ha⟩, rfl⟩⟩)

end WrittenOnTheWallII.GraphConjecture105

namespace WrittenOnTheWallII.GraphConjecture110

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 110 claims that for a simple connected graph `G` on at least two vertices,
`α(G) ≤ ⌊(residue(G) + 1) λ_avg(G) - 1⌋`.
-/
theorem conjecture110 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) ≤ ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := by
  have hfuel : ∀ (fuel : ℕ) (l : List ℕ),
      SimpleGraph.residueFuel fuel l = WowiiWave9Proofs.residueFuelMirror fuel l := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
      intro l
      cases l with
      | nil => rfl
      | cons d rest =>
        cases d with
        | zero => rfl
        | succ k => exact ih (SimpleGraph.havelHakimiStep ((k + 1) :: rest))
  intro hAll
  refine WowiiWave9Proofs.conjecture110_proof (fun α _ _ _ G _ hG => ?_)
  have h := hAll α G hG
  have hr : SimpleGraph.residue G = WowiiWave9Proofs.residueMirror G := hfuel _ _
  rw [hr] at h
  exact h

end WrittenOnTheWallII.GraphConjecture110

namespace WrittenOnTheWallII.GraphConjecture447b

open SimpleGraph

/--
WOWII Conjecture 447b claims that for a connected graph `G` on `n > 3` vertices,
`α₂(G) ≤ A(G) + ⌊residue(G) / 2⌋`.
-/
theorem conjecture447b :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      G.alphaTwo ≤ G.annihilationNumber + G.residue / 2 := by
  have hfuel : ∀ (fuel : ℕ) (l : List ℕ),
      SimpleGraph.residueFuel fuel l = WowiiWave9Proofs.residueFuelMirror fuel l := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
      intro l
      cases l with
      | nil => rfl
      | cons d rest =>
        cases d with
        | zero => rfl
        | succ k => exact ih (SimpleGraph.havelHakimiStep ((k + 1) :: rest))
  intro hAll
  refine WowiiWave9Proofs.conjecture447b_proof (fun α _ _ G _ hG h3 => ?_)
  have h := hAll α G hG h3
  have hr : SimpleGraph.residue G = WowiiWave9Proofs.residueMirror G := hfuel _ _
  rw [hr] at h
  exact h

end WrittenOnTheWallII.GraphConjecture447b

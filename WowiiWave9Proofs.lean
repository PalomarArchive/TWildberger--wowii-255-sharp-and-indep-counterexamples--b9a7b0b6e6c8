/-
Copyright 2026 Tyler Wildberger.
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Proofs for Wave-9 Written on the Wall II Theorems (`WowiiWave9Proofs.lean`)

Proves:
1. `conjecture255_sharp_proof`: Universal two-parameter infinite-family sharpness for WOWII
   Conjecture 255 (`γ_t(G) = t`, `G.center = Set.univ`, `t * maxEdgeNeighborhood G < c * |C(G)|`
   for all `t ≥ 2` and `c > t / (t - 1)`), via `K₂` for `t = 2` and a self-centered diameter-2
   grid-star family `GridStar (t - 1) m` on `1 + (t - 1) + (t - 1) m²` vertices for `t ≥ 3`.
2. `conjecture95_proof`: 11-vertex bipartite counterexample to `α(G) ≤ ⌈f(G) - ln path(G)⌉`
   via explicit 7-independent set, explicit 8-vertex induced path, and 4-cycle neighborhood
   pigeonhole (`f(G) ≤ 8`).
3. `conjecture104_proof`: 18-vertex cubic bipartite counterexample to
   `α(G) ≤ rad(G) + λ_max(G) + |N_{Gᶜ}(S) \ S| - 1` via 9-vertex color class, depth-4 tree
   certificate (`rad(G) ≤ 4`), degree-3 local bound (`λ_max(G) ≤ 3`), and complement regularity.
4. `conjecture105_proof`: 18-vertex twin-hub counterexample to `α(G) ≤ tree(G) √γ(G) - 1`
   via 16-vertex non-hub independent set, 2-vertex hub dominating set, and triangle/leaf-isolation
   bound `tree(G) ≤ 12`.
5. `conjecture110_proof`: 10-vertex counterexample to `α(G) ≤ ⌊(residue(G) + 1) λ_avg(G) - 1⌋`
   via 4-vertex independent set, exact Havel-Hakimi reduction `residue = 2`, and triangle/two-triangle
   neighborhood clique covers (`∑_v λ(v) ≤ 16`).
6. `conjecture447b_proof`: 7-vertex spider `S(2, 2, 2)` counterexample to
   `α₂(G) ≤ A(G) + ⌊residue(G) / 2⌋` via 6-vertex induced matching `S \ {0}`, exact Havel-Hakimi
   reduction `residue = 3`, and degree-1 count bound `2 |S| ≤ count₁(S) + sum(S) ≤ 9` (`A(G) ≤ 4`).
-/

@[expose] public section

namespace WowiiWave9Proofs

open SimpleGraph

/-! ## Section 1: Definition Mirrors (`isDefEq` to `Challenge` / `Solution`) -/

def maxEdgeNeighborhoodMirror {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).sup
    fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card

noncomputable def indepNeighborsCardMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

def IsTwoIndependentMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ 1

noncomputable def alphaTwoMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  open scoped Classical in
  (Finset.univ.powerset.filter fun S => IsTwoIndependentMirror G S).sup Finset.card

noncomputable def largestInducedTreeSizeMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

noncomputable def largestInducedForestSizeMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

def isInducedPathMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

noncomputable def pathMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPathMirror G l)
  (induced_paths.image Finset.card).max.getD 0

def havelHakimiStepMirror (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    let (to_decrement, remaining) := rest.splitAt d
    let decremented := to_decrement.map (· - 1)
    (decremented ++ remaining).mergeSort (· ≥ ·)

def residueFuelMirror : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, 0 :: s => 1 + s.length
  | fuel + 1, (k + 1) :: rest => residueFuelMirror fuel (havelHakimiStepMirror ((k + 1) :: rest))

def residueAuxMirror (l : List ℕ) : ℕ :=
  residueFuelMirror l.length l

theorem havelHakimiStepMirror_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStepMirror (d :: rest)).length = rest.length := by
  dsimp only [havelHakimiStepMirror]
  rw [List.splitAt_eq]
  dsimp only
  rw [List.length_mergeSort, List.length_append, List.length_map,
    List.length_take, List.length_drop]
  omega

noncomputable def residueMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  residueAuxMirror ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

def degreeMultisetMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

def annihilationNumberMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI limit := G.edgeFinset.card
  Finset.Iic (degreeMultisetMirror G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card

/-! ## Section 2: Reusable Structural Graph Lemmas -/

def ofAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false) : SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm.symm u v h := by rw [hsym v u]; exact h
  loopless.irrefl u h := by rw [hirr u] at h; cases h

instance instDecidableRelOfAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    DecidableRel (ofAdj adj hsym hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (adj u v = true))

lemma degree_ofAdj_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (v : Fin n) :
    (ofAdj adj hsym hirr).degree v = (Finset.univ.filter fun w => adj v w = true).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset, Finset.mem_filter]
  simp [ofAdj]

/-- Depth-decreasing parent hop toward `root` certifies both connectivity and distance `≤ depth`. -/
lemma walk_to_root_of_parent {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n)
    (parent : Fin n → Fin n) (depth : Fin n → ℕ)
    (hstep : ∀ v : Fin n, v ≠ root → G.Adj v (parent v) ∧ depth (parent v) < depth v) :
    ∀ v : Fin n, ∃ p : G.Walk root v, p.length ≤ depth v := by
  suffices h : ∀ k (v : Fin n), depth v ≤ k → ∃ p : G.Walk root v, p.length ≤ depth v from
    fun v => h (depth v) v le_rfl
  intro k
  induction k with
  | zero =>
    intro v _
    by_cases hr : v = root
    · subst hr; exact ⟨Walk.nil, Nat.zero_le _⟩
    · exfalso; have := (hstep v hr).2; omega
  | succ k ih =>
    intro v hv
    by_cases hr : v = root
    · subst hr; exact ⟨Walk.nil, Nat.zero_le _⟩
    · obtain ⟨hadj, hlt⟩ := hstep v hr
      obtain ⟨p, hp⟩ := ih (parent v) (by omega)
      refine ⟨p.append (Walk.cons hadj.symm Walk.nil), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
      omega

lemma connected_of_parent {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (root : Fin n)
    (parent : Fin n → Fin n) (depth : Fin n → ℕ)
    (hstep : ∀ v : Fin n, v ≠ root → G.Adj v (parent v) ∧ depth (parent v) < depth v) :
    G.Connected := by
  have hw := walk_to_root_of_parent G root parent depth hstep
  refine Connected.mk (fun u v => ?_)
  obtain ⟨pu, -⟩ := hw u
  obtain ⟨pv, -⟩ := hw v
  exact pu.reachable.symm.trans pv.reachable

lemma card_le_indepNum_of_finset {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α)
    (hind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v) :
    S.card ≤ G.indepNum := by
  have hIS : G.IsIndepSet (S : Set α) := fun u hu v hv hne =>
    hind u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) hne
  exact hIS.card_le_indepNum

lemma indepNum_le_fintype_card {α : Type*} [Fintype α] (G : SimpleGraph α) :
    G.indepNum ≤ Fintype.card α := by
  classical
  unfold SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    exact s.card_le_univ

lemma center_eq_univ_of_const_eccent {V : Type*} [Nonempty V] (G : SimpleGraph V) (r : ℕ∞)
    (hecc : ∀ u : V, G.eccent u = r) : G.center = Set.univ := by
  have hrad : G.radius = r := by
    apply le_antisymm
    · obtain ⟨u₀⟩ := ‹Nonempty V›
      exact radius_le_eccent.trans (hecc u₀).le
    · rw [radius, le_iInf_iff]
      intro u
      exact (hecc u).ge
  ext u
  simp [mem_center_iff, hecc u, hrad]

lemma two_le_edist_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : (2 : ℕ∞) ≤ G.edist u v := by
  by_contra hlt
  push Not at hlt
  have hfin : G.edist u v ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt (by decide))
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hfin
  rw [← hp] at hlt
  cases p with
  | nil => exact hne rfl
  | @cons _ w _ hadj rest =>
    cases rest with
    | nil => exact hnadj hadj
    | @cons _ _ _ _ rest2 =>
      have hge : (2 : ℕ∞) ≤ ((rest2.length + 1 + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast (show 2 ≤ rest2.length + 1 + 1 by omega)
      simp only [Walk.length_cons] at hlt
      exact not_lt_of_ge hge hlt

/-- Three distinct pairwise adjacent vertices inside `s` form a 3-cycle in `G.induce s`. -/
lemma not_isAcyclic_induce_of_c3 {α : Type*} {G : SimpleGraph α} {s : Finset α}
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c a) :
    ¬ (G.induce (s : Set α)).IsAcyclic := by
  intro hacyc
  let a' : (s : Set α) := ⟨a, Finset.mem_coe.mpr ha⟩
  let b' : (s : Set α) := ⟨b, Finset.mem_coe.mpr hb⟩
  let c' : (s : Set α) := ⟨c, Finset.mem_coe.mpr hc⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
  let w : (G.induce (s : Set α)).Walk a' a' :=
    Walk.cons (show (G.induce (s : Set α)).Adj a' b' from e1)
      (Walk.cons (show (G.induce (s : Set α)).Adj b' c' from e2)
        (Walk.cons (show (G.induce (s : Set α)).Adj c' a' from e3) Walk.nil))
  refine hacyc w ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [w], ?_⟩
  · simp [w, hab', hac', hbc', hab'.symm, hac'.symm]
  · simp [w, hab'.symm, hac'.symm, hbc']

/-- Four distinct cyclically adjacent vertices inside `s` form a 4-cycle in `G.induce s`. -/
lemma not_isAcyclic_induce_of_c4 {α : Type*} {G : SimpleGraph α} {s : Finset α}
    {a b c d : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    ¬ (G.induce (s : Set α)).IsAcyclic := by
  intro hacyc
  let a' : (s : Set α) := ⟨a, Finset.mem_coe.mpr ha⟩
  let b' : (s : Set α) := ⟨b, Finset.mem_coe.mpr hb⟩
  let c' : (s : Set α) := ⟨c, Finset.mem_coe.mpr hc⟩
  let d' : (s : Set α) := ⟨d, Finset.mem_coe.mpr hd⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
  have had' : a' ≠ d' := fun h => had (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
  have hbd' : b' ≠ d' := fun h => hbd (congrArg Subtype.val h)
  have hcd' : c' ≠ d' := fun h => hcd (congrArg Subtype.val h)
  let w : (G.induce (s : Set α)).Walk a' a' :=
    Walk.cons (show (G.induce (s : Set α)).Adj a' b' from e1)
      (Walk.cons (show (G.induce (s : Set α)).Adj b' c' from e2)
        (Walk.cons (show (G.induce (s : Set α)).Adj c' d' from e3)
          (Walk.cons (show (G.induce (s : Set α)).Adj d' a' from e4) Walk.nil)))
  refine hacyc w ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [w], ?_⟩
  · simp [w, hab', hac', had', hbc', hbd', hcd',
      hab'.symm, hac'.symm, had'.symm]
  · simp [w, hab'.symm, hac'.symm, had'.symm, hbc', hbd', hcd']

/-- Exact computation of `Multiset.sort (· ≥ ·)` from a concrete sorted permutation list. -/
lemma multiset_sort_ge_eq_of_perm {m : Multiset ℕ} {l : List ℕ}
    (hsort : l.Pairwise (· ≥ ·)) (hcoe : (↑l : Multiset ℕ) = m) :
    m.sort (· ≥ ·) = l := by
  have hperm : (m.sort (· ≥ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hcoe]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h2 h1) (Multiset.pairwise_sort m (· ≥ ·)) hsort

/-! ## Section 3: Theorem 1 — Conjecture 255 Universal Sharpness (`GridStar`) -/

inductive GridVert (k m : ℕ)
  | root : GridVert k m
  | hub : Fin k → GridVert k m
  | blk : Fin k → Fin m → Fin m → GridVert k m
deriving DecidableEq

def gridVertEquiv (k m : ℕ) :
    GridVert k m ≃ Unit ⊕ Fin k ⊕ (Fin k × Fin m × Fin m) where
  toFun
    | .root => Sum.inl ()
    | .hub i => Sum.inr (Sum.inl i)
    | .blk i p q => Sum.inr (Sum.inr (i, p, q))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl i) => .hub i
    | Sum.inr (Sum.inr (i, p, q)) => .blk i p q
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (i | ⟨i, p, q⟩) <;> rfl

instance instFintypeGridVert (k m : ℕ) : Fintype (GridVert k m) :=
  Fintype.ofEquiv _ (gridVertEquiv k m).symm

lemma card_gridVert (k m : ℕ) :
    Fintype.card (GridVert k m) = 1 + k + k * (m * m) := by
  rw [Fintype.card_congr (gridVertEquiv k m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
  ring

def gridStarAdj (k m : ℕ) : GridVert k m → GridVert k m → Prop
  | .root, .hub _ => True
  | .hub _, .root => True
  | .hub i, .blk i' _ _ => i = i'
  | .blk i' _ _, .hub i => i = i'
  | .blk i p q, .blk i' p' q' => (i, p, q) ≠ (i', p', q') ∧ (p = p' ∨ q = q')
  | _, _ => False

instance instDecidableGridStarAdj (k m : ℕ) (u v : GridVert k m) :
    Decidable (gridStarAdj k m u v) := by
  cases u <;> cases v <;> unfold gridStarAdj <;> infer_instance

def gridStar (k m : ℕ) : SimpleGraph (GridVert k m) where
  Adj := gridStarAdj k m
  symm.symm u v h := by
    cases u with
    | root =>
      cases v with
      | root => exact h
      | hub _ => exact h
      | blk _ _ _ => exact False.elim h
    | hub _ =>
      cases v with
      | root => exact h
      | hub _ => exact h
      | blk _ _ _ => exact h
    | blk _ _ _ =>
      cases v with
      | root => exact False.elim h
      | hub _ => exact h
      | blk _ _ _ =>
        exact ⟨h.1.symm, h.2.elim (fun hp => Or.inl hp.symm) (fun hq => Or.inr hq.symm)⟩
  loopless.irrefl u h := by
    cases u <;> simp [gridStarAdj] at h

instance instDecidableRelGridStar (k m : ℕ) : DecidableRel (gridStar k m).Adj :=
  instDecidableGridStarAdj k m

lemma gridStar_two_hop {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (u v : GridVert k m) :
    u = v ∨ (gridStar k m).Adj u v ∨ ∃ w, (gridStar k m).Adj u w ∧ (gridStar k m).Adj w v := by
  have h0k : 0 < k := by omega
  have h0m : 0 < m := by omega
  cases u with
  | root =>
    cases v with
    | root => exact Or.inl rfl
    | hub j => exact Or.inr (Or.inl trivial)
    | blk j p q => exact Or.inr (Or.inr ⟨.hub j, trivial, rfl⟩)
  | hub i =>
    cases v with
    | root => exact Or.inr (Or.inl trivial)
    | hub j =>
      by_cases hij : i = j
      · subst hij; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨.root, trivial, trivial⟩)
    | blk j p q =>
      by_cases hij : i = j
      · exact Or.inr (Or.inl hij)
      · refine Or.inr (Or.inr ⟨.blk i p q, rfl, ?_⟩)
        exact ⟨fun h => hij (Prod.mk.inj h).1, Or.inl rfl⟩
  | blk i p q =>
    cases v with
    | root => exact Or.inr (Or.inr ⟨.hub i, rfl, trivial⟩)
    | hub j =>
      by_cases hij : i = j
      · exact Or.inr (Or.inl hij.symm)
      · refine Or.inr (Or.inr ⟨.blk j p q, ?_, rfl⟩)
        exact ⟨fun h => hij (Prod.mk.inj h).1, Or.inl rfl⟩
    | blk j p' q' =>
      by_cases heq : (i, p, q) = (j, p', q')
      · obtain ⟨rfl, hpq⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
        exact Or.inl rfl
      · by_cases hpq : p = p' ∨ q = q'
        · exact Or.inr (Or.inl ⟨heq, hpq⟩)
        · push Not at hpq
          refine Or.inr (Or.inr ⟨.blk i p q', ?_, ?_⟩)
          · exact ⟨fun h => hpq.2 (Prod.mk.inj (Prod.mk.inj h).2).2, Or.inl rfl⟩
          · exact ⟨fun h => hpq.1 (Prod.mk.inj (Prod.mk.inj h).2).1, Or.inr rfl⟩

lemma gridStar_connected {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (gridStar k m).Connected := by
  let _ : Nonempty (GridVert k m) := ⟨.root⟩
  refine Connected.mk (fun u v => ?_)
  rcases gridStar_two_hop hk hm u v with rfl | hadj | ⟨w, h1, h2⟩
  · exact Reachable.refl _
  · exact hadj.reachable
  · exact h1.reachable.trans h2.reachable

lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (x : Fin n) : ∃ y : Fin n, y ≠ x := by
  by_cases h0 : x.val = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
    have hv : (1 : ℕ) = x.val := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
    have hv : (0 : ℕ) = x.val := congrArg Fin.val h
    omega

lemma gridStar_eccent_eq_two {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (u : GridVert k m) :
    (gridStar k m).eccent u = 2 := by
  apply le_antisymm
  · rw [eccent_le_iff]
    intro v
    rcases gridStar_two_hop hk hm u v with rfl | hadj | ⟨w, h1, h2⟩
    · simp
    · exact le_trans (edist_le (Walk.cons hadj Walk.nil)) (by norm_num)
    · exact le_trans (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))) (by norm_num)
  · have hex : ∃ v : GridVert k m, u ≠ v ∧ ¬ (gridStar k m).Adj u v := by
      cases u with
      | root =>
        exact ⟨.blk ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩, by simp, by simp [gridStar, gridStarAdj]⟩
      | hub i =>
        obtain ⟨j, hj⟩ := exists_ne_fin hk i
        exact ⟨.hub j, fun h => hj (GridVert.hub.inj h).symm, by simp [gridStar, gridStarAdj]⟩
      | blk i p q =>
        obtain ⟨p', hp'⟩ := exists_ne_fin hm p
        obtain ⟨q', hq'⟩ := exists_ne_fin hm q
        refine ⟨.blk i p' q', fun h => hp' (GridVert.blk.inj h).2.1.symm, ?_⟩
        simp [gridStar, gridStarAdj, hp'.symm, hq'.symm]
    obtain ⟨v, hne, hnadj⟩ := hex
    exact le_trans (two_le_edist_of_ne_of_not_adj hne hnadj) edist_le_eccent

lemma gridStar_center_ncard {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (gridStar k m).center.ncard = 1 + k + k * (m * m) := by
  let _ : Nonempty (GridVert k m) := ⟨.root⟩
  have hc := center_eq_univ_of_const_eccent (gridStar k m) 2 (gridStar_eccent_eq_two hk hm)
  rw [hc, Set.ncard_univ, Nat.card_eq_fintype_card, card_gridVert]

lemma gridStar_neighbor_card_root (k m : ℕ) :
    ((gridStar k m).neighborFinset .root).card ≤ k := by
  have hsub : (gridStar k m).neighborFinset .root ⊆ Finset.univ.image GridVert.hub := by
    intro v hv
    rw [mem_neighborFinset] at hv
    cases v <;> simp [gridStar, gridStarAdj] at hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

lemma gridStar_neighbor_card_hub (k m : ℕ) (i : Fin k) :
    ((gridStar k m).neighborFinset (.hub i)).card ≤ 1 + m * m := by
  let S : Finset (GridVert k m) :=
    insert .root ((Finset.univ : Finset (Fin m × Fin m)).image fun pq => .blk i pq.1 pq.2)
  have hsub : (gridStar k m).neighborFinset (.hub i) ⊆ S := by
    intro v hv
    rw [mem_neighborFinset] at hv
    cases v with
    | root => exact Finset.mem_insert_self _ _
    | hub j => simp [gridStar, gridStarAdj] at hv
    | blk j p q =>
      simp only [gridStar, gridStarAdj] at hv
      subst hv
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, q), Finset.mem_univ _, rfl⟩)
  calc ((gridStar k m).neighborFinset (.hub i)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ 1 + ((Finset.univ : Finset (Fin m × Fin m)).image fun pq => GridVert.blk i pq.1 pq.2).card := by
        simpa [add_comm] using Finset.card_insert_le GridVert.root _
    _ ≤ 1 + (Finset.univ : Finset (Fin m × Fin m)).card :=
        Nat.add_le_add_left Finset.card_image_le 1
    _ = 1 + m * m := by simp

lemma gridStar_neighbor_card_blk (k m : ℕ) (i : Fin k) (p q : Fin m) :
    ((gridStar k m).neighborFinset (.blk i p q)).card ≤ 1 + 2 * k * m := by
  let S1 : Finset (GridVert k m) :=
    (Finset.univ : Finset (Fin k × Fin m)).image fun jq => .blk jq.1 p jq.2
  let S2 : Finset (GridVert k m) :=
    (Finset.univ : Finset (Fin k × Fin m)).image fun jp => .blk jp.1 jp.2 q
  let S : Finset (GridVert k m) := insert (.hub i) (S1 ∪ S2)
  have hsub : (gridStar k m).neighborFinset (.blk i p q) ⊆ S := by
    intro v hv
    rw [mem_neighborFinset] at hv
    cases v with
    | root => simp [gridStar, gridStarAdj] at hv
    | hub j =>
      simp only [gridStar, gridStarAdj] at hv
      subst hv
      exact Finset.mem_insert_self _ _
    | blk j p' q' =>
      simp only [gridStar, gridStarAdj] at hv
      rcases hv.2 with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(j, q'), Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(j, p'), Finset.mem_univ _, rfl⟩))
  have hS1 : S1.card ≤ k * m := le_trans Finset.card_image_le (by simp)
  have hS2 : S2.card ≤ k * m := le_trans Finset.card_image_le (by simp)
  calc ((gridStar k m).neighborFinset (.blk i p q)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ 1 + (S1 ∪ S2).card := by simpa [add_comm] using Finset.card_insert_le (.hub i) (S1 ∪ S2)
    _ ≤ 1 + (S1.card + S2.card) := Nat.add_le_add_left (Finset.card_union_le S1 S2) 1
    _ ≤ 1 + 2 * k * m := by nlinarith

lemma gridStar_maxEdgeNeighborhood_le (k m : ℕ) :
    maxEdgeNeighborhoodMirror (gridStar k m) ≤ m * m + 4 * k * m + k + 2 := by
  unfold maxEdgeNeighborhoodMirror
  apply Finset.sup_le
  rintro ⟨u, v⟩ hp
  have hadj : (gridStar k m).Adj u v := (Finset.mem_filter.mp hp).2
  have hunion : ((gridStar k m).neighborFinset u ∪ (gridStar k m).neighborFinset v).card ≤
      ((gridStar k m).neighborFinset u).card + ((gridStar k m).neighborFinset v).card :=
    Finset.card_union_le _ _
  refine le_trans hunion ?_
  cases u with
  | root =>
    cases v with
    | root => exact False.elim hadj
    | hub j =>
      have h1 := gridStar_neighbor_card_root k m
      have h2 := gridStar_neighbor_card_hub k m j
      nlinarith
    | blk j p q => exact False.elim hadj
  | hub i =>
    cases v with
    | root =>
      have h1 := gridStar_neighbor_card_hub k m i
      have h2 := gridStar_neighbor_card_root k m
      nlinarith
    | hub j => exact False.elim hadj
    | blk j p q =>
      have h1 := gridStar_neighbor_card_hub k m i
      have h2 := gridStar_neighbor_card_blk k m j p q
      nlinarith
  | blk i p q =>
    cases v with
    | root => exact False.elim hadj
    | hub j =>
      have h1 := gridStar_neighbor_card_blk k m i p q
      have h2 := gridStar_neighbor_card_hub k m j
      nlinarith
    | blk j p' q' =>
      have h1 := gridStar_neighbor_card_blk k m i p q
      have h2 := gridStar_neighbor_card_blk k m j p' q'
      nlinarith

def gridStarDomSet (k m : ℕ) : Finset (GridVert k m) :=
  insert .root (Finset.univ.image GridVert.hub)

lemma gridStarDomSet_card (k m : ℕ) :
    (gridStarDomSet k m).card = k + 1 := by
  unfold gridStarDomSet
  have hnot : (GridVert.root : GridVert k m) ∉ Finset.univ.image GridVert.hub := by simp
  have hinj : Function.Injective (GridVert.hub : Fin k → GridVert k m) :=
    fun _ _ h => GridVert.hub.inj h
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

lemma gridStarDomSet_isTotalDom {k m : ℕ} (hk : 2 ≤ k) :
    ∀ v : GridVert k m, ∃ w ∈ gridStarDomSet k m, (gridStar k m).Adj v w := by
  intro v
  cases v with
  | root =>
    refine ⟨.hub ⟨0, by omega⟩, ?_, trivial⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  | hub i =>
    exact ⟨.root, Finset.mem_insert_self _ _, trivial⟩
  | blk i p q =>
    refine ⟨.hub i, ?_, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

def blkProjP {k m : ℕ} : GridVert k m → Finset (Fin m)
  | .blk _ p _ => {p}
  | _ => ∅

def blkProjQ {k m : ℕ} : GridVert k m → Finset (Fin m)
  | .blk _ _ q => {q}
  | _ => ∅

lemma card_biUnion_le_card_of_le_one {α β : Type*} [DecidableEq β]
    (D : Finset α) (f : α → Finset β) (hf : ∀ x ∈ D, (f x).card ≤ 1) :
    (D.biUnion f).card ≤ D.card := by
  calc (D.biUnion f).card
      ≤ ∑ x ∈ D, (f x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ D, 1 := Finset.sum_le_sum hf
    _ = D.card := by simp

lemma gridStar_totalDom_lower {k m : ℕ} (hk : 2 ≤ k) (hm : k + 1 ≤ m)
    (D : Finset (GridVert k m))
    (hD : ∀ v : GridVert k m, ∃ w ∈ D, (gridStar k m).Adj v w) :
    k + 1 ≤ D.card := by
  by_contra hlt
  have hle : D.card ≤ k := by omega
  by_cases hall : ∀ i : Fin k, GridVert.hub i ∈ D
  · let H : Finset (GridVert k m) := Finset.univ.image GridVert.hub
    have hHcard : H.card = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => GridVert.hub.inj h),
        Finset.card_univ, Fintype.card_fin]
    have hsub : H ⊆ D := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hall i
    have hDH : H = D := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨w, hwD, hadj⟩ := hD (.hub ⟨0, by omega⟩)
    rw [← hDH] at hwD
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hwD
    simp [gridStar, gridStarAdj] at hadj
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hP_card : (D.biUnion blkProjP).card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have := card_biUnion_le_card_of_le_one D blkProjP (fun x _ => by cases x <;> simp [blkProjP])
      omega
    have hQ_card : (D.biUnion blkProjQ).card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have := card_biUnion_le_card_of_le_one D blkProjQ (fun x _ => by cases x <;> simp [blkProjQ])
      omega
    have hexP : ∃ p₀ : Fin m, p₀ ∉ D.biUnion blkProjP := by
      by_contra hno
      push Not at hno
      exact absurd (Finset.card_le_card (fun x _ => hno x)) (not_le.mpr hP_card)
    have hexQ : ∃ q₀ : Fin m, q₀ ∉ D.biUnion blkProjQ := by
      by_contra hno
      push Not at hno
      exact absurd (Finset.card_le_card (fun x _ => hno x)) (not_le.mpr hQ_card)
    obtain ⟨p₀, hp₀⟩ := hexP
    obtain ⟨q₀, hq₀⟩ := hexQ
    obtain ⟨w, hwD, hadj⟩ := hD (.blk i₀ p₀ q₀)
    cases w with
    | root => simp [gridStar, gridStarAdj] at hadj
    | hub j =>
      simp only [gridStar, gridStarAdj] at hadj
      subst hadj
      exact hi₀ hwD
    | blk j p' q' =>
      simp only [gridStar, gridStarAdj] at hadj
      rcases hadj.2 with rfl | rfl
      · exact hp₀ (Finset.mem_biUnion.mpr ⟨.blk j p₀ q', hwD, by simp [blkProjP]⟩)
      · exact hq₀ (Finset.mem_biUnion.mpr ⟨.blk j p' q₀, hwD, by simp [blkProjQ]⟩)

theorem conjecture255_sharp_proof
    (td : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → ℕ)
    (htd_eq : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ),
      (∃ D : Finset V, D.card = t ∧ ∀ v, ∃ w ∈ D, G.Adj v w) →
      (∀ D : Finset V, (∀ v, ∃ w ∈ D, G.Adj v w) → t ≤ D.card) →
      td G = t)
    (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : (t : ℝ) / ((t : ℝ) - 1) < c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.Connected ∧ td G = t ∧
        (t * maxEdgeNeighborhoodMirror G : ℝ) < c * G.center.ncard := by
  by_cases ht2 : t = 2
  · subst ht2
    let G2 : SimpleGraph (Fin 2) := ⊤
    refine ⟨Fin 2, inferInstance, inferInstance, G2, inferInstance, ?_, ?_, ?_⟩
    · refine Connected.mk (fun u v => ?_)
      by_cases huv : u = v
      · subst huv; exact Reachable.refl _
      · exact (show G2.Adj u v from huv).reachable
    · refine htd_eq G2 2 ⟨Finset.univ, by decide, ?_⟩ ?_
      · intro v
        fin_cases v
        · exact ⟨1, Finset.mem_univ _, by decide⟩
        · exact ⟨0, Finset.mem_univ _, by decide⟩
      · intro D hD
        obtain ⟨w0, hw0, ha0⟩ := hD 0
        obtain ⟨w1, hw1, ha1⟩ := hD 1
        have hw0_eq : w0 = 1 := by fin_cases w0; exact absurd rfl ha0; rfl
        have hw1_eq : w1 = 0 := by fin_cases w1; rfl; exact absurd rfl ha1
        subst hw0_eq hw1_eq
        have hsub : ({0, 1} : Finset (Fin 2)) ⊆ D := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hw1
          · rw [Finset.mem_singleton.mp hx]; exact hw0
        exact le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 2)).card) (Finset.card_le_card hsub)
    · have hecc : ∀ u : Fin 2, G2.eccent u = 1 := by
        intro u
        apply le_antisymm
        · rw [eccent_le_iff]
          intro v
          by_cases huv : u = v
          · subst huv; simp
          · exact le_trans (edist_le (Walk.cons (show G2.Adj u v from huv) Walk.nil)) (by norm_num)
        · obtain ⟨v, huv⟩ : ∃ v : Fin 2, u ≠ v :=
            ⟨if u = 0 then 1 else 0, by fin_cases u <;> decide⟩
          have h1 : (1 : ℕ∞) ≤ G2.edist u v := by
            by_contra hlt
            push Not at hlt
            have h0 : G2.edist u v = 0 := by
              cases h : G2.edist u v with
              | top => simp [h] at hlt
              | coe n =>
                rw [h] at hlt
                have hn : n < 1 := Nat.cast_lt.mp hlt
                have : n = 0 := by omega
                simp [this]
            obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by simp [h0] : G2.edist u v ≠ ⊤)
            rw [h0] at hp
            cases p with
            | nil => exact huv rfl
            | cons _ _ => simp at hp
          exact le_trans h1 edist_le_eccent
      have hcenter : G2.center = Set.univ := center_eq_univ_of_const_eccent G2 1 hecc
      have hncard : G2.center.ncard = 2 := by
        rw [hcenter, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hmen : maxEdgeNeighborhoodMirror G2 ≤ 2 := by
        unfold maxEdgeNeighborhoodMirror
        apply Finset.sup_le
        intro p _
        exact le_trans (Finset.card_le_univ _) (by simp)
      have hc2 : (2 : ℝ) < c := by norm_num at hc; linarith
      rw [hncard]
      have hmenR : (maxEdgeNeighborhoodMirror G2 : ℝ) ≤ 2 := by exact_mod_cast hmen
      push_cast
      linarith
  · have ht3 : 3 ≤ t := by omega
    let k : ℕ := t - 1
    have hk2 : 2 ≤ k := by omega
    have htk : t = k + 1 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have htm1 : (t : ℝ) - 1 = (k : ℝ) := by
      rw [htk]; push_cast; ring
    rw [htm1, div_lt_iff₀ hk_pos] at hc
    -- hc : (t : ℝ) < c * (k : ℝ), so δ = c * k - t > 0
    have hδ : 0 < c * (k : ℝ) - (t : ℝ) := by linarith
    have hc_pos : 0 < c := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
      nlinarith
    let B : ℝ := (4 * (t : ℝ) * (k : ℝ) + (t : ℝ) * ((k : ℝ) + 2) + 1) / (c * (k : ℝ) - (t : ℝ))
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (max ((k + 1 : ℕ) : ℝ) B)
    have hmk_real : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    have hmB : B < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
    have hmk : k + 1 ≤ m := by
      have : k + 1 < m := by exact_mod_cast hmk_real
      omega
    have hm2 : 2 ≤ m := by omega
    refine ⟨GridVert k m, inferInstance, inferInstance, gridStar k m, inferInstance,
      gridStar_connected hk2 hm2, ?_, ?_⟩
    · rw [htk]
      exact htd_eq (gridStar k m) (k + 1)
        ⟨gridStarDomSet k m, gridStarDomSet_card k m, gridStarDomSet_isTotalDom hk2⟩
        (gridStar_totalDom_lower hk2 hmk)
    · rw [gridStar_center_ncard hk2 hm2]
      have hmen := gridStar_maxEdgeNeighborhood_le k m
      have hmenR : (maxEdgeNeighborhoodMirror (gridStar k m) : ℝ) ≤
          ((m * m + 4 * k * m + k + 2 : ℕ) : ℝ) := by exact_mod_cast hmen
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hB_mul : 4 * (t : ℝ) * (k : ℝ) + (t : ℝ) * ((k : ℝ) + 2) + 1 <
          (c * (k : ℝ) - (t : ℝ)) * (m : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hmB
        linarith
      have hquad : (t : ℝ) * ((m : ℝ) * (m : ℝ) + 4 * (k : ℝ) * (m : ℝ) + (k : ℝ) + 2) <
          c * (1 + (k : ℝ) + (k : ℝ) * ((m : ℝ) * (m : ℝ))) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have hstep1 : (t : ℝ) * ((k : ℝ) + 2) ≤ ((t : ℝ) * ((k : ℝ) + 2)) * (m : ℝ) :=
          le_mul_of_one_le_right (by positivity) hm_ge1
        have hstep2 : (4 * (t : ℝ) * (k : ℝ) + (t : ℝ) * ((k : ℝ) + 2)) * (m : ℝ) <
            (c * (k : ℝ) - (t : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
          have hlt0 : 4 * (t : ℝ) * (k : ℝ) + (t : ℝ) * ((k : ℝ) + 2) <
              (c * (k : ℝ) - (t : ℝ)) * (m : ℝ) := by linarith
          calc (4 * (t : ℝ) * (k : ℝ) + (t : ℝ) * ((k : ℝ) + 2)) * (m : ℝ)
              < ((c * (k : ℝ) - (t : ℝ)) * (m : ℝ)) * (m : ℝ) :=
                mul_lt_mul_of_pos_right hlt0 hm_pos
            _ = (c * (k : ℝ) - (t : ℝ)) * ((m : ℝ) * (m : ℝ)) := by ring
        have hstep3 : 0 < c * (1 + (k : ℝ)) := mul_pos hc_pos (by linarith)
        have hident :
            c * (1 + (k : ℝ) + (k : ℝ) * ((m : ℝ) * (m : ℝ))) -
              (t : ℝ) * ((m : ℝ) * (m : ℝ) + 4 * (k : ℝ) * (m : ℝ) + (k : ℝ) + 2) =
            ((c * (k : ℝ) - (t : ℝ)) * ((m : ℝ) * (m : ℝ)) -
              (4 * (t : ℝ) * (k : ℝ) + (t : ℝ) * ((k : ℝ) + 2)) * (m : ℝ)) +
            (((t : ℝ) * ((k : ℝ) + 2)) * (m : ℝ) - (t : ℝ) * ((k : ℝ) + 2)) +
            c * (1 + (k : ℝ)) := by ring
        linarith
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by positivity
      calc ((t : ℝ) * (maxEdgeNeighborhoodMirror (gridStar k m) : ℝ))
          ≤ (t : ℝ) * ((m * m + 4 * k * m + k + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hmenR ht_nonneg
        _ = (t : ℝ) * ((m : ℝ) * (m : ℝ) + 4 * (k : ℝ) * (m : ℝ) + (k : ℝ) + 2) := by
            push_cast; ring
        _ < c * (1 + (k : ℝ) + (k : ℝ) * ((m : ℝ) * (m : ℝ))) := hquad
        _ = c * ((1 + k + k * (m * m) : ℕ) : ℝ) := by push_cast; ring

/-! ## Section 4: Theorem 2 — Conjecture 95 (`11`-Vertex Bipartite Counterexample) -/

def edges95 : List (Fin 11 × Fin 11) :=
  [(0,6),(0,7),(1,6),(1,7),(1,8),(1,9),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(5,9),
   (6,10),(7,10),(8,10),(9,10)]

def adj95 (u v : Fin 11) : Bool :=
  edges95.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G95 : SimpleGraph (Fin 11) := ofAdj adj95 (by decide) (by decide)

def parent95 : Fin 11 → Fin 11
  | 0 => 6 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 8 | 5 => 9
  | 6 => 10 | 7 => 10 | 8 => 10 | 9 => 10 | _ => 10

def depth95 : Fin 11 → ℕ
  | 10 => 0
  | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1
  | _ => 2

lemma G95_connected : G95.Connected :=
  connected_of_parent G95 10 parent95 depth95 (by decide)

def indepSet95 : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 10}

lemma G95_indepNum_ge : 7 ≤ G95.indepNum := by
  have h := card_le_indepNum_of_finset G95 indepSet95 (by decide)
  simpa [show indepSet95.card = 7 by decide] using h

def pathList95 : List (Fin 11) := [5, 9, 3, 8, 2, 7, 0, 6]

lemma G95_isInducedPath : isInducedPathMirror G95 pathList95 := by
  unfold isInducedPathMirror
  exact ⟨by decide, by decide⟩

lemma G95_path_ge : 8 ≤ pathMirror G95 := by
  classical
  unfold pathMirror
  let inducedPaths := Finset.univ.filter (fun s : Finset (Fin 11) =>
    ∃ l : List (Fin 11), l.toFinset = s ∧ isInducedPathMirror G95 l)
  have hmem : pathList95.toFinset ∈ inducedPaths := by
    simp only [inducedPaths, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨pathList95, rfl, G95_isInducedPath⟩
  have himg : pathList95.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨pathList95.toFinset, hmem, rfl⟩
  have hcard : pathList95.toFinset.card = 8 := by decide
  rw [hcard] at himg
  have hle := Finset.le_max himg
  change 8 ≤ (inducedPaths.image Finset.card).max.getD 0
  cases hm : (inducedPaths.image Finset.card).max with
  | bot => simp [hm] at hle
  | coe m =>
    rw [hm] at hle
    simpa [Option.getD] using (WithBot.coe_le_coe.mp hle)

lemma no_three_missing_fin11 {s : Finset (Fin 11)} (hs : 9 ≤ s.card)
    {a b c : Fin 11} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) : False := by
  have hdisj : Disjoint s ({a, b, c} : Finset (Fin 11)) := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb
      · rw [Finset.mem_singleton.mp hx]; exact hc
  have h3 : ({a, b, c} : Finset (Fin 11)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hunion : (s ∪ {a, b, c}).card ≤ Fintype.card (Fin 11) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, h3, Fintype.card_fin] at hunion
  omega

lemma G95_not_acyclic_of_nine {s : Finset (Fin 11)} (hs : 9 ≤ s.card) :
    ¬ (G95.induce (s : Set (Fin 11))).IsAcyclic := by
  have mem_of_two_missing : ∀ {x y w : Fin 11}, x ≠ y → x ≠ w → y ≠ w → x ∉ s → y ∉ s → w ∈ s := by
    intro x y w hxy hxw hyw hx hy
    by_contra hw
    exact no_three_missing_fin11 hs hxy hxw hyw hx hy hw
  by_cases h1 : (1 : Fin 11) ∈ s <;> by_cases h10 : (10 : Fin 11) ∈ s
  · -- 1 ∈ s and 10 ∈ s: at least two of {6, 7, 8, 9} belong to s
    by_cases h6 : (6 : Fin 11) ∈ s
    · by_cases h7 : (7 : Fin 11) ∈ s
      · exact not_isAcyclic_induce_of_c4 h1 h6 h10 h7
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      · by_cases h8 : (8 : Fin 11) ∈ s
        · exact not_isAcyclic_induce_of_c4 h1 h6 h10 h8
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
        · have h9 : (9 : Fin 11) ∈ s :=
            mem_of_two_missing (by decide) (by decide) (by decide) h7 h8
          exact not_isAcyclic_induce_of_c4 h1 h6 h10 h9
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
    · by_cases h7 : (7 : Fin 11) ∈ s
      · by_cases h8 : (8 : Fin 11) ∈ s
        · exact not_isAcyclic_induce_of_c4 h1 h7 h10 h8
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
        · have h9 : (9 : Fin 11) ∈ s :=
            mem_of_two_missing (by decide) (by decide) (by decide) h6 h8
          exact not_isAcyclic_induce_of_c4 h1 h7 h10 h9
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
      · have h8 : (8 : Fin 11) ∈ s :=
          mem_of_two_missing (by decide) (by decide) (by decide) h6 h7
        have h9 : (9 : Fin 11) ∈ s :=
          mem_of_two_missing (by decide) (by decide) (by decide) h6 h7
        exact not_isAcyclic_induce_of_c4 h1 h8 h10 h9
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
  · -- 1 ∈ s and 10 ∉ s
    by_cases h8 : (8 : Fin 11) ∈ s
    · by_cases h9 : (9 : Fin 11) ∈ s
      · by_cases h3 : (3 : Fin 11) ∈ s
        · exact not_isAcyclic_induce_of_c4 h1 h8 h3 h9
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
        · have h4 : (4 : Fin 11) ∈ s :=
            mem_of_two_missing (by decide) (by decide) (by decide) h10 h3
          exact not_isAcyclic_induce_of_c4 h1 h8 h4 h9
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
      · have h0 : (0 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h10 h9
        have h6 : (6 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h10 h9
        have h7 : (7 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h10 h9
        exact not_isAcyclic_induce_of_c4 h0 h6 h1 h7
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
    · have h0 : (0 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h10 h8
      have h6 : (6 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h10 h8
      have h7 : (7 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h10 h8
      exact not_isAcyclic_induce_of_c4 h0 h6 h1 h7
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  · -- 1 ∉ s and 10 ∈ s
    by_cases h8 : (8 : Fin 11) ∈ s
    · by_cases h9 : (9 : Fin 11) ∈ s
      · by_cases h3 : (3 : Fin 11) ∈ s
        · exact not_isAcyclic_induce_of_c4 h3 h8 h10 h9
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
        · have h4 : (4 : Fin 11) ∈ s :=
            mem_of_two_missing (by decide) (by decide) (by decide) h1 h3
          exact not_isAcyclic_induce_of_c4 h4 h8 h10 h9
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
      · have h0 : (0 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h9
        have h6 : (6 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h9
        have h7 : (7 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h9
        exact not_isAcyclic_induce_of_c4 h0 h6 h10 h7
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
    · have h0 : (0 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h8
      have h6 : (6 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h8
      have h7 : (7 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h8
      exact not_isAcyclic_induce_of_c4 h0 h6 h10 h7
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  · -- 1 ∉ s and 10 ∉ s
    have h3 : (3 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h10
    have h8 : (8 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h10
    have h4 : (4 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h10
    have h9 : (9 : Fin 11) ∈ s := mem_of_two_missing (by decide) (by decide) (by decide) h1 h10
    exact not_isAcyclic_induce_of_c4 h3 h8 h4 h9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

lemma G95_forest_le : largestInducedForestSizeMirror G95 ≤ 8 := by
  unfold largestInducedForestSizeMirror
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v _ _
    exact False.elim (Finset.notMem_empty v.1 (Finset.mem_coe.mp v.2))
  · rintro n ⟨s, hacyc, rfl⟩
    by_contra hgt
    exact G95_not_acyclic_of_nine (by omega) hacyc

lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : Real.exp 2 < 8 := by
    have hsplit : (2 : ℝ) = 1 + 1 := by norm_num
    rw [hsplit, Real.exp_add]
    nlinarith
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ < Real.log 8 := Real.log_lt_log (Real.exp_pos 2) he2

open scoped Classical in
theorem conjecture95_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℤ) ≤ ⌈(largestInducedForestSizeMirror G : ℝ) - Real.log (pathMirror G)⌉ := by
  intro hAll
  have h11 := hAll (Fin 11) G95 G95_connected
  have hf : (largestInducedForestSizeMirror G95 : ℝ) ≤ 8 := by exact_mod_cast G95_forest_le
  have hp : (8 : ℝ) ≤ (pathMirror G95 : ℝ) := by exact_mod_cast G95_path_ge
  have hlog : (2 : ℝ) < Real.log (pathMirror G95 : ℝ) :=
    lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by norm_num) hp)
  have hceil : ⌈(largestInducedForestSizeMirror G95 : ℝ) - Real.log (pathMirror G95 : ℝ)⌉ ≤ 6 := by
    rw [Int.ceil_le]
    push_cast
    linarith
  have hind : (7 : ℤ) ≤ (G95.indepNum : ℤ) := by exact_mod_cast G95_indepNum_ge
  omega

/-! ## Section 5: Theorem 3 — Conjecture 104 (`18`-Vertex Cubic Bipartite Counterexample) -/

def edges104 : List (Fin 18 × Fin 18) :=
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),
   (4,10),(4,15),(5,10),(5,15),(6,11),(6,12),(7,11),(7,12),(8,13),(8,14),(9,13),(9,14),
   (10,16),(11,16),(12,17),(13,17),(14,16),(15,17)]

def adj104 (u v : Fin 18) : Bool :=
  edges104.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G104 : SimpleGraph (Fin 18) := ofAdj adj104 (by decide) (by decide)

def parent104 : Fin 18 → Fin 18
  | 0 => 0
  | 1 => 0 | 2 => 0 | 3 => 0
  | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 3 | 9 => 3
  | 10 => 4 | 15 => 4 | 11 => 6 | 12 => 6 | 13 => 8 | 14 => 8
  | 16 => 10 | 17 => 12
  | _ => 0

def depth104 : Fin 18 → ℕ
  | 0 => 0
  | 1 => 1 | 2 => 1 | 3 => 1
  | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 2
  | 10 => 3 | 11 => 3 | 12 => 3 | 13 => 3 | 14 => 3 | 15 => 3
  | 16 => 4 | 17 => 4
  | _ => 0

lemma G104_connected : G104.Connected :=
  connected_of_parent G104 0 parent104 depth104 (by decide)

def indepSet104 : Finset (Fin 18) := {0, 4, 5, 6, 7, 8, 9, 16, 17}

lemma G104_indepNum_ge : 9 ≤ G104.indepNum := by
  have h := card_le_indepNum_of_finset G104 indepSet104 (by decide)
  simpa [show indepSet104.card = 9 by decide] using h

lemma G104_radius_toNat_le : G104.radius.toNat ≤ 4 := by
  have hdepth_le : ∀ v : Fin 18, depth104 v ≤ 4 := by decide
  have hw := walk_to_root_of_parent G104 0 parent104 depth104 (by decide)
  have hecc0 : G104.eccent 0 ≤ 4 := by
    rw [eccent_le_iff]
    intro v
    obtain ⟨p, hp⟩ := hw v
    have h4 : p.length ≤ 4 := le_trans hp (hdepth_le v)
    exact le_trans (edist_le p) (by exact_mod_cast h4)
  have hrad : G104.radius ≤ (4 : ℕ∞) := le_trans radius_le_eccent hecc0
  cases hr : G104.radius with
  | top => simp [hr] at hrad
  | coe n =>
    rw [hr] at hrad
    simpa using (Nat.cast_le.mp hrad)

lemma G104_degree_eq_three (v : Fin 18) : G104.degree v = 3 := by
  rw [degree_ofAdj_eq]
  revert v
  decide

lemma G104_sup_indepNeighbors_le :
    Finset.univ.sup (fun v : Fin 18 => indepNeighborsCardMirror G104 v) ≤ 3 := by
  apply Finset.sup_le
  intro v _
  unfold indepNeighborsCardMirror
  calc (G104.induce (G104.neighborSet v)).indepNum
      ≤ Fintype.card (G104.neighborSet v) := indepNum_le_fintype_card _
    _ = G104.degree v := G104.card_neighborSet_eq_degree v
    _ = 3 := G104_degree_eq_three v

lemma G104_compl_degree_eq (v : Fin 18) : G104ᶜ.degree v = 14 := by
  rw [← card_neighborFinset_eq_degree]
  have h : G104ᶜ.neighborFinset v =
      Finset.univ.filter (fun w : Fin 18 => v ≠ w ∧ adj104 v w = false) := by
    ext w
    simp [mem_neighborFinset, SimpleGraph.compl_adj, ofAdj]
  rw [h]
  revert v
  decide

lemma sdiff_univ_card_zero {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    (A \ Finset.univ).card = 0 := by
  suffices h : A \ Finset.univ = ∅ by rw [h, Finset.card_empty]
  ext x
  simp

open scoped Classical in
theorem conjecture104_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.minDegree
      let NS := Finset.univ.filter fun v => ∃ u ∈ S, Gᶜ.Adj u v
      (G.indepNum : ℤ) ≤
        G.radius.toNat + Finset.univ.sup (fun v => indepNeighborsCardMirror G v) + (NS \ S).card - 1 := by
  intro hAll
  have h18 := hAll (Fin 18) G104 G104_connected
  dsimp only at h18
  obtain ⟨v₀, hv₀⟩ := G104ᶜ.exists_minimal_degree_vertex
  have hmin : G104ᶜ.minDegree = 14 := hv₀.trans (G104_compl_degree_eq v₀)
  have hS : (Finset.univ.filter fun v : Fin 18 => G104ᶜ.degree v = G104ᶜ.minDegree) = Finset.univ := by
    ext v
    simp [G104_compl_degree_eq v, hmin]
  rw [hS, sdiff_univ_card_zero] at h18
  have hrad : (G104.radius.toNat : ℤ) ≤ 4 := by exact_mod_cast G104_radius_toNat_le
  have hsup : ((Finset.univ.sup fun v : Fin 18 => indepNeighborsCardMirror G104 v : ℕ) : ℤ) ≤ 3 := by
    exact_mod_cast G104_sup_indepNeighbors_le
  have hind : (9 : ℤ) ≤ (G104.indepNum : ℤ) := by exact_mod_cast G104_indepNum_ge
  omega

/-! ## Section 6: Theorem 4 — Conjecture 105 (`18`-Vertex Twin-Hub Counterexample) -/

def adj105 (u v : Fin 18) : Bool :=
  (u == 0 && (v == 1 || (2 ≤ v.val && v.val ≤ 6) || 12 ≤ v.val)) ||
  (v == 0 && (u == 1 || (2 ≤ u.val && u.val ≤ 6) || 12 ≤ u.val)) ||
  (u == 1 && ((7 ≤ v.val && v.val ≤ 11) || 12 ≤ v.val)) ||
  (v == 1 && ((7 ≤ u.val && u.val ≤ 11) || 12 ≤ u.val))

abbrev G105 : SimpleGraph (Fin 18) := ofAdj adj105 (by decide) (by decide)

def parent105 (v : Fin 18) : Fin 18 :=
  if v = 0 then 0
  else if 7 ≤ v.val ∧ v.val ≤ 11 then 1
  else 0

def depth105 (v : Fin 18) : ℕ :=
  if v = 0 then 0
  else if 7 ≤ v.val ∧ v.val ≤ 11 then 2
  else 1

lemma G105_connected : G105.Connected :=
  connected_of_parent G105 0 parent105 depth105 (by decide)

def indepSet105 : Finset (Fin 18) := Finset.univ.filter fun v : Fin 18 => 2 ≤ v.val

lemma G105_indepNum_ge : 16 ≤ G105.indepNum := by
  have h := card_le_indepNum_of_finset G105 indepSet105 (by decide)
  simpa [show indepSet105.card = 16 by decide] using h

def domSet105 : Finset (Fin 18) := {0, 1}

lemma G105_isDom : ∀ v : Fin 18, v ∈ domSet105 ∨ ∃ w ∈ domSet105, G105.Adj v w := by decide

lemma isolated_in_induced_tree_card_le_one {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {s : Finset α} (hT : (G.induce (s : Set α)).IsTree)
    {x : α} (hx : x ∈ s) (hiso : ∀ y ∈ s, ¬ G.Adj x y) :
    s.card ≤ 1 := by
  have hsub : s ⊆ {x} := by
    intro y hy
    obtain ⟨p⟩ := hT.connected ⟨x, Finset.mem_coe.mpr hx⟩ ⟨y, Finset.mem_coe.mpr hy⟩
    cases p with
    | nil => exact Finset.mem_singleton_self x
    | @cons _ z _ hadj _ =>
      exact False.elim (hiso z.1 (Finset.mem_coe.mp z.2) hadj)
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma G105_adj_one_of_ge12 (v : Fin 18) (h : 12 ≤ v.val) : G105.Adj 1 v := by
  revert h v; decide

lemma G105_adj_zero_of_ge12 (v : Fin 18) (h : 12 ≤ v.val) : G105.Adj v 0 := by
  revert h v; decide

lemma G105_eq_one_of_leaf1_adj (x y : Fin 18) (h1 : 7 ≤ x.val) (h2 : x.val ≤ 11)
    (ha : G105.Adj x y) : y = 1 := by
  revert h1 h2 ha x y; decide

lemma G105_eq_zero_of_leaf0_adj (x y : Fin 18) (h1 : 2 ≤ x.val) (h2 : x.val ≤ 6)
    (ha : G105.Adj x y) : y = 0 := by
  revert h1 h2 ha x y; decide

lemma G105_tree_le : largestInducedTreeSizeMirror G105 ≤ 12 := by
  unfold largestInducedTreeSizeMirror
  apply csSup_le
  · refine ⟨1, {0}, rfl, ?_⟩
    let _ : Nonempty ({(0 : Fin 18)} : Set (Fin 18)) := ⟨⟨0, rfl⟩⟩
    let _ : Subsingleton ({(0 : Fin 18)} : Set (Fin 18)) :=
      ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    have hset : ((({0} : Finset (Fin 18)) : Set (Fin 18))) = {(0 : Fin 18)} := by simp
    rw [hset]
    exact IsTree.of_subsingleton
  · rintro n ⟨s, rfl, hT⟩
    by_cases h0 : (0 : Fin 18) ∈ s
    · by_cases h1 : (1 : Fin 18) ∈ s
      · -- Both 0 and 1 are in s: no common neighbor c ∈ {12..17} can belong to s (triangle 0-1-c)
        let allowed : Finset (Fin 18) := Finset.univ.filter fun v : Fin 18 => v.val < 12
        have hsub : s ⊆ allowed := by
          intro v hv
          simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hge
          have hge12 : 12 ≤ v.val := by omega
          have hv0 : (0 : Fin 18) ≠ v := by intro h; rw [← h] at hge12; simp at hge12
          have hv1 : (1 : Fin 18) ≠ v := by intro h; rw [← h] at hge12; simp at hge12
          exact absurd hT.isAcyclic (not_isAcyclic_induce_of_c3 h0 h1 hv
            (by decide) hv0 hv1 (by decide)
            (G105_adj_one_of_ge12 v hge12) (G105_adj_zero_of_ge12 v hge12))
        exact le_trans (Finset.card_le_card hsub) (by decide : allowed.card ≤ 12)
      · -- 1 ∉ s: any leaf x ∈ {7..11} in s is isolated in G105[s]
        by_cases hleaf1 : ∃ x ∈ s, 7 ≤ x.val ∧ x.val ≤ 11
        · obtain ⟨x, hxs, hx7, hx11⟩ := hleaf1
          have hiso : ∀ y ∈ s, ¬ G105.Adj x y := fun y hys hadj =>
            h1 ((G105_eq_one_of_leaf1_adj x y hx7 hx11 hadj) ▸ hys)
          exact le_trans (isolated_in_induced_tree_card_le_one hT hxs hiso) (by omega)
        · push Not at hleaf1
          let allowed1 : Finset (Fin 18) :=
            Finset.univ.filter fun v : Fin 18 => v ≠ 1 ∧ ¬ (7 ≤ v.val ∧ v.val ≤ 11)
          have hsub : s ⊆ allowed1 := by
            intro v hv
            simp only [allowed1, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h => h1 (h ▸ hv), fun h => ?_⟩
            have := hleaf1 v hv h.1
            omega
          exact le_trans (Finset.card_le_card hsub) (by decide : allowed1.card ≤ 12)
    · -- 0 ∉ s: any leaf x ∈ {2..6} in s is isolated in G105[s]
      by_cases hleaf0 : ∃ x ∈ s, 2 ≤ x.val ∧ x.val ≤ 6
      · obtain ⟨x, hxs, hx2, hx6⟩ := hleaf0
        have hiso : ∀ y ∈ s, ¬ G105.Adj x y := fun y hys hadj =>
          h0 ((G105_eq_zero_of_leaf0_adj x y hx2 hx6 hadj) ▸ hys)
        exact le_trans (isolated_in_induced_tree_card_le_one hT hxs hiso) (by omega)
      · push Not at hleaf0
        let allowed0 : Finset (Fin 18) :=
          Finset.univ.filter fun v : Fin 18 => v ≠ 0 ∧ ¬ (2 ≤ v.val ∧ v.val ≤ 6)
        have hsub : s ⊆ allowed0 := by
          intro v hv
          simp only [allowed0, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => h0 (h ▸ hv), fun h => ?_⟩
          have := hleaf0 v hv h.1
          omega
        exact le_trans (Finset.card_le_card hsub) (by decide : allowed0.card ≤ 12)

open scoped Classical in
theorem conjecture105_proof
    {domNum : ∀ {α : Type} [Fintype α] [DecidableEq α], SimpleGraph α → ℕ}
    (hdom : ∀ (G : SimpleGraph (Fin 18)) (D : Finset (Fin 18)),
      (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) → domNum G ≤ D.card) :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℝ) ≤ largestInducedTreeSizeMirror G * Real.sqrt (domNum G) - 1 := by
  intro hAll
  have h18 := hAll (Fin 18) G105 G105_connected
  have hdom2 : domNum G105 ≤ 2 := by
    simpa [show domSet105.card = 2 by decide] using hdom G105 domSet105 G105_isDom
  have hsqrt : Real.sqrt (domNum G105 : ℝ) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by exact_mod_cast hdom2)
  have htree : (largestInducedTreeSizeMirror G105 : ℝ) ≤ 12 := by exact_mod_cast G105_tree_le
  have hind : (16 : ℝ) ≤ (G105.indepNum : ℝ) := by exact_mod_cast G105_indepNum_ge
  have h12sqrt2 : 12 * Real.sqrt 2 < 17 := by
    have hsq : (12 * Real.sqrt 2) ^ 2 < (17 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hprod : (largestInducedTreeSizeMirror G105 : ℝ) * Real.sqrt (domNum G105 : ℝ) ≤
      12 * Real.sqrt 2 :=
    mul_le_mul htree hsqrt (Real.sqrt_nonneg _) (by norm_num)
  linarith

/-! ## Section 7: Theorem 5 — Conjecture 110 (`10`-Vertex Havel-Hakimi Counterexample) -/

def edges110 : List (Fin 10 × Fin 10) :=
  [(0,4),(0,6),(0,9),(1,4),(1,7),(1,8),(2,5),(2,6),(2,8),(3,5),(3,7),(3,9),
   (4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9)]

def adj110 (u v : Fin 10) : Bool :=
  edges110.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G110 : SimpleGraph (Fin 10) := ofAdj adj110 (by decide) (by decide)

def parent110 : Fin 10 → Fin 10
  | 4 => 4
  | 0 => 4 | 1 => 4 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => 4
  | 2 => 6 | 3 => 7 | 5 => 6
  | _ => 4

def depth110 : Fin 10 → ℕ
  | 4 => 0
  | 0 => 1 | 1 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1
  | 2 => 2 | 3 => 2 | 5 => 2
  | _ => 0

lemma G110_connected : G110.Connected :=
  connected_of_parent G110 4 parent110 depth110 (by decide)

def indepSet110 : Finset (Fin 10) := {0, 1, 2, 3}

lemma G110_indepNum_ge : 4 ≤ G110.indepNum := by
  have h := card_le_indepNum_of_finset G110 indepSet110 (by decide)
  simpa [show indepSet110.card = 4 by decide] using h

def degFn110 : Fin 10 → ℕ
  | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3
  | _ => 6

lemma G110_degree_eq (v : Fin 10) : G110.degree v = degFn110 v := by
  rw [degree_ofAdj_eq]
  revert v
  decide

lemma mergeSort_ge_eq {raw next : List ℕ}
    (hsort : next.Pairwise (· ≥ ·)) (hcoe : Multiset.ofList raw = Multiset.ofList next) :
    raw.mergeSort (· ≥ ·) = next := by
  have hp : (raw.mergeSort (· ≥ ·)).Perm next :=
    (List.mergeSort_perm raw _).trans (Multiset.coe_eq_coe.mp hcoe)
  have hs : (raw.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
    (List.pairwise_mergeSort
      (le := fun x1 x2 : ℕ => decide (x1 ≥ x2))
      (fun a b c h1 h2 => decide_eq_true (Nat.le_trans (of_decide_eq_true h2) (of_decide_eq_true h1)))
      (fun a b => by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)
      raw).imp (fun h => of_decide_eq_true h)
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h2 h1) hs hsort

lemma residueAuxMirror_step {k : ℕ} {rest next : List ℕ}
    (hsort : next.Pairwise (· ≥ ·))
    (hcoe : Multiset.ofList ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1)) =
      Multiset.ofList next) :
    residueAuxMirror ((k + 1) :: rest) = residueAuxMirror next := by
  have hnext : havelHakimiStepMirror ((k + 1) :: rest) = next := by
    dsimp only [havelHakimiStepMirror]
    rw [List.splitAt_eq]
    dsimp only
    exact mergeSort_ge_eq hsort hcoe
  have hlen : next.length = rest.length := by
    rw [← hnext, havelHakimiStepMirror_length_cons]
  unfold residueAuxMirror
  change residueFuelMirror rest.length (havelHakimiStepMirror ((k + 1) :: rest)) =
    residueFuelMirror next.length next
  rw [hnext, hlen]

lemma residueAuxMirror_nil : residueAuxMirror [] = 0 := rfl

lemma residueAuxMirror_zero (s : List ℕ) :
    residueAuxMirror (0 :: s) = 1 + s.length := rfl

lemma residueAuxMirror_succ (k : ℕ) (rest : List ℕ) :
    residueAuxMirror ((k + 1) :: rest) =
      residueAuxMirror (havelHakimiStepMirror ((k + 1) :: rest)) := by
  unfold residueAuxMirror
  change residueFuelMirror rest.length (havelHakimiStepMirror ((k + 1) :: rest)) = _
  rw [havelHakimiStepMirror_length_cons]

lemma G110_residue_eq : residueMirror G110 = 2 := by
  unfold residueMirror
  have hmap : (Finset.univ.val.map fun v : Fin 10 => G110.degree v) =
      (Finset.univ.val.map degFn110) := by
    congr 1; funext v; exact G110_degree_eq v
  rw [hmap]
  have hsort : (Finset.univ.val.map degFn110).sort (· ≥ ·) = [6, 6, 6, 6, 6, 6, 3, 3, 3, 3] := by
    apply multiset_sort_ge_eq_of_perm (by decide)
    have huniv : (Finset.univ : Finset (Fin 10)).val =
        ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)) := by
      have hfin : (Finset.univ : Finset (Fin 10)) =
          ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)).toFinset := by decide
      rw [hfin, List.toFinset_val, List.dedup_eq_self.mpr (by decide)]
    rw [huniv, Multiset.map_coe]
    exact Multiset.coe_eq_coe.mpr (by decide)
  rw [hsort]
  rw [residueAuxMirror_step (next := [5, 5, 5, 5, 5, 3, 3, 3, 2]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [4, 4, 4, 4, 3, 3, 2, 2]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [3, 3, 3, 3, 2, 2, 2]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [2, 2, 2, 2, 2, 2]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [2, 2, 2, 1, 1]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [1, 1, 1, 1]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [1, 1, 0]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [0, 0]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_zero]
  rfl

/-- An independent subset of a clique has cardinality at most `1`. -/
lemma card_filter_clique_le_one {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (A C : Finset α)
    (hind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y)
    (hclq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    (A.filter (· ∈ C)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have hxA := (Finset.mem_filter.mp hx).1
  have hxC := (Finset.mem_filter.mp hx).2
  have hyA := (Finset.mem_filter.mp hy).1
  have hyC := (Finset.mem_filter.mp hy).2
  exact hind x hxA y hyA hne (hclq x hxC y hyC hne)

/-- If `N(v)` is covered by one clique `C₁`, then `indepNeighborsCard G v ≤ 1`. -/
lemma indepNeighborsCard_le_one_of_clique {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (C₁ : Finset α)
    (hcov : ∀ w, G.Adj v w → w ∈ C₁)
    (hclq : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → G.Adj x y) :
    indepNeighborsCardMirror G v ≤ 1 := by
  classical
  unfold indepNeighborsCardMirror SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    let A : Finset α := s.image Subtype.val
    have hA_card : A.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y := by
      intro x hx y hy hne
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact hs.isIndepSet (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy')
        (fun h => hne (congrArg Subtype.val h))
    have hA_sub : A ⊆ A.filter (· ∈ C₁) := by
      intro x hx
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨hx, hcov x'.1 x'.2⟩
    calc s.card = A.card := hA_card.symm
      _ ≤ (A.filter (· ∈ C₁)).card := Finset.card_le_card hA_sub
      _ ≤ 1 := card_filter_clique_le_one A C₁ hA_ind hclq

/-- If `N(v)` is covered by two cliques `C₁, C₂`, then `indepNeighborsCard G v ≤ 2`. -/
lemma indepNeighborsCard_le_two_of_two_cliques {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (C₁ C₂ : Finset α)
    (hcov : ∀ w, G.Adj v w → w ∈ C₁ ∨ w ∈ C₂)
    (hclq1 : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → G.Adj x y)
    (hclq2 : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≠ y → G.Adj x y) :
    indepNeighborsCardMirror G v ≤ 2 := by
  classical
  unfold indepNeighborsCardMirror SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    let A : Finset α := s.image Subtype.val
    have hA_card : A.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y := by
      intro x hx y hy hne
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact hs.isIndepSet (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy')
        (fun h => hne (congrArg Subtype.val h))
    have hA_sub : A ⊆ A.filter (· ∈ C₁) ∪ A.filter (· ∈ C₂) := by
      intro x hx
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      rcases hcov x'.1 x'.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
    calc s.card = A.card := hA_card.symm
      _ ≤ (A.filter (· ∈ C₁) ∪ A.filter (· ∈ C₂)).card := Finset.card_le_card hA_sub
      _ ≤ (A.filter (· ∈ C₁)).card + (A.filter (· ∈ C₂)).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add
          (card_filter_clique_le_one A C₁ hA_ind hclq1)
          (card_filter_clique_le_one A C₂ hA_ind hclq2)

lemma G110_sum_indepNeighbors_le :
    (∑ v : Fin 10, indepNeighborsCardMirror G110 v) ≤ 16 := by
  have h0 : indepNeighborsCardMirror G110 0 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G110 0 {4, 6, 9} (by decide) (by decide)
  have h1 : indepNeighborsCardMirror G110 1 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G110 1 {4, 7, 8} (by decide) (by decide)
  have h2 : indepNeighborsCardMirror G110 2 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G110 2 {5, 6, 8} (by decide) (by decide)
  have h3 : indepNeighborsCardMirror G110 3 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G110 3 {5, 7, 9} (by decide) (by decide)
  have h4 : indepNeighborsCardMirror G110 4 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G110 4 {0, 6, 9} {1, 7, 8}
      (by decide) (by decide) (by decide)
  have h5 : indepNeighborsCardMirror G110 5 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G110 5 {2, 6, 8} {3, 7, 9}
      (by decide) (by decide) (by decide)
  have h6 : indepNeighborsCardMirror G110 6 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G110 6 {0, 4, 9} {2, 5, 8}
      (by decide) (by decide) (by decide)
  have h7 : indepNeighborsCardMirror G110 7 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G110 7 {1, 4, 8} {3, 5, 9}
      (by decide) (by decide) (by decide)
  have h8 : indepNeighborsCardMirror G110 8 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G110 8 {1, 4, 7} {2, 5, 6}
      (by decide) (by decide) (by decide)
  have h9 : indepNeighborsCardMirror G110 9 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G110 9 {0, 4, 6} {3, 5, 7}
      (by decide) (by decide) (by decide)
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [huniv]
  simp only [Finset.sum_insert (by decide : (0 : Fin 10) ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (1 : Fin 10) ∉ ({2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (2 : Fin 10) ∉ ({3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (3 : Fin 10) ∉ ({4, 5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (4 : Fin 10) ∉ ({5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (5 : Fin 10) ∉ ({6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (6 : Fin 10) ∉ ({7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (7 : Fin 10) ∉ ({8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (8 : Fin 10) ∉ ({9} : Finset (Fin 10))),
    Finset.sum_singleton]
  omega

open scoped Classical in
theorem conjecture110_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCardMirror G v : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) ≤ ⌊((residueMirror G : ℝ) + 1) * lamAvg - 1⌋ := by
  intro hAll
  have h10 := hAll (Fin 10) G110 G110_connected
  dsimp only at h10
  rw [G110_residue_eq, Fintype.card_fin] at h10
  have hsum : (∑ v : Fin 10, (indepNeighborsCardMirror G110 v : ℝ)) ≤ 16 := by
    exact_mod_cast G110_sum_indepNeighbors_le
  have hval : (((2 : ℕ) : ℝ) + 1) *
      ((∑ v : Fin 10, (indepNeighborsCardMirror G110 v : ℝ)) / ((10 : ℕ) : ℝ)) - 1 < 4 := by
    push_cast
    linarith
  have hfloor : ⌊(((2 : ℕ) : ℝ) + 1) *
      ((∑ v : Fin 10, (indepNeighborsCardMirror G110 v : ℝ)) / ((10 : ℕ) : ℝ)) - 1⌋ < 4 := by
    rw [Int.floor_lt]
    exact_mod_cast hval
  have hind : (4 : ℤ) ≤ (G110.indepNum : ℤ) := by exact_mod_cast G110_indepNum_ge
  omega

/-! ## Section 8: Theorem 6 — Conjecture 447b (`7`-Vertex Spider `S(2, 2, 2)` Counterexample) -/

def edges447 : List (Fin 7 × Fin 7) :=
  [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)]

def adj447 (u v : Fin 7) : Bool :=
  edges447.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G447 : SimpleGraph (Fin 7) := ofAdj adj447 (by decide) (by decide)

def parent447 : Fin 7 → Fin 7
  | 0 => 0
  | 1 => 0 | 3 => 0 | 5 => 0
  | 2 => 1 | 4 => 3 | 6 => 5
  | _ => 0

def depth447 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 1 | 3 => 1 | 5 => 1
  | 2 => 2 | 4 => 2 | 6 => 2
  | _ => 0

lemma G447_connected : G447.Connected :=
  connected_of_parent G447 0 parent447 depth447 (by decide)

def twoIndepSet447 : Finset (Fin 7) := {1, 2, 3, 4, 5, 6}

lemma G447_alphaTwo_ge : 6 ≤ alphaTwoMirror G447 := by
  classical
  unfold alphaTwoMirror
  have hmem : twoIndepSet447 ∈ Finset.univ.powerset.filter (fun S => IsTwoIndependentMirror G447 S) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, by unfold IsTwoIndependentMirror; decide⟩
  exact le_trans (by decide : 6 ≤ twoIndepSet447.card) (Finset.le_sup (f := Finset.card) hmem)

def degFn447 : Fin 7 → ℕ
  | 0 => 3
  | 1 => 2 | 3 => 2 | 5 => 2
  | _ => 1

lemma G447_degree_eq (v : Fin 7) : G447.degree v = degFn447 v := by
  rw [degree_ofAdj_eq]
  revert v
  decide

lemma G447_degreeMultiset_eq :
    degreeMultisetMirror G447 = (↑([3, 2, 1, 2, 1, 2, 1] : List ℕ) : Multiset ℕ) := by
  unfold degreeMultisetMirror
  have hmap : (Finset.univ.val.map fun v : Fin 7 => G447.degree v) =
      (Finset.univ.val.map degFn447) := by
    congr 1; funext v; exact G447_degree_eq v
  rw [hmap]
  have huniv : (Finset.univ : Finset (Fin 7)).val =
      ↑([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)) := by
    have hfin : (Finset.univ : Finset (Fin 7)) =
        ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).toFinset := by decide
    rw [hfin, List.toFinset_val, List.dedup_eq_self.mpr (by decide)]
  rw [huniv, Multiset.map_coe]
  rfl

lemma G447_residue_eq : residueMirror G447 = 3 := by
  unfold residueMirror
  change residueAuxMirror ((degreeMultisetMirror G447).sort (· ≥ ·)) = 3
  rw [G447_degreeMultiset_eq]
  have hsort : ((↑([3, 2, 1, 2, 1, 2, 1] : List ℕ) : Multiset ℕ)).sort (· ≥ ·) =
      [3, 2, 2, 2, 1, 1, 1] := by
    apply multiset_sort_ge_eq_of_perm (by decide)
    exact Multiset.coe_eq_coe.mpr (by decide)
  rw [hsort]
  rw [residueAuxMirror_step (next := [1, 1, 1, 1, 1, 1]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [1, 1, 1, 1, 0]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [1, 1, 0, 0]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_step (next := [0, 0, 0]) (by decide) (Multiset.coe_eq_coe.mpr (by decide))]
  rw [residueAuxMirror_zero]
  rfl

lemma G447_edgeFinset_card : G447.edgeFinset.card = 6 := by
  let E : Finset (Sym2 (Fin 7)) := {s(0,1), s(1,2), s(0,3), s(3,4), s(0,5), s(5,6)}
  have hE : G447.edgeFinset = E := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    rw [mem_edgeFinset]
    revert u v
    decide
  rw [hE]
  decide

lemma multiset_two_card_le_count_one_add_sum (S : Multiset ℕ) (hpos : ∀ x ∈ S, 1 ≤ x) :
    2 * S.card ≤ S.count 1 + S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a T ih =>
    have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a T)
    have hT : ∀ x ∈ T, 1 ≤ x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have hih := ih hT
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
    split_ifs with ha1
    · subst ha1; omega
    · have ha2 : 2 ≤ a := by omega
      omega

lemma G447_annihilation_le : annihilationNumberMirror G447 ≤ 4 := by
  unfold annihilationNumberMirror
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter, Finset.mem_Iic] at hS
  obtain ⟨hSle, hSsum⟩ := hS
  rw [G447_edgeFinset_card] at hSsum
  rw [G447_degreeMultiset_eq] at hSle
  have hpos : ∀ x ∈ S, 1 ≤ x := by
    intro x hx
    have hmem : x ∈ ([3, 2, 1, 2, 1, 2, 1] : List ℕ) :=
      Multiset.mem_coe.mp (Multiset.subset_of_le hSle hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hcnt : S.count 1 ≤ 3 := by
    calc S.count 1
        ≤ ((↑([3, 2, 1, 2, 1, 2, 1] : List ℕ) : Multiset ℕ)).count 1 :=
          Multiset.count_le_of_le 1 hSle
      _ = 3 := by decide
  have h2 := multiset_two_card_le_count_one_add_sum S hpos
  omega

theorem conjecture447b_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      alphaTwoMirror G ≤ annihilationNumberMirror G + residueMirror G / 2 := by
  intro hAll
  have h7 := hAll (Fin 7) G447 G447_connected (by decide : 3 < Fintype.card (Fin 7))
  have ha2 := G447_alphaTwo_ge
  have hann := G447_annihilation_le
  rw [G447_residue_eq] at h7
  omega

end WowiiWave9Proofs

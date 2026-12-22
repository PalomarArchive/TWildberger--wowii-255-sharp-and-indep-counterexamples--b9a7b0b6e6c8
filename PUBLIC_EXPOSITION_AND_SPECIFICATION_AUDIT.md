# Public Exposition & Specification Audit — Written on the Wall II Conjecture 255 Sharpness & Conjectures 95, 104, 105, 110, and 447b

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`

---

## 1. Mathematical Overview

### 1.1 Universal Fixed-Total-Domination Sharpness for WOWII Conjecture 255

WOWII Conjecture 255 originally conjectured $2 |C(G)| / M(G) \le \gamma_t(G)$ for every connected graph $G$ on $|V| \ge 2$, where $C(G)$ is the center of $G$ and $M(G) = \max_{uv \in E(G)} |N(u) \cup N(v)|$. Newton's edge-covering bound establishes the corrected inequality
$$|C(G)| \le (\gamma_t(G) - 1) \, M(G), \quad \text{i.e.,} \quad \frac{t}{t - 1} |C(G)| \le t \, M(G) \quad \text{whenever } \gamma_t(G) = t.$$
Following Manrique de Lara Martín (2026), `conjecture255.variants.fixed_total_domination_sharp` proves that the constant $t / (t - 1)$ cannot be replaced by any $c > t / (t - 1)$ for **any** prescribed total domination number $t \ge 2$:

- **Base case $t = 2$:** $G = K_2$ on `Fin 2` is connected with $\gamma_t(K_2) = 2$, $M(K_2) = 2$, and $C(K_2) = V(K_2)$ ($|C| = 2$), giving $2 \cdot M(K_2) = 4 < 2 c$ for every $c > 2$.
- **General family $t \ge 3$ ($k = t - 1 \ge 2$):** Define $\mathrm{GridStar}(k, m)$ on $1 + k + k m^2$ vertices consisting of a root $r$, $k$ branch hubs $h_0, \dots, h_{k-1}$ adjacent to $r$, and $k$ grid blocks $B_i = \{(i, p, q) : p, q \in \mathrm{Fin}\ m\}$ where $h_i$ is adjacent to every vertex of $B_i$ and distinct block vertices $(i, p, q) \ne (i', p', q')$ are adjacent iff $p = p'$ or $q = q'$:
  1. **Self-centered of diameter $2$ (`gridStar_eccent_eq_two`):** Every pair of non-adjacent vertices has an explicit $2$-hop common neighbor (e.g., $(i, p, q) \sim (i, p, q') \sim (i', p', q')$ and $h_i \sim (i, p, q) \sim (i', p, q)$), while no vertex is universal for $k, m \ge 2$. Hence every vertex has eccentricity $2$, so $C(G) = V(G)$ and $|C(G)| = 1 + k + k m^2$.
  2. **Exact total domination number $\gamma_t = k + 1 = t$ (`gridStar_totalDom_lower`):** The star $\{r, h_0, \dots, h_{k-1}\}$ has size $k + 1$ and totally dominates $G$. Conversely, if $|D| \le k$ and $D$ contains all $k$ hubs, then $D = \{h_0, \dots, h_{k-1}\}$ induces an independent set and fails to dominate $h_0$; otherwise some hub $h_{i_0} \notin D$, and since $m \ge k + 1 > |D|$, the row and column projections of block vertices in $D$ miss some $p_0, q_0 \in \mathrm{Fin}\ m$, leaving $(i_0, p_0, q_0)$ with zero neighbors in $D$.
  3. **Asymptotic edge-neighborhood ratio (`gridStar_maxEdgeNeighborhood_le`):** Because no two hubs are adjacent, at most one endpoint of any edge has degree $1 + m^2$, while block vertices have degree $\le 1 + 2 k m$ and the root has degree $k$. Thus $M(G) \le m^2 + 4 k m + k + 2$, and as $m \to \infty$,
     $$\frac{t \, M(G)}{|C(G)|} \le \frac{t (m^2 + 4 k m + k + 2)}{k m^2 + k + 1} \longrightarrow \frac{t}{k} = \frac{t}{t - 1} < c.$$

### 1.2 Structural One-Sided Proofs for Counterexamples 95, 104, 105, 110, and 447b

Rather than relying on exponential $2^n$ powerset `decide` reductions or compiler trust escapes (`0` `native_decide`), all five finite counterexamples establish their invariant inequalities through transparent combinatorial certificates:

| Conjecture | Refuted Inequality | Witness Order | Structural Upper / Lower Bound Certificates |
| :--- | :--- | :--- | :--- |
| **WOWII 95** | $\alpha(G) \le \lceil f(G) - \ln \mathrm{path}(G) \rceil$ | `Fin 11` | Bipartite independent set $\{0..5, 10\}$ ($\alpha \ge 7$), induced $8$-path $[5,9,3,8,2,7,0,6]$ ($\mathrm{path} \ge 8$, $\ln 8 > 2$), and $K_{2,4}$ $4$-cycle pigeonhole on all $9$-subsets ($f \le 8$). |
| **WOWII 104** | $\alpha(G) \le \mathrm{rad}(G) + \lambda_{\max}(G) + |N_{\overline{G}}(S) \setminus S| - 1$ | `Fin 18` | Cubic bipartite $9$-color class ($\alpha \ge 9$), depth-$4$ tree parent certificate ($\mathrm{rad} \le \mathrm{ecc}(0) \le 4$), $\lambda(v) \le \deg(v) = 3$, and $14$-regular complement ($S = V$). |
| **WOWII 105** | $\alpha(G) \le \mathrm{tree}(G) \sqrt{\gamma(G)} - 1$ | `Fin 18` | Twin hubs $\{0, 1\}$ ($\gamma \le 2$), $16$ non-hubs ($\alpha \ge 16$), triangle $0\text{--}1\text{--}c$ exclusion + isolated-leaf bound ($\mathrm{tree} \le 12$), and $12\sqrt{2} < 17$ ($288 < 289$). |
| **WOWII 110** | $\alpha(G) \le \lfloor (\mathrm{res}(G) + 1) \lambda_{\mathrm{avg}}(G) - 1 \rfloor$ | `Fin 10` | Independent set $\{0,1,2,3\}$ ($\alpha \ge 4$), sorted permutation Havel–Hakimi reduction $[6^6, 3^4] \to \mathrm{res} = 2$, and $1$-clique / $2$-clique covers of $N(v)$ ($\sum_v \lambda(v) \le 16$). |
| **WOWII 447b** | $\alpha_2(G) \le A(G) + \lfloor \mathrm{res}(G) / 2 \rfloor$ | `Fin 7` | Spider $S(2,2,2)$: $S \setminus \{0\} = 3 K_2$ ($\alpha_2 \ge 6$), Havel–Hakimi $[3,2,2,2,1,1,1] \to \mathrm{res} = 3$, and $2 |S| \le \mathrm{count}_1(S) + \sum S \le 3 + 6 = 9$ ($A \le 4$). |

---

## 2. Specification & Multi-Kernel Parity Audit

1. **Verbatim Upstream Definition & Signature Alignment (`Challenge.lean` & `Solution.lean`):**
   - `SimpleGraph.IsDominating`, `IsNDominatingSet`, `dominationNumber`, `IsTotalDominating`, `IsTotalNDominatingSet`, `totalDominationNumber`: aligned with `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean`.
   - `SimpleGraph.indepNeighborsCard`, `IsTwoIndependent`, `alphaTwo`: aligned with `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean`.
   - `SimpleGraph.largestInducedTreeSize` & `largestInducedForestSize`: aligned with `LargestInducedTree.lean` and `Induced.lean`.
   - `SimpleGraph.isInducedPath` & `path`: aligned with `VertexDistance.lean`.
   - `SimpleGraph.havelHakimiStep`, `residueFuel`, `residueAux`, `residue`, `degreeMultiset`, `annihilationNumber`: aligned with `Residue.lean`, `Degrees.lean`, and `AnnihilationNumber.lean` (`residueAux l := residueFuel l.length l` uses structural recursion on fuel `l.length` with disjoint `0` vs `k + 1` head patterns so `Challenge` and `Solution` emit zero module-private `WellFounded` splitter constants while satisfying the exact upstream recurrence `residueAux [] = 0`, `residueAux (0 :: s) = 1 + s.length`, and `residueAux ((k + 1) :: rest) = residueAux (havelHakimiStep ((k + 1) :: rest))`, verified by `WowiiWave9Proofs.residueAuxMirror_succ`).
   - `WrittenOnTheWallII.GraphConjecture255.maxEdgeNeighborhood` and all six public theorem statements match `FormalConjectures/WrittenOnTheWallII/GraphConjecture{255,95,104,105,110,447b}.lean` at `e67fd72ee1f47cc0f1056536be90f642ba124d55`.
2. **Zero Constant-AST Mismatch & Axiom Hygiene (`Audit.lean` & `check_comparator_parity.lean`):**
   - Proof-only Mathlib tactic and exponential-bound modules are imported via private `import` inside `WowiiWave9Proofs.lean`, and shared helper definitions contain zero `by simp` proof subterms (`mismatches=0` across all `Challenge` constants).
   - Every theorem depends strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`, verified at elaboration time by `Audit.lean` and replayed independently via `leanchecker --fresh Solution`.

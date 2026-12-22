# Written on the Wall II: Conjecture 255 Universal Sharpness & Extremal Independence/Residue Counterexamples (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of six theorems from Ermelinda DeLaVina's [*Written on the Wall II (Conjectures of Graffiti.pc)*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) and A. Manrique de Lara Martín's (2026) sharpness analysis for Conjecture 255, aligned character-for-character with [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e67fd72ee1f47cc0f1056536be90f642ba124d55) commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`.

## Verified Public Theorems (`comparator.json`)

1. **`WrittenOnTheWallII.GraphConjecture255.conjecture255.variants.fixed_total_domination_sharp`**:
   Proves that the corrected fixed-total-domination constant $t / (t - 1)$ in $|C(G)| \le (\gamma_t(G) - 1) \max_e |N(e)|$ is best possible for **every** $t \ge 2$: for every $c > t / (t - 1)$, there exists a finite connected graph $G$ with $\gamma_t(G) = t$ and $t \cdot \max_e |N(e)| < c \cdot |C(G)|$. Uses $K_2$ for $t = 2$ and the self-centered diameter-$2$ grid-star family $\mathrm{GridStar}(t - 1, m)$ on $1 + (t - 1) + (t - 1) m^2$ vertices for $t \ge 3$ and large $m$.
2. **`WrittenOnTheWallII.GraphConjecture95.conjecture95`**:
   Disproves $\alpha(G) \le \lceil f(G) - \ln \mathrm{path}(G) \rceil$ via an $11$-vertex connected bipartite graph on `Fin 11` with $\alpha(G) \ge 7$, $\mathrm{path}(G) \ge 8$, and $4$-cycle pigeonhole bound $f(G) \le 8$, yielding $\lceil f(G) - \ln \mathrm{path}(G) \rceil \le 6 < 7 \le \alpha(G)$.
3. **`WrittenOnTheWallII.GraphConjecture104.conjecture104`**:
   Disproves $\alpha(G) \le \mathrm{rad}(G) + \lambda_{\max}(G) + |N_{\overline{G}}(S) \setminus S| - 1$ via an $18$-vertex connected $3$-regular bipartite graph on `Fin 18` with $\alpha(G) \ge 9$, $\mathrm{rad}(G) \le 4$, $\lambda_{\max}(G) \le 3$, and $S = V(G)$ ($|N_{\overline{G}}(S) \setminus S| = 0$).
4. **`WrittenOnTheWallII.GraphConjecture105.conjecture105`**:
   Disproves $\alpha(G) \le \mathrm{tree}(G) \sqrt{\gamma(G)} - 1$ via an $18$-vertex twin-hub graph on `Fin 18` ($2$ adjacent hubs with $5$ leaves each and $6$ common neighbors) satisfying $\alpha(G) \ge 16$, $\gamma(G) \le 2$, and $\mathrm{tree}(G) \le 12$, where $12\sqrt{2} - 1 < 16$ ($288 < 289$).
5. **`WrittenOnTheWallII.GraphConjecture110.conjecture110`**:
   Disproves $\alpha(G) \le \lfloor (\mathrm{residue}(G) + 1) \lambda_{\mathrm{avg}}(G) - 1 \rfloor$ via a $10$-vertex connected graph on `Fin 10` with $\alpha(G) \ge 4$, Havel–Hakimi $\mathrm{residue}(G) = 2$, and triangle / two-triangle neighborhood clique covers giving $\sum_v \lambda(v) \le 16$ ($\lambda_{\mathrm{avg}}(G) \le 8/5$, $\lfloor 19/5 \rfloor = 3 < 4$).
6. **`WrittenOnTheWallII.GraphConjecture447b.conjecture447b`**:
   Disproves $\alpha_2(G) \le A(G) + \lfloor \mathrm{residue}(G) / 2 \rfloor$ for $|V| > 3$ via the $7$-vertex spider $S(2, 2, 2)$ on `Fin 7` with $\alpha_2(G) \ge 6$ (`{1..6}` induces $3 K_2$), Havel–Hakimi $\mathrm{residue}(G) = 3$, and $A(G) \le 4$ ($4 + 1 = 5 < 6$).

## Supporting Theorems (`WowiiWave9Proofs.lean`)

- **`WowiiWave9Proofs.gridStar_eccent_eq_two` & `WowiiWave9Proofs.gridStar_center_ncard`**: Establishes that every vertex of $\mathrm{GridStar}(k, m)$ ($k \ge 2, m \ge 2$) has eccentricity $2$, so $\mathrm{center}(G) = \mathrm{Set.univ}$ of cardinality $1 + k + k m^2$.
- **`WowiiWave9Proofs.gridStar_totalDom_lower` & `WowiiWave9Proofs.gridStar_maxEdgeNeighborhood_le`**: Proves $\gamma_t(\mathrm{GridStar}(k, m)) = k + 1$ for $m \ge k + 1$ via row/column coordinate projection pigeonhole and bounds $\max_e |N(e)| \le m^2 + 4 k m + k + 2$.
- **`WowiiWave9Proofs.not_isAcyclic_induce_of_c3` & `WowiiWave9Proofs.not_isAcyclic_induce_of_c4`**: Structural cycle obstructions bounding `largestInducedTreeSize` (`G105_tree_le`) and `largestInducedForestSize` (`G95_forest_le`) without $2^n$ powerset enumeration.
- **`WowiiWave9Proofs.indepNeighborsCard_le_one_of_clique` & `WowiiWave9Proofs.indepNeighborsCard_le_two_of_two_cliques`**: Neighborhood clique-cover bounds certifying $\sum_v \lambda(v) \le 16$ on $G_{110}$.
- **`WowiiWave9Proofs.multiset_two_card_le_count_one_add_sum`**: Algebraic degree-multiset bound $2 |S| \le \mathrm{count}_1(S) + \sum S$ certifying $A(G_{447}) \le 4$.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.

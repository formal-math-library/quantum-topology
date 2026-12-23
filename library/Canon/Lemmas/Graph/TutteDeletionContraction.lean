import Canon.Graph.Tutte
import Canon.Lemmas.Graph.RankDeletionContraction
import Canon.Lemmas.Graph.TutteValues
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The Tutte polynomial: deletion and contraction, products, duality

The three reduction rules of the Tutte polynomial of a finite multigraph `G` at an edge `e`,
proved from the rank-nullity sum:

* `tuttePolynomial_eq_deleteEdges_add_contract`: for an ordinary edge (neither a loop nor a
  bridge), `T(G) = T(G \ e) + T(G / e)`;
* `tuttePolynomial_eq_X_mul_deleteEdges_of_bridge` and
  `tuttePolynomial_eq_X_mul_contract_of_bridge`: for a bridge, `T(G) = x T(G \ e) = x T(G / e)`;
* `tuttePolynomial_eq_X_mul_deleteEdges_of_isLoopAt`: for a loop, `T(G) = y T(G \ e)`.

Here `G \ e` is `G.deleteEdges {e}` and `G / e` is `(G.map f).deleteEdges {e}` for any map `f` of
the vertices that identifies the two ends of `e` and nothing else. An edge `e` is a bridge when
deleting it raises the number of components.

Consequences of the rules and of the sum:

* `tuttePolynomial_eq_sum_numComponents` and `pow_mul_pow_mul_tuttePolynomial`: the polynomial
  written with the numbers of components of the spanning subgraphs, the second time with no
  subtraction left;
* `tuttePolynomial_of_forall_isLoopAt_or_bridge`: a graph of `i` bridges and `j` loops has
  polynomial `x ^ i * y ^ j`;
* `coeff_tuttePolynomial_nonneg`: the coefficients are non-negative, and
  `one_le_eval_tuttePolynomial`: the value at a point with coordinates at least `1` is at least
  `1`;
* `tuttePolynomial_eq_mul_of_union`: the polynomial of a disjoint union or of a one-point join of
  two graphs is the product of their polynomials;
* `eval_one_one_tuttePolynomial_of_connected`, `eval_two_one_tuttePolynomial_eq_card_forests`,
  `eval_one_two_tuttePolynomial_of_connected`: the numbers of spanning trees, of spanning forests
  and of connected spanning subgraphs;
* `tuttePolynomial_eq_rename_swap_of_dual_rank`: two graphs with dual rank functions, such as a
  plane graph and its dual, have polynomials that differ by the exchange of the two variables.
-/

namespace Graph

variable {α α' β : Type*} {G : Graph α β}

open MvPolynomial

/-- The sum defining the Tutte polynomial, split into the sets of edges without `e` and the sets
of edges with `e`. -/
theorem tuttePolynomial_eq_sum_add_sum_insert [DecidableEq β] (hV : V(G).Finite)
    (hE : E(G).Finite) {e : β} (he : e ∈ E(G)) :
    G.tuttePolynomialB =
      ∑ A ∈ (hE.toFinset.erase e).powerset,
          (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (A : Set β)) *
            (X 1 - 1) ^ G.nullity (A : Set β) +
        ∑ A ∈ (hE.toFinset.erase e).powerset,
          (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (insert e (A : Set β))) *
            (X 1 - 1) ^ G.nullity (insert e (A : Set β)) := by
  have h1 : hE.toFinset = insert e (hE.toFinset.erase e) :=
    (Finset.insert_erase ((Set.Finite.mem_toFinset hE).mpr he)).symm
  rw [tuttePolynomial_eq_sum hV hE]
  conv_lhs => rw [h1]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase e _)]
  simp only [Finset.coe_insert]

/-- The finite set of the edges other than `e`, as a set. -/
theorem coe_toFinset_erase [DecidableEq β] (hE : E(G).Finite) (e : β) :
    ((hE.toFinset.erase e : Finset β) : Set β) = E(G) \ {e} := by
  rw [Finset.coe_erase, Set.Finite.coe_toFinset]

/-- The Tutte polynomial of the graph without the edge `e`, as a sum over the sets of edges of
`G` without `e`, with ranks and nullities taken in `G`. -/
theorem tuttePolynomial_deleteEdges_singleton_eq_sum [DecidableEq β] (hV : V(G).Finite)
    (hE : E(G).Finite) (e : β) :
    (G.deleteEdges {e}).tuttePolynomialB =
      ∑ A ∈ (hE.toFinset.erase e).powerset,
        (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank (E(G) \ {e}) - G.rank (A : Set β)) *
          (X 1 - 1) ^ G.nullity (A : Set β) := by
  have hES : E(G.deleteEdges {e}) = ((hE.toFinset.erase e : Finset β) : Set β) := by
    rw [coe_toFinset_erase, edgeSet_deleteEdges]
  rw [tuttePolynomial_eq_sum_of_edgeSet_eq (G := G.deleteEdges {e}) hV hES
    (Finset.finite_toSet _), Finset.finite_toSet_toFinset]
  refine Finset.sum_congr rfl fun A hA => ?_
  have heA : e ∉ (A : Set β) := fun h =>
    Finset.notMem_erase e hE.toFinset (Finset.mem_powerset.mp hA h)
  have heS : e ∉ ((hE.toFinset.erase e : Finset β) : Set β) := fun h =>
    Finset.notMem_erase e hE.toFinset h
  rw [rank_deleteEdges_singleton heS, rank_deleteEdges_singleton heA,
    nullity_deleteEdges_singleton heA, coe_toFinset_erase]

/-- The Tutte polynomial of the contraction of an edge `e` with distinct ends, as a sum over the
sets of edges of `G` without `e`, with ranks and nullities of these sets together with `e` taken
in `G`. -/
theorem tuttePolynomial_contract_eq_sum [DecidableEq β] (hV : V(G).Finite) (hE : E(G).Finite)
    {e : β} {u v : α} (h : G.IsLink e u v) (huv : u ≠ v) {f : α → α'}
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    ((G.map f).deleteEdges {e}).tuttePolynomialB =
      ∑ A ∈ (hE.toFinset.erase e).powerset,
        (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (insert e (A : Set β))) *
          (X 1 - 1) ^ G.nullity (insert e (A : Set β)) := by
  have hES : E((G.map f).deleteEdges {e}) = ((hE.toFinset.erase e : Finset β) : Set β) := by
    rw [coe_toFinset_erase, edgeSet_deleteEdges, edgeSet_map]
  have hVK : V((G.map f).deleteEdges {e}).Finite := hV.image f
  rw [tuttePolynomial_eq_sum_of_edgeSet_eq (G := (G.map f).deleteEdges {e}) hVK hES
    (Finset.finite_toSet _), Finset.finite_toSet_toFinset]
  have heS : e ∉ ((hE.toFinset.erase e : Finset β) : Set β) := fun h' =>
    Finset.notMem_erase e hE.toFinset h'
  have hins : insert e ((hE.toFinset.erase e : Finset β) : Set β) = E(G) := by
    rw [coe_toFinset_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.edge_mem]
  have hS := rank_contract_add_one hV h huv heS hf
  rw [hins] at hS
  refine Finset.sum_congr rfl fun A hA => ?_
  have heA : e ∉ (A : Set β) := fun h' =>
    Finset.notMem_erase e hE.toFinset (Finset.mem_powerset.mp hA h')
  have hA' := rank_contract_add_one hV h huv heA hf
  rw [nullity_contract hV hE h huv heA hf]
  congr 2
  omega

/-- **Deletion and contraction.** For an edge `e` of a finite multigraph that is not a loop and
whose deletion does not raise the number of components, the Tutte polynomial is the sum of those
of the graph without `e` and of the graph with `e` contracted. -/
theorem tuttePolynomial_eq_deleteEdges_add_contract (hV : V(G).Finite) (hE : E(G).Finite)
    {e : β} {u v : α} (h : G.IsLink e u v) (huv : u ≠ v) {f : α → α'}
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB) :
    G.tuttePolynomialB =
      (G.deleteEdges {e}).tuttePolynomialB + ((G.map f).deleteEdges {e}).tuttePolynomialB := by
  classical
  rw [tuttePolynomial_eq_sum_add_sum_insert hV hE h.edge_mem,
    tuttePolynomial_deleteEdges_singleton_eq_sum hV hE e,
    tuttePolynomial_contract_eq_sum hV hE h huv hf, rank_edgeSet_sdiff_singleton, hb,
    ← rank_edgeSet]

/-- **A loop.** For a loop `e` of a finite multigraph, the Tutte polynomial is `y` times that of
the graph without `e`. -/
theorem tuttePolynomial_eq_X_mul_deleteEdges_of_isLoopAt (hV : V(G).Finite) (hE : E(G).Finite)
    {e : β} {u : α} (h : G.IsLoopAt e u) :
    G.tuttePolynomialB = X 1 * (G.deleteEdges {e}).tuttePolynomialB := by
  classical
  have hEe : insert e (E(G) \ {e}) = E(G) := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.edge_mem]
  have hr : G.rank E(G) = G.rank (E(G) \ {e}) := by
    conv_lhs => rw [← hEe]
    exact rank_insert_of_isLoopAt h
  rw [tuttePolynomial_eq_sum_add_sum_insert hV hE h.edge_mem,
    tuttePolynomial_deleteEdges_singleton_eq_sum hV hE e, ← hr]
  have h2 : ∀ A ∈ (hE.toFinset.erase e).powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (insert e (A : Set β))) *
          (X 1 - 1) ^ G.nullity (insert e (A : Set β)) =
        (X 1 - 1) * ((X 0 - 1) ^ (G.rank E(G) - G.rank (A : Set β)) *
          (X 1 - 1) ^ G.nullity (A : Set β)) := by
    intro A hA
    have heA : e ∉ (A : Set β) := fun h' =>
      Finset.notMem_erase e hE.toFinset (Finset.mem_powerset.mp hA h')
    have h3 : E(G) ∩ insert e (A : Set β) = insert e (E(G) ∩ A) := by
      rw [Set.inter_insert_of_mem h.edge_mem]
    have h4 : (insert e (E(G) ∩ (A : Set β))).ncard = (E(G) ∩ (A : Set β)).ncard + 1 :=
      Set.ncard_insert_of_notMem (fun h' => heA h'.2) (hE.subset Set.inter_subset_left)
    have h5 := rank_le_ncard_edgeSet_inter hV hE (A : Set β)
    have h6 : G.nullity (insert e (A : Set β)) = G.nullity (A : Set β) + 1 := by
      unfold nullity
      rw [rank_insert_of_isLoopAt h, h3, h4]
      omega
    rw [rank_insert_of_isLoopAt h, h6, pow_succ]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  ring

/-- The two ends of a bridge are not joined by a path in the subgraph spanned by a set of edges
without the bridge. -/
theorem not_reachable_restrict_of_bridge (hV : V(G).Finite) {e : β} {u v : α}
    (h : G.IsLink e u v) (hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1)
    {A : Set β} (hA : A ⊆ E(G) \ {e}) :
    ¬ (G.restrict A).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ := by
  intro hr
  have hle : (G.restrict A).toSimpleGraph ≤ (G.restrict (E(G) \ {e})).toSimpleGraph := by
    rintro x y ⟨hne, e', he', hl⟩
    exact ⟨hne, e', hA he', hl⟩
  have hr' : (G.restrict (E(G) \ {e})).toSimpleGraph.Reachable ⟨u, h.left_mem⟩
      ⟨v, h.right_mem⟩ := hr.mono hle
  have h1 := natCard_connectedComponent_restrict_insert_of_reachable h hr'
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.edge_mem, restrict_self,
    restrict_edgeSet_sdiff_eq_deleteEdges] at h1
  simp only [← numComponents_eq_natCard] at h1
  have h2 : G.numComponentsB = (G.deleteEdges {e}).numComponentsB := h1
  have : Finite V(G) := hV
  omega

/-- **A bridge, deletion form.** For an edge `e` of a finite multigraph whose deletion raises the
number of components by one, the Tutte polynomial is `x` times that of the graph without `e`. -/
theorem tuttePolynomial_eq_X_mul_deleteEdges_of_bridge (hV : V(G).Finite) (hE : E(G).Finite)
    {e : β} {u v : α} (h : G.IsLink e u v)
    (hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1) :
    G.tuttePolynomialB = X 0 * (G.deleteEdges {e}).tuttePolynomialB := by
  classical
  have hEe : insert e (E(G) \ {e}) = E(G) := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.edge_mem]
  have hr : G.rank E(G) = G.rank (E(G) \ {e}) + 1 := by
    conv_lhs => rw [← hEe]
    exact rank_insert_of_not_reachable hV h
      (not_reachable_restrict_of_bridge hV h hb subset_rfl)
  rw [tuttePolynomial_eq_sum_add_sum_insert hV hE h.edge_mem,
    tuttePolynomial_deleteEdges_singleton_eq_sum hV hE e]
  have hsub : ∀ A ∈ (hE.toFinset.erase e).powerset, (A : Set β) ⊆ E(G) \ {e} := by
    intro A hA
    rw [← coe_toFinset_erase hE e]
    exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
  have h1 : ∀ A ∈ (hE.toFinset.erase e).powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (A : Set β)) *
          (X 1 - 1) ^ G.nullity (A : Set β) =
        (X 0 - 1) * ((X 0 - 1) ^ (G.rank (E(G) \ {e}) - G.rank (A : Set β)) *
          (X 1 - 1) ^ G.nullity (A : Set β)) := by
    intro A hA
    have hle := rank_le_rank_of_subset hV (hsub A hA)
    have : G.rank E(G) - G.rank (A : Set β) =
        (G.rank (E(G) \ {e}) - G.rank (A : Set β)) + 1 := by omega
    rw [this, pow_succ]
    ring
  have h2 : ∀ A ∈ (hE.toFinset.erase e).powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (insert e (A : Set β))) *
          (X 1 - 1) ^ G.nullity (insert e (A : Set β)) =
        (X 0 - 1) ^ (G.rank (E(G) \ {e}) - G.rank (A : Set β)) *
          (X 1 - 1) ^ G.nullity (A : Set β) := by
    intro A hA
    have hAe := hsub A hA
    have heA : e ∉ (A : Set β) := fun h' => (hAe h').2 rfl
    have h3 : E(G) ∩ insert e (A : Set β) = insert e (E(G) ∩ A) := by
      rw [Set.inter_insert_of_mem h.edge_mem]
    have h4 : (insert e (E(G) ∩ (A : Set β))).ncard = (E(G) ∩ (A : Set β)).ncard + 1 :=
      Set.ncard_insert_of_notMem (fun h' => heA h'.2) (hE.subset Set.inter_subset_left)
    have h5 : G.rank (insert e (A : Set β)) = G.rank (A : Set β) + 1 :=
      rank_insert_of_not_reachable hV h (not_reachable_restrict_of_bridge hV h hb hAe)
    have h6 : G.nullity (insert e (A : Set β)) = G.nullity (A : Set β) := by
      unfold nullity
      rw [h5, h3, h4]
      omega
    rw [h5, h6, hr]
    congr 2
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum]
  ring

/-- **A bridge, contraction form.** For an edge `e` of a finite multigraph whose deletion raises
the number of components by one, the Tutte polynomial is `x` times that of the graph with `e`
contracted. -/
theorem tuttePolynomial_eq_X_mul_contract_of_bridge (hV : V(G).Finite) (hE : E(G).Finite)
    {e : β} {u v : α} (h : G.IsLink e u v) {f : α → α'}
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1) :
    G.tuttePolynomialB = X 0 * ((G.map f).deleteEdges {e}).tuttePolynomialB := by
  classical
  have huv : u ≠ v := by
    rintro rfl
    exact not_reachable_restrict_of_bridge hV h hb (A := ∅) (Set.empty_subset _)
      (SimpleGraph.Reachable.refl _)
  have hEe : insert e (E(G) \ {e}) = E(G) := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.edge_mem]
  have hr : G.rank E(G) = G.rank (E(G) \ {e}) + 1 := by
    conv_lhs => rw [← hEe]
    exact rank_insert_of_not_reachable hV h
      (not_reachable_restrict_of_bridge hV h hb subset_rfl)
  rw [tuttePolynomial_eq_X_mul_deleteEdges_of_bridge hV hE h hb,
    tuttePolynomial_deleteEdges_singleton_eq_sum hV hE e,
    tuttePolynomial_contract_eq_sum hV hE h huv hf]
  congr 1
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAe : (A : Set β) ⊆ E(G) \ {e} := by
    rw [← coe_toFinset_erase hE e]
    exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
  have heA : e ∉ (A : Set β) := fun h' => (hAe h').2 rfl
  have h3 : E(G) ∩ insert e (A : Set β) = insert e (E(G) ∩ A) := by
    rw [Set.inter_insert_of_mem h.edge_mem]
  have h4 : (insert e (E(G) ∩ (A : Set β))).ncard = (E(G) ∩ (A : Set β)).ncard + 1 :=
    Set.ncard_insert_of_notMem (fun h' => heA h'.2) (hE.subset Set.inter_subset_left)
  have h5 : G.rank (insert e (A : Set β)) = G.rank (A : Set β) + 1 :=
    rank_insert_of_not_reachable hV h (not_reachable_restrict_of_bridge hV h hb hAe)
  have h6 : G.nullity (insert e (A : Set β)) = G.nullity (A : Set β) := by
    unfold nullity
    rw [h5, h3, h4]
    omega
  rw [h5, h6, hr]
  congr 2
  omega

/-! ### The expansion through numbers of components -/

/-- The Tutte polynomial of a finite multigraph through numbers of components: the sum over the
sets `A` of edges of `(x - 1) ^ (c(A) - c(E)) * (y - 1) ^ (|A| + c(A) - |V|)`, where `c(A)` is the
number of components of the spanning subgraph with edge set `A`. -/
theorem tuttePolynomial_eq_sum_numComponents (hV : V(G).Finite) (hE : E(G).Finite) :
    G.tuttePolynomialB = ∑ A ∈ hE.toFinset.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
          ((G.restrict (A : Set β)).numComponentsB - G.numComponentsB) *
        (X 1 - 1) ^ (A.card + (G.restrict (A : Set β)).numComponentsB - V(G).ncard) := by
  rw [tuttePolynomial_eq_sum hV hE]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAE : (A : Set β) ⊆ E(G) := by
    intro a ha
    have := Finset.mem_powerset.mp hA ha
    simpa using this
  have h1 := numComponents_restrict_le_ncard hV (A : Set β)
  have h2 : G.rank E(G) - G.rank (A : Set β) =
      (G.restrict (A : Set β)).numComponentsB - G.numComponentsB := by
    rw [rank_edgeSet]
    simp only [rank_eq_sub_numComponents]
    omega
  have h3 : G.nullity (A : Set β) =
      A.card + (G.restrict (A : Set β)).numComponentsB - V(G).ncard := by
    unfold nullity
    simp only [rank_eq_sub_numComponents]
    rw [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset]
    omega
  rw [h2, h3]

/-- The Tutte polynomial of a finite multigraph without any subtraction: multiplied by
`(x - 1) ^ c(E) * (y - 1) ^ |V|` it is the sum over the sets `A` of edges of
`(x - 1) ^ c(A) * (y - 1) ^ (|A| + c(A))`, where `c(A)` is the number of components of the
spanning subgraph with edge set `A`. -/
theorem pow_mul_pow_mul_tuttePolynomial (hV : V(G).Finite) (hE : E(G).Finite) :
    (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ G.numComponentsB * (X 1 - 1) ^ V(G).ncard *
        G.tuttePolynomialB =
      ∑ A ∈ hE.toFinset.powerset,
        (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.restrict (A : Set β)).numComponentsB *
          (X 1 - 1) ^ (A.card + (G.restrict (A : Set β)).numComponentsB) := by
  rw [tuttePolynomial_eq_sum hV hE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAE : (A : Set β) ⊆ E(G) := by
    intro a ha
    have := Finset.mem_powerset.mp hA ha
    simpa using this
  have h1 := numComponents_restrict_le_ncard hV (A : Set β)
  have h0 := rank_le_rank_of_subset hV hAE
  have h4 := rank_le_ncard_edgeSet_inter hV hE (A : Set β)
  rw [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset] at h4
  have h2 : G.numComponentsB + (G.rank E(G) - G.rank (A : Set β)) =
      (G.restrict (A : Set β)).numComponentsB := by
    have h5 := numComponents_restrict_le_ncard hV E(G)
    rw [restrict_self] at h5
    rw [rank_edgeSet] at h0 ⊢
    simp only [rank_eq_sub_numComponents] at h0 ⊢
    omega
  have h3 : V(G).ncard + G.nullity (A : Set β) =
      A.card + (G.restrict (A : Set β)).numComponentsB := by
    unfold nullity
    rw [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset]
    simp only [rank_eq_sub_numComponents] at h4 ⊢
    omega
  rw [← h3, ← h2, pow_add, pow_add]
  ring

/-! ### Graphs of bridges and loops, and non-negative coefficients -/

/-- Deleting a loop does not change the number of components. -/
theorem numComponents_deleteEdges_of_isLoopAt {e : β} {u : α} (h : G.IsLoopAt e u) :
    (G.deleteEdges {e}).numComponentsB = G.numComponentsB := by
  have h1 := natCard_connectedComponent_restrict_insert_of_reachable (A := E(G) \ {e})
    (u := u) (v := u) h (SimpleGraph.Reachable.refl _)
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.edge_mem, restrict_self,
    restrict_edgeSet_sdiff_eq_deleteEdges] at h1
  simp only [← numComponents_eq_natCard] at h1
  exact h1.symm

/-- Deleting an edge with two distinct ends either keeps the number of components or raises it by
one. -/
theorem numComponents_deleteEdges_eq_or_eq_add_one (hV : V(G).Finite) {e : β} {u v : α}
    (h : G.IsLink e u v) :
    (G.deleteEdges {e}).numComponentsB = G.numComponentsB ∨
      (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1 := by
  by_cases hr : (G.restrict (E(G) \ {e})).toSimpleGraph.Reachable ⟨u, h.left_mem⟩
      ⟨v, h.right_mem⟩
  · have h1 := natCard_connectedComponent_restrict_insert_of_reachable h hr
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.edge_mem, restrict_self,
      restrict_edgeSet_sdiff_eq_deleteEdges] at h1
    simp only [← numComponents_eq_natCard] at h1
    exact Or.inl h1.symm
  · have h1 := natCard_connectedComponent_restrict_insert_of_not_reachable hV h hr
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.edge_mem, restrict_self,
      restrict_edgeSet_sdiff_eq_deleteEdges] at h1
    simp only [← numComponents_eq_natCard] at h1
    exact Or.inr h1.symm

/-- A bridge stays a bridge when another edge is deleted. -/
theorem numComponents_deleteEdges_deleteEdges_of_bridge (hV : V(G).Finite) {e e' : β} {u v : α}
    (h : G.IsLink e' u v) (hne : e' ≠ e)
    (hb : (G.deleteEdges {e'}).numComponentsB = G.numComponentsB + 1) :
    ((G.deleteEdges {e}).deleteEdges {e'}).numComponentsB =
      (G.deleteEdges {e}).numComponentsB + 1 := by
  have hr := not_reachable_restrict_of_bridge hV h hb (A := E(G) \ ({e} ∪ {e'}))
    (fun a ha => ⟨ha.1, fun ha' => ha.2 (Or.inr ha')⟩)
  have h1 := natCard_connectedComponent_restrict_insert_of_not_reachable hV h hr
  have h2 : insert e' (E(G) \ ({e} ∪ {e'})) = E(G) \ {e} := by
    ext a
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨ha, hna⟩)
      · exact ⟨h.edge_mem, hne⟩
      · exact ⟨ha, fun hae => hna (Or.inl hae)⟩
    · rintro ⟨ha, hae⟩
      by_cases hae' : a = e'
      · exact Or.inl hae'
      · exact Or.inr ⟨ha, fun h' => h'.elim hae hae'⟩
  rw [h2, restrict_edgeSet_sdiff_eq_deleteEdges, restrict_edgeSet_sdiff_eq_deleteEdges] at h1
  simp only [← numComponents_eq_natCard] at h1
  rw [deleteEdges_deleteEdges]
  exact h1.symm

/-- The Tutte polynomial of a finite multigraph without edges is `1`. -/
theorem tuttePolynomial_of_edgeSet_eq_empty (hV : V(G).Finite) (hE : E(G) = ∅) :
    G.tuttePolynomialB = 1 := by
  rw [tuttePolynomial_eq_sum_of_edgeSet_eq hV hE Set.finite_empty]
  simp [rank_empty_eq_zero, nullity_empty_eq_zero]

/-- A finite multigraph each of whose edges is a loop or a bridge has Tutte polynomial
`x ^ i * y ^ j`, where `j` is the number of loops and `i` the number of the other edges. -/
theorem tuttePolynomial_of_forall_isLoopAt_or_bridge (hV : V(G).Finite) (hE : E(G).Finite)
    (h : ∀ e ∈ E(G), (∃ u, G.IsLoopAt e u) ∨
      (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1) :
    G.tuttePolynomialB =
      X 0 ^ {e | e ∈ E(G) ∧ ¬ ∃ u, G.IsLoopAt e u}.ncard *
        X 1 ^ {e | ∃ u, G.IsLoopAt e u}.ncard := by
  induction hn : E(G).ncard generalizing G with
  | zero =>
    have hE0 : E(G) = ∅ := (Set.ncard_eq_zero hE).mp hn
    have h1 : {e | e ∈ E(G) ∧ ¬ ∃ u, G.IsLoopAt e u} = ∅ := by
      ext e
      simp [hE0]
    have h2 : {e | ∃ u, G.IsLoopAt e u} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, hu⟩
      have := hu.edge_mem
      rw [hE0] at this
      exact this
    rw [h1, h2, tuttePolynomial_of_edgeSet_eq_empty hV hE0]
    simp
  | succ n ih =>
    obtain ⟨e, he⟩ : E(G).Nonempty := by
      rw [← Set.ncard_pos hE]
      omega
    have hV' : V(G.deleteEdges {e}).Finite := hV
    have hE' : E(G.deleteEdges {e}).Finite := hE.subset (by simp)
    have hn' : E(G.deleteEdges {e}).ncard = n := by
      have := Set.ncard_sdiff_singleton_add_one he hE
      rw [edgeSet_deleteEdges]
      omega
    have h' : ∀ e' ∈ E(G.deleteEdges {e}), (∃ u, (G.deleteEdges {e}).IsLoopAt e' u) ∨
        ((G.deleteEdges {e}).deleteEdges {e'}).numComponentsB =
          (G.deleteEdges {e}).numComponentsB + 1 := by
      intro e' he'
      rw [edgeSet_deleteEdges] at he'
      rcases h e' he'.1 with ⟨u, hu⟩ | hb
      · exact Or.inl ⟨u, deleteEdges_isLoopAt.mpr ⟨hu, he'.2⟩⟩
      · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he'.1
        exact Or.inr (numComponents_deleteEdges_deleteEdges_of_bridge hV hxy he'.2 hb)
    have hL : {a | ∃ u, (G.deleteEdges {e}).IsLoopAt a u} = {a | ∃ u, G.IsLoopAt a u} \ {e} := by
      ext a
      simp only [Set.mem_ofPred_eq, deleteEdges_isLoopAt, Set.mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨u, hu, hae⟩
        exact ⟨⟨u, hu⟩, hae⟩
      · rintro ⟨⟨u, hu⟩, hae⟩
        exact ⟨u, hu, hae⟩
    have hN : {a | a ∈ E(G.deleteEdges {e}) ∧ ¬ ∃ u, (G.deleteEdges {e}).IsLoopAt a u} =
        {a | a ∈ E(G) ∧ ¬ ∃ u, G.IsLoopAt a u} \ {e} := by
      ext a
      simp only [Set.mem_ofPred_eq, deleteEdges_isLoopAt, Set.mem_singleton_iff, Set.mem_sdiff,
        edgeSet_deleteEdges]
      constructor
      · rintro ⟨⟨ha, hae⟩, hnl⟩
        exact ⟨⟨ha, fun ⟨u, hu⟩ => hnl ⟨u, hu, hae⟩⟩, hae⟩
      · rintro ⟨⟨ha, hnl⟩, hae⟩
        exact ⟨⟨ha, hae⟩, fun ⟨u, hu, _⟩ => hnl ⟨u, hu⟩⟩
    have hLfin : {a | ∃ u, G.IsLoopAt a u}.Finite :=
      hE.subset fun a ⟨u, hu⟩ => hu.edge_mem
    have hNfin : {a | a ∈ E(G) ∧ ¬ ∃ u, G.IsLoopAt a u}.Finite :=
      hE.subset fun a ha => ha.1
    have ih' := ih hV' hE' h' hn'
    rw [hL, hN] at ih'
    by_cases hl : ∃ u, G.IsLoopAt e u
    · obtain ⟨u, hu⟩ := hl
      have h1 := Set.ncard_sdiff_singleton_add_one (show e ∈ {a | ∃ u, G.IsLoopAt a u} from
        ⟨u, hu⟩) hLfin
      have h2 : {a | a ∈ E(G) ∧ ¬ ∃ u, G.IsLoopAt a u} \ {e} =
          {a | a ∈ E(G) ∧ ¬ ∃ u, G.IsLoopAt a u} :=
        Set.sdiff_singleton_eq_self fun ha => ha.2 ⟨u, hu⟩
      rw [tuttePolynomial_eq_X_mul_deleteEdges_of_isLoopAt hV hE hu, ih', h2, ← h1, pow_succ]
      ring
    · have hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1 :=
        (h e he).resolve_left hl
      obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
      have h1 := Set.ncard_sdiff_singleton_add_one
        (show e ∈ {a | a ∈ E(G) ∧ ¬ ∃ u, G.IsLoopAt a u} from ⟨he, hl⟩) hNfin
      have h2 : {a | ∃ u, G.IsLoopAt a u} \ {e} = {a | ∃ u, G.IsLoopAt a u} :=
        Set.sdiff_singleton_eq_self hl
      rw [tuttePolynomial_eq_X_mul_deleteEdges_of_bridge hV hE hxy hb, ih', h2, ← h1, pow_succ]
      ring

/-- The map that sends `v` to `u` and fixes every other point identifies `u` with `v` and nothing
else. -/
theorem ite_eq_ite_iff_eq_or [DecidableEq α] {u v : α} (x y : α) :
    ((if x = v then u else x) = if y = v then u else y) ↔
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases hx : x = v <;> by_cases hy : y = v
  · simp [hx, hy]
  · subst hx
    rw [if_pos rfl, if_neg hy]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
    · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
      · exact absurd h.symm hy
      · exact absurd h hy
      · exact h.symm
  · subst hy
    rw [if_neg hx, if_pos rfl]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨h, rfl⟩)
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h hx
      · exact h
      · exact absurd h hx
  · rw [if_neg hx, if_neg hy]
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hy
      · exact absurd h hx

/-- The coefficients of the Tutte polynomial of a multigraph are non-negative: a graph of bridges
and loops has a monomial, and otherwise the polynomial is the sum of those of two graphs with one
edge less. -/
theorem coeff_tuttePolynomial_nonneg (G : Graph α β) (m : Fin 2 →₀ ℕ) :
    0 ≤ MvPolynomial.coeff m G.tuttePolynomialB := by
  by_cases hV : V(G).Finite
  swap
  · rw [tuttePolynomial_of_infinite_vertexSet hV]
    simp
  by_cases hE : E(G).Finite
  swap
  · rw [tuttePolynomial_of_infinite_edgeSet hE]
    simp
  induction hn : E(G).ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases h : ∀ e ∈ E(G), (∃ u, G.IsLoopAt e u) ∨
        (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1
    · rw [tuttePolynomial_of_forall_isLoopAt_or_bridge hV hE h, X_pow_eq_monomial,
        X_pow_eq_monomial, monomial_mul, coeff_monomial]
      split_ifs <;> simp
    · push Not at h
      obtain ⟨e, he, hnl, hnb⟩ := h
      obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
      have hne : u ≠ v := by
        rintro rfl
        exact hnl u huv
      have hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB :=
        (numComponents_deleteEdges_eq_or_eq_add_one hV huv).resolve_right hnb
      classical
      have hf : ∀ x ∈ V(G), ∀ y ∈ V(G),
          ((fun a => if a = v then u else a) x = (fun a => if a = v then u else a) y) ↔
            x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
        fun x _ y _ => ite_eq_ite_iff_eq_or x y
      have hlt : (E(G) \ {e}).ncard < n := by
        have := Set.ncard_sdiff_singleton_add_one he hE
        omega
      rw [tuttePolynomial_eq_deleteEdges_add_contract hV hE huv hne hf hb, coeff_add]
      refine add_nonneg (ih _ hlt (G.deleteEdges {e}) hV (hE.subset (by simp)) ?_)
        (ih _ hlt ((G.map fun a => if a = v then u else a).deleteEdges {e}) (hV.image _)
          (hE.subset (by simp)) ?_)
      · rw [edgeSet_deleteEdges]
      · rw [edgeSet_deleteEdges, edgeSet_map]

/-- At a point with both coordinates at least `1`, the Tutte polynomial of a finite multigraph
takes a value at least `1`: a graph of bridges and loops has a monomial, and otherwise the
polynomial is the sum of those of two graphs with one edge less. In particular the value at
`(1, 1)` is positive. -/
theorem one_le_eval_tuttePolynomial {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (hV : V(G).Finite) (hE : E(G).Finite) {x y : R} (hx : 1 ≤ x)
    (hy : 1 ≤ y) :
    1 ≤ MvPolynomial.eval₂ (Int.castRingHom R) ![x, y] G.tuttePolynomialB := by
  induction hn : E(G).ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases h : ∀ e ∈ E(G), (∃ u, G.IsLoopAt e u) ∨
        (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1
    · rw [tuttePolynomial_of_forall_isLoopAt_or_bridge hV hE h]
      simp only [eval₂_mul, eval₂_pow, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) (one_le_pow₀ hy)
    · push Not at h
      obtain ⟨e, he, hnl, hnb⟩ := h
      obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
      have hne : u ≠ v := by
        rintro rfl
        exact hnl u huv
      have hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB :=
        (numComponents_deleteEdges_eq_or_eq_add_one hV huv).resolve_right hnb
      classical
      have hf : ∀ x ∈ V(G), ∀ y ∈ V(G),
          ((fun a => if a = v then u else a) x = (fun a => if a = v then u else a) y) ↔
            x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
        fun x _ y _ => ite_eq_ite_iff_eq_or x y
      have hlt : (E(G) \ {e}).ncard < n := by
        have := Set.ncard_sdiff_singleton_add_one he hE
        omega
      rw [tuttePolynomial_eq_deleteEdges_add_contract hV hE huv hne hf hb, eval₂_add]
      have h1 := ih _ hlt (G := G.deleteEdges {e}) hV (hE.subset (by simp))
        (by rw [edgeSet_deleteEdges])
      have h2 := ih _ hlt (G := (G.map fun a => if a = v then u else a).deleteEdges {e})
        (hV.image _) (hE.subset (by simp)) (by rw [edgeSet_deleteEdges, edgeSet_map])
      exact le_trans h1 (le_add_of_nonneg_right (le_trans zero_le_one h2))

/-! ### Products -/

variable {H K : Graph α β}

/-- A sum over the subsets of the union of two disjoint finite sets, of a function of the part in
the first set times a function of the part in the second, is the product of the two sums. -/
theorem sum_powerset_union_mul {R : Type*} [CommSemiring R] [DecidableEq β] (S T : Finset β)
    (hST : Disjoint S T) (f g : Finset β → R) :
    ∑ A ∈ (S ∪ T).powerset, f (A ∩ S) * g (A ∩ T) =
      (∑ A ∈ S.powerset, f A) * ∑ B ∈ T.powerset, g B := by
  induction T using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.union_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.inter_empty, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hA)]
  | insert t T ht ih =>
    have htS : t ∉ S := fun h => Finset.disjoint_left.mp hST h (Finset.mem_insert_self t T)
    have hST' : Disjoint S T := hST.mono_right (Finset.subset_insert t T)
    have htU : t ∉ S ∪ T := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact htS h
      · exact ht h
    rw [Finset.union_insert, Finset.sum_powerset_insert htU, Finset.sum_powerset_insert ht,
      mul_add, ← ih hST' g, ← ih hST' (fun B => g (insert t B))]
    congr 1
    · refine Finset.sum_congr rfl fun A hA => ?_
      have htA : t ∉ A := fun h => htU (Finset.mem_powerset.mp hA h)
      rw [Finset.inter_insert_of_notMem htA]
    · refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.insert_inter_of_notMem htS, ← Finset.insert_inter_distrib]

/-- **Products.** Let `K` be the union of two multigraphs `G` and `H` with disjoint edge sets
whose vertex sets meet in at most one vertex: a disjoint union or a one-point join. The Tutte
polynomial of `K` is the product of those of `G` and `H`. -/
theorem tuttePolynomial_eq_mul_of_union (hVK : V(K) = V(G) ∪ V(H))
    (hW : (V(G) ∩ V(H)).Subsingleton) (hE : Disjoint E(G) E(H))
    (hK : ∀ e x y, K.IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y) :
    K.tuttePolynomialB = G.tuttePolynomialB * H.tuttePolynomialB := by
  classical
  have hEK : E(K) = E(G) ∪ E(H) := edgeSet_eq_union_of_isLink_iff hK
  by_cases hVG : V(G).Finite
  swap
  · rw [tuttePolynomial_of_infinite_vertexSet hVG, zero_mul]
    exact tuttePolynomial_of_infinite_vertexSet
      fun h => hVG (h.subset (hVK ▸ Set.subset_union_left))
  by_cases hVH : V(H).Finite
  swap
  · rw [tuttePolynomial_of_infinite_vertexSet hVH, mul_zero]
    exact tuttePolynomial_of_infinite_vertexSet
      fun h => hVH (h.subset (hVK ▸ Set.subset_union_right))
  by_cases hEG : E(G).Finite
  swap
  · rw [tuttePolynomial_of_infinite_edgeSet hEG, zero_mul]
    exact tuttePolynomial_of_infinite_edgeSet
      fun h => hEG (h.subset (hEK ▸ Set.subset_union_left))
  by_cases hEH : E(H).Finite
  swap
  · rw [tuttePolynomial_of_infinite_edgeSet hEH, mul_zero]
    exact tuttePolynomial_of_infinite_edgeSet
      fun h => hEH (h.subset (hEK ▸ Set.subset_union_right))
  have hVKf : V(K).Finite := hVK ▸ hVG.union hVH
  have hES : E(K) = ((hEG.toFinset ∪ hEH.toFinset : Finset β) : Set β) := by
    rw [hEK, Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
  have hdisj : Disjoint hEG.toFinset hEH.toFinset := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact Set.disjoint_left.mp hE ((Set.Finite.mem_toFinset hEG).mp ha)
      ((Set.Finite.mem_toFinset hEH).mp hb)
  have hcoeG : ∀ A : Finset β, ((A ∩ hEG.toFinset : Finset β) : Set β) = E(G) ∩ A := by
    intro A
    rw [Finset.coe_inter, Set.Finite.coe_toFinset, Set.inter_comm]
  have hcoeH : ∀ A : Finset β, ((A ∩ hEH.toFinset : Finset β) : Set β) = E(H) ∩ A := by
    intro A
    rw [Finset.coe_inter, Set.Finite.coe_toFinset, Set.inter_comm]
  rw [tuttePolynomial_eq_sum hVG hEG, tuttePolynomial_eq_sum hVH hEH,
    tuttePolynomial_eq_sum_of_edgeSet_eq hVKf hES (Finset.finite_toSet _),
    Finset.finite_toSet_toFinset, ← sum_powerset_union_mul _ _ hdisj]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hrE : K.rank ((hEG.toFinset ∪ hEH.toFinset : Finset β) : Set β) =
      G.rank E(G) + H.rank E(H) := by
    rw [rank_eq_add_of_union hW hE hK hVG hVH hVKf (Finset.finite_toSet _), ← hES, hEK,
      ← rank_edgeSet_inter G, ← rank_edgeSet_inter H, Set.inter_eq_self_of_subset_left
        Set.subset_union_left, Set.inter_eq_self_of_subset_left Set.subset_union_right]
  have hr := rank_eq_add_of_union hW hE hK hVG hVH hVKf (Finset.finite_toSet A)
  have hn := nullity_eq_add_of_union hW hE hK hVG hVH hVKf hEG hEH (Finset.finite_toSet A)
  have h1 : G.rank (A : Set β) ≤ G.rank E(G) := by
    rw [← rank_edgeSet_inter G (A : Set β)]
    exact rank_le_rank_of_subset hVG Set.inter_subset_left
  have h2 : H.rank (A : Set β) ≤ H.rank E(H) := by
    rw [← rank_edgeSet_inter H (A : Set β)]
    exact rank_le_rank_of_subset hVH Set.inter_subset_left
  have h3 : G.rank E(G) + H.rank E(H) - (G.rank (A : Set β) + H.rank (A : Set β)) =
      (G.rank E(G) - G.rank (A : Set β)) + (H.rank E(H) - H.rank (A : Set β)) := by
    omega
  rw [hrE, hr, hn, h3, hcoeG, hcoeH, rank_edgeSet_inter, rank_edgeSet_inter,
    nullity_edgeSet_inter, nullity_edgeSet_inter, pow_add, pow_add]
  ring

/-! ### Evaluations through numbers of components -/

open Classical in
/-- At `x = 2`, `y = 1` the Tutte polynomial of a finite multigraph is the number of its spanning
forests: the sets `A` of edges with `|A| + c(A) = |V|`, where `c(A)` is the number of components
of the spanning subgraph with edge set `A`. -/
theorem eval_two_one_tuttePolynomial_eq_card_forests (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![2, 1] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        A.card + (G.restrict (A : Set β)).numComponentsB = V(G).ncard).card : ℤ) := by
  rw [eval_two_one_tuttePolynomial hV hE]
  congr 2
  refine Finset.filter_congr fun A hA => ?_
  have hAE : (A : Set β) ⊆ E(G) := by
    intro a ha
    have := Finset.mem_powerset.mp hA ha
    simpa using this
  have h1 := numComponents_restrict_le_ncard hV (A : Set β)
  have h2 := rank_le_ncard_edgeSet_inter hV hE (A : Set β)
  rw [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset] at h2
  unfold nullity
  rw [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset]
  simp only [rank_eq_sub_numComponents] at h2 ⊢
  omega

open Classical in
/-- At `x = 1`, `y = 2` the Tutte polynomial of a connected finite multigraph is the number of its
connected spanning subgraphs: the sets `A` of edges such that the spanning subgraph with edge set
`A` has one component. -/
theorem eval_one_two_tuttePolynomial_of_connected (hV : V(G).Finite) (hE : E(G).Finite)
    (hc : G.numComponentsB = 1) :
    MvPolynomial.eval ![1, 2] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        (G.restrict (A : Set β)).numComponentsB = 1).card : ℤ) := by
  rw [eval_one_two_tuttePolynomial hV hE]
  congr 2
  refine Finset.filter_congr fun A hA => ?_
  have hAE : (A : Set β) ⊆ E(G) := by
    intro a ha
    have := Finset.mem_powerset.mp hA ha
    simpa using this
  have h1 := numComponents_restrict_le_ncard hV (A : Set β)
  have h0 := rank_le_rank_of_subset hV hAE
  have h5 := numComponents_restrict_le_ncard hV E(G)
  rw [restrict_self] at h5
  rw [rank_edgeSet] at h0 ⊢
  simp only [rank_eq_sub_numComponents] at h0 ⊢
  omega

open Classical in
/-- At `x = y = 1` the Tutte polynomial of a connected finite multigraph is the number of its
spanning trees: the sets `A` of `|V| - 1` edges such that the spanning subgraph with edge set `A`
has one component. -/
theorem eval_one_one_tuttePolynomial_of_connected (hV : V(G).Finite) (hE : E(G).Finite)
    (hc : G.numComponentsB = 1) :
    MvPolynomial.eval ![1, 1] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        (G.restrict (A : Set β)).numComponentsB = 1 ∧ A.card + 1 = V(G).ncard).card : ℤ) := by
  rw [eval_one_one_tuttePolynomial hV hE]
  congr 2
  refine Finset.filter_congr fun A hA => ?_
  have hAE : (A : Set β) ⊆ E(G) := by
    intro a ha
    have := Finset.mem_powerset.mp hA ha
    simpa using this
  have h1 := numComponents_restrict_le_ncard hV (A : Set β)
  have h0 := rank_le_rank_of_subset hV hAE
  have h2 := rank_le_ncard_edgeSet_inter hV hE (A : Set β)
  rw [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset] at h2
  have h5 := numComponents_restrict_le_ncard hV E(G)
  rw [restrict_self] at h5
  unfold nullity
  rw [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset]
  rw [rank_edgeSet] at h0 ⊢
  simp only [rank_eq_sub_numComponents] at h0 h2 ⊢
  omega

/-! ### Duality -/

/-- **Duality.** Let `G` and `H` be finite multigraphs with the same edges such that the rank of
`H` is dual to the rank of `G`: `r_H(A) = |A| - r_G(E) + r_G(E \ A)` for every set `A` of edges,
as it is for a plane graph and its dual. Then the Tutte polynomial of `H` is that of `G` with the
two variables exchanged. -/
theorem tuttePolynomial_eq_rename_swap_of_dual_rank {H : Graph α' β} (hVG : V(G).Finite)
    (hVH : V(H).Finite) (hE : E(G).Finite) (hEH : E(H) = E(G))
    (hr : ∀ A ⊆ E(G), H.rank A + G.rank E(G) = A.ncard + G.rank (E(G) \ A)) :
    H.tuttePolynomialB = rename (Equiv.swap (0 : Fin 2) 1) G.tuttePolynomialB := by
  classical
  rw [tuttePolynomial_eq_sum hVG hE, tuttePolynomial_eq_sum_of_edgeSet_eq hVH hEH hE, map_sum]
  refine Finset.sum_nbij' (fun A => hE.toFinset \ A) (fun A => hE.toFinset \ A) ?_ ?_ ?_ ?_ ?_
  · intro A _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro A _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro A hA
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA)
  · intro A hA
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA)
  · intro A hA
    have hAE : (A : Set β) ⊆ E(G) := by
      intro a ha
      have := Finset.mem_powerset.mp hA ha
      simpa using this
    have hcoe : ((hE.toFinset \ A : Finset β) : Set β) = E(G) \ (A : Set β) := by
      rw [Finset.coe_sdiff, Set.Finite.coe_toFinset]
    have h1 := hr (A : Set β) hAE
    have h2 := hr E(G) subset_rfl
    rw [Set.sdiff_self, rank_empty_eq_zero] at h2
    have h3 := rank_le_ncard_edgeSet_inter hVG hE (E(G) \ (A : Set β))
    rw [Set.inter_eq_self_of_subset_right Set.sdiff_subset] at h3
    have h4 := rank_le_rank_of_subset hVG (Set.sdiff_subset : E(G) \ (A : Set β) ⊆ E(G))
    have h5 : (E(G) \ (A : Set β)).ncard + (A : Set β).ncard = E(G).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hAE hE
    have h6 : G.nullity (E(G) \ (A : Set β)) = H.rank E(G) - H.rank (A : Set β) := by
      unfold nullity
      rw [Set.inter_eq_self_of_subset_right Set.sdiff_subset]
      omega
    have h7 : H.nullity (A : Set β) = G.rank E(G) - G.rank (E(G) \ (A : Set β)) := by
      unfold nullity
      rw [hEH, Set.inter_eq_self_of_subset_right hAE]
      omega
    rw [hcoe, h6, h7]
    simp only [map_mul, map_pow, map_sub, map_one, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring

end Graph

import Canon.KLR.OrientedDatum
import Canon.Lemmas.KLR.Rescale
import Canon.RootSystem.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Orientations of graphs of finite type

A graph whose Cartan datum is of finite type is a forest, since the sum of the simple roots on a
cycle would have norm at most zero.  A forest is bipartite, so the signs `±1` of a colouring
carry the matrix `±(u - v)` of any orientation to the matrix `u + v` of the graph.

## Main results

* `KLRAlgebra.sum_card_adj_lt_of_isFiniteType`: few pairs of neighbours in every set of
  vertices of a graph of finite type.
* `KLRAlgebra.isAcyclic_of_isFiniteType`: a graph of finite type is a forest.
* `KLRAlgebra.exists_isRescaling_orientedDatum`: for an orientation of a bipartite graph the
  matrix of the graph is rescaled to the matrix of the orientation by signs.
-/

universe u v

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u}

/-- The norm of the sum of the simple roots on a set `S` of vertices is twice the number of
vertices less the number of ordered pairs of neighbours in `S`. -/
theorem rootNorm_indicator [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (S : Finset I) :
    (graphCartanDatum G).rootNorm (fun i => if i ∈ S then 1 else 0) =
      ∑ x ∈ S, (2 - ((S.filter fun y => G.Adj x y).card : ℤ)) := by
  have hw : ∀ x ∈ S, (graphCartanDatum G).toWeight (fun i => if i ∈ S then 1 else 0) x =
      2 - ((S.filter fun y => G.Adj x y).card : ℤ) := by
    intro x hx
    have hterm : ∀ y, (if y ∈ S then (1 : ℤ) else 0) • (graphCartanDatum G).simpleRoot y x =
        if y ∈ S then (if x = y then 2 else if G.Adj x y then (-1 : ℤ) else 0) else 0 := by
      intro y
      by_cases hy : y ∈ S
      · simp only [if_pos hy, one_smul]
        show graphForm G x y = _
        unfold graphForm
        split_ifs <;> simp_all
      · simp [hy]
    unfold CartanDatum.toWeight
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.add_sum_erase _ _ hx, if_pos rfl,
      Finset.sum_congr rfl fun y hy => if_neg (Ne.symm (Finset.ne_of_mem_erase hy)),
      Finset.sum_erase _ (by simp), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← Finset.sum_congr rfl hw]
  unfold CartanDatum.rootNorm CartanDatum.form
  refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_).symm.trans
    (Finset.sum_congr rfl fun x hx => ?_)
  · simp only [if_neg hx, zero_mul]
  · simp only [if_pos hx, one_mul]
    rw [show (graphCartanDatum G).d x = 1 from rfl, Nat.cast_one, one_mul]

/-- For a datum of finite type, a nonempty set of vertices has fewer ordered pairs of
neighbours than twice its size. -/
theorem sum_card_adj_lt_of_isFiniteType [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (h : (graphCartanDatum G).IsFiniteType) {S : Finset I}
    (hS : S.Nonempty) :
    ∑ x ∈ S, (S.filter fun y => G.Adj x y).card < 2 * S.card := by
  obtain ⟨v, hv⟩ := hS
  have h1 := h (fun i => if i ∈ S then 1 else 0) fun h0 => by simpa [hv] using congrFun h0 v
  rw [rootNorm_indicator, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : ((∑ x ∈ S, (S.filter fun y => G.Adj x y).card : ℕ) : ℤ) < ((2 * S.card : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h2

/-- A graph whose Cartan datum is of finite type has no cycles. -/
theorem isAcyclic_of_isFiniteType [Fintype I] (G : SimpleGraph I)
    (h : (graphCartanDatum G).IsFiniteType) : G.IsAcyclic := by
  classical
  intro v c hc
  let S : Finset I := c.support.toFinset
  -- every vertex of the cycle has two neighbours on it
  have hcard : ∀ x ∈ S, 2 ≤ (S.filter fun y => G.Adj x y).card := by
    intro x hx
    have hN : (c.toSubgraph.neighborSet x).ncard = 2 :=
      hc.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.1 hx)
    rw [← hN, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun y hy => ?_) (Finset.finite_toSet _)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, List.mem_toFinset]
    exact ⟨c.mem_verts_toSubgraph.1 (SimpleGraph.Subgraph.edge_vert _ hy.symm),
      c.toSubgraph.adj_sub hy⟩
  have h1 := sum_card_adj_lt_of_isFiniteType G h (S := S)
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  have h2 := S.card_nsmul_le_sum _ 2 hcard
  rw [smul_eq_mul] at h2
  omega

variable {k : Type v} [CommRing k]

/-- The value of `u + v` at `(a u, -a v)` is `a (u - v)`, read on the coefficients. -/
theorem coeff_X_add_X_rescale {a b s : k} {m : Fin 2 →₀ ℕ} {p : MvPolynomial (Fin 2) k} {t : k}
    (hp : p = MvPolynomial.C t * (MvPolynomial.X 0 - MvPolynomial.X 1)) (hb : b = -a)
    (hs : s * t = a) :
    a ^ m 0 * b ^ m 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k).coeff m =
      s * p.coeff m := by
  classical
  subst hp hb
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
    MvPolynomial.coeff_X, MvPolynomial.coeff_X, ← mul_assoc s, hs]
  by_cases h0 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) = m
  · subst h0
    simp [Finsupp.single_eq_single_iff]
  by_cases h1 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) = m
  · subst h1
    simp [Finsupp.single_eq_single_iff]
  simp [h0, h1]

variable [DecidableEq I] (D : Digraph I) [hD : Fact (D.toSimpleGraphStrict = ⊥)]

/-- For an orientation of a bipartite graph there are signs that carry the matrix `u + v` of the
graph to the matrix `±(u - v)` of the orientation. -/
theorem exists_isRescaling_orientedDatum (hcol : D.toSimpleGraphInclusive.Colorable 2) :
    ∃ (ε : I → kˣ) (η : I → I → kˣ),
      IsRescaling (graphDatum (k := k) D.toSimpleGraphInclusive)
        (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) ε η := by
  classical
  obtain ⟨C⟩ := hcol
  let ε : I → kˣ := fun i => if C i = 0 then 1 else -1
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by
    dsimp only [ε]
    split <;> simp
  have hneg : ∀ {i j}, D.toSimpleGraphInclusive.Adj i j → ε j = -ε i := fun {i j} hij => by
    have hne : C i ≠ C j := C.valid hij
    dsimp only [ε]
    revert hne
    generalize C i = x
    generalize C j = y
    fin_cases x <;> fin_cases y <;> simp
  refine ⟨ε, fun i j => if i = j then ε i else if D.Adj i j then ε j else 1,
    fun i => by rw [if_pos rfl, hsq], fun i j hij m => ?_⟩
  have hadj : D.toSimpleGraphInclusive.Adj i j ↔ D.Adj i j ∨ D.Adj j i := by
    unfold Digraph.toSimpleGraphInclusive
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩
  have hnot : ¬ (D.Adj i j ∧ D.Adj j i) := fun h => by
    have h' : D.toSimpleGraphStrict.Adj i j := ⟨hij, h.1, h.2⟩
    rw [hD.out] at h'
    exact h'
  have hQ : orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j =
      (-1) ^ (if D.Adj i j then 1 else 0) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^
        ((if D.Adj i j then 1 else 0) + (if D.Adj j i then 1 else 0)) := by
    unfold orientedDatum
    rw [if_neg hij]
    show (-1) ^ Nat.card (PLift (D.Adj i j)) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^
      (Nat.card (PLift (D.Adj i j)) + Nat.card (PLift (D.Adj j i))) = _
    rw [card_plift_prop, card_plift_prop]
  rw [if_neg hij, if_neg (Ne.symm hij)]
  by_cases h1 : D.Adj i j
  · have h2 : ¬ D.Adj j i := fun h => hnot ⟨h1, h⟩
    have hg : graphDatum (k := k) D.toSimpleGraphInclusive i j =
        MvPolynomial.X 0 + MvPolynomial.X 1 := by
      unfold graphDatum
      rw [if_neg hij, if_pos (hadj.2 (Or.inl h1))]
    rw [hg, if_pos h1, if_neg h2]
    refine coeff_X_add_X_rescale (t := -1) ?_ ?_ ?_
    · rw [hQ, if_pos h1, if_neg h2]
      simp
    · rw [hneg (hadj.2 (Or.inl h1)), Units.val_neg]
    · rw [hneg (hadj.2 (Or.inl h1)), Units.val_neg, Units.val_one, mul_one, mul_neg_one, neg_neg]
  · by_cases h2 : D.Adj j i
    · have hg : graphDatum (k := k) D.toSimpleGraphInclusive i j =
          MvPolynomial.X 0 + MvPolynomial.X 1 := by
        unfold graphDatum
        rw [if_neg hij, if_pos (hadj.2 (Or.inr h2))]
      rw [hg, if_neg h1, if_pos h2]
      refine coeff_X_add_X_rescale (t := 1) ?_ ?_ ?_
      · rw [hQ, if_neg h1, if_pos h2]
        simp
      · rw [hneg (hadj.2 (Or.inr h2)), Units.val_neg]
      · rw [Units.val_one, one_mul, mul_one]
    · have hg : graphDatum (k := k) D.toSimpleGraphInclusive i j = 1 := by
        unfold graphDatum
        rw [if_neg hij, if_neg fun h => (hadj.1 h).elim h1 h2]
      rw [hg, if_neg h1, if_neg h2, hQ, if_neg h1, if_neg h2]
      simp only [add_zero, pow_zero, mul_one, Units.val_one, one_mul, MvPolynomial.coeff_one]
      by_cases hm : 0 = m
      · subst hm
        simp
      · simp [hm]

end KLRAlgebra

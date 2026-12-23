import Canon.Lemmas.KhovanovRozansky.ClosedGraphCohomology
import Canon.Lemmas.KhovanovRozansky.TensorPowerSpan
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The graded cohomology of a closed graph for `n = 2`

For `n = 2` the cohomology of the factorization of a closed marked graph without unmarked loops
is isomorphic, as a graded vector space, to the `k`-th tensor power of `A = ℚ[X]/(X²)`, where `k`
is the number of circles left when the wide edges are deleted and `A` is graded with `1` in
degree `-1` and `X` in degree `1`.

The cohomology is the quotient of the polynomial ring on the marks by the ideal of the chosen
elements of the closing Koszul pairs, moved by the degree `-k` of its generator.  Modulo that
ideal every variable is, up to sign, the variable at the closing mark of its circle, whose square
vanishes; so the products of the closing variables over the sets of circles span the quotient,
and being `2 ^ k` in number they form a basis, the product over a set of `m` circles lying in
degree `2 m - k`.

## Main statements

* `KhovanovRozansky.ClosedGraph.exists_basis_closingMonomial`: the basis of the quotient.
* `KhovanovRozansky.ClosedGraph.exists_directSum_cohomology_linearEquiv_mem_iff`: the graded
  isomorphism for the factorization, in the parity of the number of wide edges plus `k`.
* `KhovanovRozansky.ClosedGraph.exists_cohomology_linearEquiv_mem_iff`: the graded isomorphism
  for the cohomology `H(Γ)`.
-/

open MvPolynomial MatrixFactorization MatrixFactorization.GradedFactorization

open scoped TensorProduct DirectSum

namespace KhovanovRozansky

namespace ClosedGraph

variable {M : Type} (Γ : ClosedGraph M)

/-- The closing mark of a circle: the mark at which its closing piece ends. -/
noncomputable def closingMark (c : Quot Γ.Joined) : M :=
  pieceHead (Γ.closingPiece c)

/-- The linear forms among the chosen elements lie in the ideal of the chosen elements. -/
theorem mem_ofList_of_mem_linearForms {x : MvPolynomial M ℚ} (hx : x ∈ Γ.linearForms) :
    x ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) :=
  Ideal.subset_span (Γ.perm_map_chosen_closingPairs.mem_iff.2 (List.mem_append_left _ hx))

/-- The span of the linear forms lies in the ideal of the chosen elements. -/
theorem mem_ofList_of_mem_linearSpan {x : MvPolynomial M ℚ} (hx : x ∈ Γ.linearSpan) :
    x ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) :=
  (Submodule.span_le
    (p := (Ideal.ofList (Γ.closingPairs.map Kos.chosen)).restrictScalars ℚ)).2
    (fun _ hy => Γ.mem_ofList_of_mem_linearForms hy) hx

/-- The square of the variable at the closing mark of a circle lies in the ideal of the chosen
elements. -/
theorem X_closingMark_sq_mem (c : Quot Γ.Joined) :
    (X (Γ.closingMark c) : MvPolynomial M ℚ) ^ 2
      ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) := by
  obtain ⟨q, hq⟩ := Γ.exists_mem_quadrics c
  have h1 : q ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) :=
    Ideal.subset_span (Γ.perm_map_chosen_closingPairs.mem_iff.2
      (List.mem_append_right _ (List.mem_map.2 ⟨_, hq, rfl⟩)))
  have h2 : q - C 3 * X (Γ.closingMark c) ^ 2
      ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) :=
    (Ideal.span_le.2 fun _ hy => Γ.mem_ofList_of_mem_linearForms hy)
      (Γ.sub_sq_mem_of_mem_quadrics hq)
  have h3 := Ideal.mul_mem_left _ (C (1 / 3 : ℚ)) (Ideal.sub_mem _ h1 h2)
  have e : C (1 / 3 : ℚ) * (q - (q - C 3 * X (Γ.closingMark c) ^ 2))
      = (X (Γ.closingMark c) : MvPolynomial M ℚ) ^ 2 := by
    rw [sub_sub_cancel, ← mul_assoc, ← C_mul]
    norm_num
  rwa [e] at h3

/-- Modulo the ideal of the chosen elements, the variable at a mark is the variable at the
closing mark of its circle, or its negative. -/
theorem X_sub_or_add_mem (i : M) :
    (X i - X (Γ.closingMark (Γ.circleOf i)) : MvPolynomial M ℚ)
        ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) ∨
      (X i + X (Γ.closingMark (Γ.circleOf i)) : MvPolynomial M ℚ)
        ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) := by
  rcases Γ.sub_or_add_mem_linearSpan
    (Quot.eqvGen_exact (Γ.circleOf_closingPiece (Γ.circleOf i)).symm) with h | h
  · exact Or.inl (Γ.mem_ofList_of_mem_linearSpan h)
  · exact Or.inr (Γ.mem_ofList_of_mem_linearSpan h)

/-- The product of the variables at the closing marks of a set of circles. -/
noncomputable def closingMonomial (S : Finset (Quot Γ.Joined)) : MvPolynomial M ℚ :=
  ∏ c ∈ S, X (Γ.closingMark c)

/-- Modulo the ideal of the chosen elements, every monomial is a multiple of the product of the
variables at the closing marks of a set of circles, as many as the degree of the monomial if
the multiple is not zero. -/
theorem exists_monomial_sub_mem (d : M →₀ ℕ) (a : ℚ) :
    ∃ (S : Finset (Quot Γ.Joined)) (ε : ℚ), (ε = 0 ∨ S.card = d.degree) ∧
      monomial d a - C ε * Γ.closingMonomial S
        ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) := by
  classical
  have key : ∀ s a, ∃ (S : Finset (Quot Γ.Joined)) (ε : ℚ) (m : ℕ), (ε = 0 ∨ S.card = m) ∧
      (monomial s a : MvPolynomial M ℚ) - C ε * Γ.closingMonomial S
        ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) ∧
      ∀ e, coeff e (monomial s a : MvPolynomial M ℚ) ≠ 0 → e.degree = m := by
    refine induction_on_monomial
      (motive := fun p => ∃ (S : Finset (Quot Γ.Joined)) (ε : ℚ) (m : ℕ), (ε = 0 ∨ S.card = m) ∧
        p - C ε * Γ.closingMonomial S ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) ∧
        ∀ e, coeff e p ≠ 0 → e.degree = m) ?_ ?_
    · intro a
      refine ⟨∅, a, 0, Or.inr rfl, ?_, fun e he => ?_⟩
      · rw [closingMonomial, Finset.prod_empty, mul_one, sub_self]
        exact Ideal.zero_mem _
      · rw [coeff_C] at he
        split_ifs at he with h
        · rw [← h]
          exact map_zero _
        · exact absurd rfl he
    · rintro p i ⟨S, ε, m, hε, hp, hdeg⟩
      have hdeg' : ∀ e, coeff e (p * X i) ≠ 0 → e.degree = m + 1 := by
        intro e he
        rw [coeff_mul_X'] at he
        split_ifs at he with hi
        · have h1 := hdeg _ he
          have h2 : e = (e - Finsupp.single i 1) + Finsupp.single i 1 := by
            refine (tsub_add_cancel_of_le ?_).symm
            rw [Finsupp.single_le_iff]
            exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
          rw [h2, map_add, h1, Finsupp.degree_single]
        · exact absurd rfl he
      by_cases hc : Γ.circleOf i ∈ S
      · -- the square of the closing variable kills the product
        refine ⟨S, 0, m + 1, Or.inl rfl, ?_, hdeg'⟩
        rw [map_zero, zero_mul, sub_zero]
        have h1 : Γ.closingMonomial S * X (Γ.closingMark (Γ.circleOf i))
            ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) := by
          rw [closingMonomial, ← Finset.mul_prod_erase S _ hc, mul_right_comm, ← pow_two]
          exact Ideal.mul_mem_right _ _ (Γ.X_closingMark_sq_mem _)
        rcases Γ.X_sub_or_add_mem i with h | h
        · have e : p * X i = (p - C ε * Γ.closingMonomial S) * X i
              + C ε * Γ.closingMonomial S * (X i - X (Γ.closingMark (Γ.circleOf i)))
              + C ε * (Γ.closingMonomial S * X (Γ.closingMark (Γ.circleOf i))) := by ring
          rw [e]
          exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
            (Ideal.mul_mem_left _ _ h)) (Ideal.mul_mem_left _ _ h1)
        · have e : p * X i = (p - C ε * Γ.closingMonomial S) * X i
              + C ε * Γ.closingMonomial S * (X i + X (Γ.closingMark (Γ.circleOf i)))
              - C ε * (Γ.closingMonomial S * X (Γ.closingMark (Γ.circleOf i))) := by ring
          rw [e]
          exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
            (Ideal.mul_mem_left _ _ h)) (Ideal.mul_mem_left _ _ h1)
      · have hins : Γ.closingMonomial (insert (Γ.circleOf i) S)
            = X (Γ.closingMark (Γ.circleOf i)) * Γ.closingMonomial S := by
          rw [closingMonomial, Finset.prod_insert hc]
          rfl
        rcases Γ.X_sub_or_add_mem i with h | h
        · refine ⟨insert (Γ.circleOf i) S, ε, m + 1, ?_, ?_, hdeg'⟩
          · rcases hε with h0 | h0
            · exact Or.inl h0
            · exact Or.inr (by rw [Finset.card_insert_of_notMem hc, h0])
          · have e : p * X i - C ε * Γ.closingMonomial (insert (Γ.circleOf i) S)
                = (p - C ε * Γ.closingMonomial S) * X i
                  + C ε * Γ.closingMonomial S * (X i - X (Γ.closingMark (Γ.circleOf i))) := by
              rw [hins]
              ring
            rw [e]
            exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ h)
        · refine ⟨insert (Γ.circleOf i) S, -ε, m + 1, ?_, ?_, hdeg'⟩
          · rcases hε with h0 | h0
            · exact Or.inl (by rw [h0, neg_zero])
            · exact Or.inr (by rw [Finset.card_insert_of_notMem hc, h0])
          · have e : p * X i - C (-ε) * Γ.closingMonomial (insert (Γ.circleOf i) S)
                = (p - C ε * Γ.closingMonomial S) * X i
                  + C ε * Γ.closingMonomial S * (X i + X (Γ.closingMark (Γ.circleOf i))) := by
              rw [hins, map_neg]
              ring
            rw [e]
            exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ h)
  obtain ⟨S, ε, m, hε, hmem, hdeg⟩ := key d a
  by_cases ha : a = 0
  · refine ⟨∅, 0, Or.inl rfl, ?_⟩
    rw [ha, map_zero, map_zero, zero_mul, sub_zero]
    exact Ideal.zero_mem _
  · have hm : d.degree = m := hdeg d (by rw [coeff_monomial, if_pos rfl]; exact ha)
    exact ⟨S, ε, hm ▸ hε, hmem⟩

/-- Modulo the ideal of the chosen elements, a polynomial that is homogeneous of degree `w` is a
rational combination of the products of the variables at the closing marks of sets of `w / 2`
circles. -/
theorem mk_mem_span_of_hasDegree {p : MvPolynomial M ℚ} {w : ℤ} (hp : HasDegree p w) :
    Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen)) p ∈
      Submodule.span ℚ ((fun S => Ideal.Quotient.mk
          (Ideal.ofList (Γ.closingPairs.map Kos.chosen)) (Γ.closingMonomial S)) ''
        {S : Finset (Quot Γ.Joined) | 2 * (S.card : ℤ) = w}) := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  obtain ⟨S, ε, hε, hmem⟩ := Γ.exists_monomial_sub_mem v (coeff v p)
  have e : Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen))
      (monomial v (coeff v p))
      = ε • Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen))
        (Γ.closingMonomial S) := by
    rw [Ideal.Quotient.eq.2 hmem, ← smul_eq_C_mul]
    rfl
  rw [e]
  rcases hε with h0 | h0
  · rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, ?_, rfl⟩)
    have h1 := (hasDegree_iff p w).1 hp v (mem_support_iff.1 hv)
    show 2 * (S.card : ℤ) = w
    rw [h0]
    exact h1

/-- The products of the variables at the closing marks of the sets of circles span the quotient
of the polynomial ring by the ideal of the chosen elements. -/
theorem top_le_span_range_closingMonomial :
    ⊤ ≤ Submodule.span ℚ (Set.range fun S : Finset (Quot Γ.Joined) =>
      Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen)) (Γ.closingMonomial S)) := by
  rintro x -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun v _ => ?_
  obtain ⟨S, ε, -, hmem⟩ := Γ.exists_monomial_sub_mem v (coeff v p)
  have e : Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen))
      (monomial v (coeff v p))
      = ε • Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen))
        (Γ.closingMonomial S) := by
    rw [Ideal.Quotient.eq.2 hmem, ← smul_eq_C_mul]
    rfl
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)

/-- For `n = 2` the products of the variables at the closing marks of the sets of circles form
a basis of the quotient of the polynomial ring by the ideal of the chosen elements. -/
theorem exists_basis_closingMonomial [Fintype (Quot Γ.Joined)] :
    ∃ b : Module.Basis (Finset (Quot Γ.Joined)) ℚ
        (MvPolynomial M ℚ ⧸ Ideal.ofList (Γ.closingPairs.map Kos.chosen)),
      ∀ S, b S = Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen))
        (Γ.closingMonomial S) := by
  have hfin := Γ.finite_quotient_closingPairs
  have hcard : Fintype.card (Finset (Quot Γ.Joined))
      = Module.finrank ℚ (MvPolynomial M ℚ ⧸ Ideal.ofList (Γ.closingPairs.map Kos.chosen)) := by
    rw [Fintype.card_finset, Γ.finrank_quotient_closingPairs, Nat.card_eq_fintype_card]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ Γ.top_le_span_range_closingMonomial hcard,
    fun S => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) S⟩

end ClosedGraph

section indicator

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The subsets of a type with `k` elements, numbered by `σ`, correspond to the functions from
`Fin k` to `Fin 2`: a subset to its indicator function. -/
def finsetEquivIndicator (σ : α ≃ Fin k) : Finset α ≃ (Fin k → Fin 2) where
  toFun S i := if σ.symm i ∈ S then 1 else 0
  invFun f := Finset.univ.filter fun c => f (σ c) = 1
  left_inv S := by
    ext c
    simp
  right_inv f := by
    funext i
    by_cases h : f i = 1
    · simp [h]
    · have h0 : f i = 0 := by
        rcases Fin.exists_fin_two.1 ⟨f i, rfl⟩ with h' | h'
        · exact h'
        · exact absurd h' h
      simp [h0]

/-- The values of the indicator function of a subset add up to the number of its elements. -/
theorem sum_finsetEquivIndicator (σ : α ≃ Fin k) (S : Finset α) :
    ∑ i, ((finsetEquivIndicator σ S i : ℕ) : ℤ) = S.card := by
  have h1 : ∀ i : Fin k, ((finsetEquivIndicator σ S i : ℕ) : ℤ)
      = if σ.symm i ∈ S then 1 else 0 := by
    intro i
    show (((if σ.symm i ∈ S then (1 : Fin 2) else 0 : Fin 2) : ℕ) : ℤ) = _
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_boole, Nat.cast_inj]
  refine Finset.card_bij (fun i _ => σ.symm i) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i _ j _ h => σ.symm.injective h) fun c hc => ⟨σ c, ?_, σ.symm_apply_apply c⟩
  rw [Finset.mem_filter, σ.symm_apply_apply]
  exact ⟨Finset.mem_univ _, hc⟩

end indicator

namespace ClosedGraph

variable {M : Type} (Γ : ClosedGraph M)

/-- The product of the variables at the closing marks of a set of `m` circles is homogeneous of
degree `2 m`. -/
theorem hasDegree_closingMonomial (S : Finset (Quot Γ.Joined)) :
    HasDegree (Γ.closingMonomial S) (2 * (S.card : ℤ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [closingMonomial, Finset.prod_empty, Finset.card_empty]
    exact HasDegree.one.congr (by simp)
  | insert c S hc ih =>
    rw [closingMonomial, Finset.prod_insert hc, Finset.card_insert_of_notMem hc]
    exact ((HasDegree.X _).mul ih).congr (by push_cast; ring)

/-- For `n = 2` the cohomology of the factorization of a closed graph without unmarked loops, in
the parity of the number of wide edges plus the number `k` of circles left when the wide edges
are deleted, is isomorphic to the `k`-th tensor power of `ℚ[X]/(X²)` as a graded vector space:
there is an isomorphism that carries the cohomology of degree `j` onto the part of degree `j` of
the tensor power. -/
theorem exists_directSum_cohomology_linearEquiv_mem_iff (hl : Γ.loops = 0) :
    ∃ e : (⨁ j : ℤ, (Γ.factorization 2).cohomology
          ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) j) ≃ₗ[ℚ]
        ⨂[ℚ]^(Γ.numCirclesDeletingWideEdges) (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)),
      ∀ (j : ℤ) (t : ⨂[ℚ]^(Γ.numCirclesDeletingWideEdges)
          (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))),
        t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2 Γ.numCirclesDeletingWideEdges j ↔
          ∃ x : (Γ.factorization 2).cohomology
              ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) j,
            e (DirectSum.of (fun j => (Γ.factorization 2).cohomology
              ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) j) j x) = t := by
  classical
  obtain ⟨g, hg, hpar, hdeg⟩ := Γ.exists_isCyclicCohomology hl
  have hk : Γ.numCirclesDeletingWideEdges = Nat.card (Quot Γ.Joined) := by
    unfold numCirclesDeletingWideEdges
    rw [hl, add_zero]
  rw [hk, ← hpar]
  have hT : ∀ t ∈ {x | x ∈ Γ.closingPairs.map Kos.chosen}, ∃ k, HasDegree t k := fun t ht => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact exists_hasDegree_chosen_of_mem_koszulPairs 2 _ _ _ _ _ hp
  obtain ⟨Ψ, hΨ⟩ := hg.exists_directSum_linearEquiv (f := Empty.elim)
    (hf := Function.injective_of_subsingleton _) hT rfl
  have := Γ.finite
  have : Finite (Quot Γ.Joined) := Quot.finite _
  let := Fintype.ofFinite (Quot Γ.Joined)
  obtain ⟨μ, hμ⟩ := Γ.exists_basis_closingMonomial
  obtain ⟨b, hb⟩ := exists_basis_tensorPower_cohomologyRing 2 (Nat.card (Quot Γ.Joined))
  let φ : Finset (Quot Γ.Joined) ≃ (Fin (Nat.card (Quot Γ.Joined)) → Fin 2) :=
    finsetEquivIndicator (Finite.equivFin (Quot Γ.Joined))
  have hdeg' : ((tensorList 2 (Γ.pieces 2)).ofEq
      ((Γ.sum_pieces 2).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)).deg g
      = -(Nat.card (Quot Γ.Joined) : ℤ) := hdeg
  -- the image of the product over a set of circles
  have hμb : ∀ S : Finset (Quot Γ.Joined),
      μ.equiv b φ (Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen))
        (Γ.closingMonomial S))
      = PiTensorProduct.tprod ℚ fun i => CohomologyRing.X 2 ^ ((φ S i : Fin 2) : ℕ) := by
    intro S
    rw [← hμ S, Module.Basis.equiv_apply, hb]
  have hsum : ∀ S : Finset (Quot Γ.Joined),
      ∑ i, (2 * (((φ S i : Fin 2) : ℕ) : ℤ) + 1 - (2 : ℕ))
        = 2 * (S.card : ℤ) - Nat.card (Quot Γ.Joined) := by
    intro S
    have h2 : ∑ i : Fin (Nat.card (Quot Γ.Joined)), (((φ S i : Fin 2) : ℕ) : ℤ) = S.card :=
      sum_finsetEquivIndicator (Finite.equivFin (Quot Γ.Joined)) S
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨Ψ.trans (μ.equiv b φ), fun j t => ⟨fun ht => ?_, ?_⟩⟩
  · -- every element of degree `j` of the tensor power is the image of a class of degree `j`
    have hle : CohomologyRing.tensorPowerHomogeneousSubmodule 2 (Nat.card (Quot Γ.Joined)) j
        ≤ (LinearMap.range (DirectSum.lof ℚ ℤ (fun j => (Γ.factorization 2).cohomology
            ((tensorList 2 (Γ.pieces 2)).parity g) j) j)).map
          (Ψ.trans (μ.equiv b φ)).toLinearMap := by
      rw [CohomologyRing.tensorPowerHomogeneousSubmodule_eq_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      by_cases h2 : ∀ i, a i < 2
      · let S : Finset (Quot Γ.Joined) := φ.symm fun i => ⟨a i, h2 i⟩
        have hS : ∀ i, ((φ S i : Fin 2) : ℕ) = a i := fun i => by
          rw [φ.apply_symm_apply]
        have hcard : 2 * (S.card : ℤ) = j - ((tensorList 2 (Γ.pieces 2)).ofEq
            ((Γ.sum_pieces 2).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)).deg g := by
          have h3 := hsum S
          rw [Finset.sum_congr rfl fun i _ => by rw [hS i], ha] at h3
          rw [hdeg']
          omega
        obtain ⟨x, hx⟩ := hg.exists_cyclicCoefficient_eq (f := Empty.elim)
          (hf := Function.injective_of_subsingleton _) hT rfl j
          ((Γ.hasDegree_closingMonomial S).congr hcard)
        refine ⟨_, ⟨x, rfl⟩, ?_⟩
        show μ.equiv b φ (Ψ (DirectSum.lof ℚ ℤ _ j x)) = _
        rw [hΨ j x, hx, hμb S]
        exact congrArg _ (funext fun i => by rw [hS i])
      · obtain ⟨i, hi⟩ := not_forall.1 h2
        have h0 : CohomologyRing.X 2 ^ a i = 0 :=
          CohomologyRing.X_pow_eq_zero_of_le (not_lt.1 hi)
        rw [(PiTensorProduct.tprod ℚ).map_coord_zero i h0]
        exact Submodule.zero_mem _
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hle ht
    exact ⟨x, hx⟩
  · -- a class of degree `j` goes to an element of degree `j`
    rintro ⟨x, rfl⟩
    obtain ⟨p, hp, hc⟩ := hg.exists_hasDegree_cyclicCoefficient (f := Empty.elim)
      (hf := Function.injective_of_subsingleton _) j x
    have hx : Ψ (DirectSum.lof ℚ ℤ _ j x)
        = Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen)) p := (hΨ j x).trans hc
    have hle : Submodule.span ℚ ((fun S => Ideal.Quotient.mk
          (Ideal.ofList (Γ.closingPairs.map Kos.chosen)) (Γ.closingMonomial S)) ''
        {S : Finset (Quot Γ.Joined) | 2 * (S.card : ℤ)
          = j - ((tensorList 2 (Γ.pieces 2)).ofEq
            ((Γ.sum_pieces 2).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)).deg g})
        ≤ (CohomologyRing.tensorPowerHomogeneousSubmodule 2 (Nat.card (Quot Γ.Joined)) j).comap
          (μ.equiv b φ).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      show μ.equiv b φ (Ideal.Quotient.mk (Ideal.ofList (Γ.closingPairs.map Kos.chosen))
        (Γ.closingMonomial S))
          ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2 (Nat.card (Quot Γ.Joined)) j
      rw [hμb S, CohomologyRing.tensorPowerHomogeneousSubmodule_eq_span]
      refine Submodule.subset_span ⟨fun i => ((φ S i : Fin 2) : ℕ), ?_, rfl⟩
      have hS' : 2 * (S.card : ℤ) = j - ((tensorList 2 (Γ.pieces 2)).ofEq
          ((Γ.sum_pieces 2).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)).deg g := hS
      rw [hsum S, hS', hdeg']
      ring
    exact hle (hx ▸ Γ.mk_mem_span_of_hasDegree hp)

/-- For `n = 2` the cohomology `H(Γ)` of a closed graph without unmarked loops whose parity
`p(Γ)` is the parity of the number of wide edges plus the number `k` of circles left when the
wide edges are deleted is isomorphic to the `k`-th tensor power of `ℚ[X]/(X²)` as a graded vector
space: there is an isomorphism that carries `Hʲ(Γ)` onto the part of degree `j` of the tensor
power. -/
theorem exists_cohomology_linearEquiv_mem_iff (hl : Γ.loops = 0)
    (hp : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) = (Γ.parity : ZMod 2)) :
    ∃ e : (⨁ j : ℤ, Γ.cohomology 2 j) ≃ₗ[ℚ]
        ⨂[ℚ]^(Γ.numCirclesDeletingWideEdges) (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)),
      ∀ (j : ℤ) (t : ⨂[ℚ]^(Γ.numCirclesDeletingWideEdges)
          (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))),
        t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2 Γ.numCirclesDeletingWideEdges j ↔
          ∃ x : Γ.cohomology 2 j, e (DirectSum.of (fun j => Γ.cohomology 2 j) j x) = t := by
  have h := Γ.exists_directSum_cohomology_linearEquiv_mem_iff hl
  rw [hp] at h
  exact h

end ClosedGraph

end KhovanovRozansky

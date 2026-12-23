import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightValue
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Canon.Lemmas.Homfly.SymmetricColoured.UnknotQDeformed
import Canon.Lemmas.Links2.SymmetricHomfly.MinimalRecurrence

/-!
# The minimal recurrences of knots

The invariants of a knot are its reduced invariants times those of the unknot, and both have a
recursion.

The proofs write the recurrences of the HOMFLY-PT invariants of the unknot, the trefoil and the
figure-eight knot coloured by the symmetric powers with coefficients in `x = q ^ (2 n)`. With
`M ^ 2` for `x` they are the minimal ones.

## Main results

* `Published2.SymmetricHomfly.exists_isRecursion_mul`: products with sequences that have a recursion
  of order one.
* `Published2.SymmetricHomfly.isMinimalRecurrence_unknotPoly`,
  `Published2.SymmetricHomfly.isMinimalRecurrence_trefoilPoly`,
  `Published2.SymmetricHomfly.isMinimalRecurrence_figureEightPoly`.
-/

open Polynomial QHolonomic
open scoped LaurentPolynomial

-- the iterated Laurent and polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

namespace Published2.SymmetricHomfly

open Homfly Homfly.SymColour

/-- The product of a sequence that has a recursion with a sequence that has a recursion of order one
has a recursion too. -/
theorem exists_isRecursion_mul {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {f u : ℕ → K}
    {α : K[X][X]} (hα : α ≠ 0) (h : IsRecursion q f α) {r s : K[X]} (hs : s ≠ 0)
    (hu : ∀ n, s.eval (q ^ n) * u (n + 1) = r.eval (q ^ n) * u n) :
    ∃ β, β ≠ 0 ∧ IsRecursion q (fun n => f n * u n) β := by
  let R (p : K[X]) (j : ℕ) : K[X] := p.comp (C (q ^ j) * X)
  have hR (p : K[X]) (j n : ℕ) : (R p j).eval (q ^ n) = p.eval (q ^ (n + j)) := by
    simp [R, pow_add, mul_comm]
  let c (i : ℕ) : K[X] :=
    α.coeff i * ((∏ j ∈ Finset.range i, R s j) * ∏ j ∈ Finset.Ico i α.natDegree, R r j)
  have key (n i : ℕ) : (∏ j ∈ Finset.range i, s.eval (q ^ (n + j))) * u (n + i) =
      (∏ j ∈ Finset.range i, r.eval (q ^ (n + j))) * u n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc, ← add_assoc, hu]
      linear_combination r.eval (q ^ (n + i)) * ih
  have hβ (i : ℕ) : (∑ i ∈ Finset.range (α.natDegree + 1), monomial i (c i)).coeff i =
      if i < α.natDegree + 1 then c i else 0 := by
    simp [finsetSum_coeff, coeff_monomial]
  refine ⟨∑ i ∈ Finset.range (α.natDegree + 1), monomial i (c i), fun h0 => ?_,
    isRecursion_iff.2 fun n => ?_⟩
  · have h1 := congrArg (coeff · α.natDegree) h0
    simp only [hβ, coeff_zero, Nat.lt_succ_self, if_true, c, Finset.Ico_self, Finset.prod_empty,
      mul_one] at h1
    refine mul_ne_zero (leadingCoeff_ne_zero.2 hα) (Finset.prod_ne_zero_iff.2 fun j _ h2 => ?_) h1
    rcases comp_eq_zero_iff.1 h2 with h2 | ⟨-, h2⟩
    · exact hs h2
    · simpa [hq, -map_pow] using congrArg (coeff · 1) h2
  · have h2 := isRecursion_iff.1 h n
    rw [opValue, sum_over_range _ (by simp)] at h2
    rw [opValue, sum_def, Finset.sum_subset (s₂ := Finset.range (α.natDegree + 1))
      (fun i hi => by
        by_contra h3
        exact mem_support_iff.1 hi ((hβ i).trans (if_neg (Finset.mem_range.not.1 h3))))
      fun i _ hi => by rw [notMem_support_iff.1 hi, eval_zero, zero_smul],
      ← mul_zero ((∏ j ∈ Finset.range α.natDegree, r.eval (q ^ (n + j))) * u n), ← h2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hβ, if_pos (Finset.mem_range.1 hi),
      ← Finset.prod_range_mul_prod_Ico _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    simp only [c, eval_mul, eval_prod, hR, smul_eq_mul]
    linear_combination (α.coeff i).eval (q ^ n) * f (n + i) *
      (∏ j ∈ Finset.Ico i α.natDegree, r.eval (q ^ (n + j))) * key n i

/-- The recurrence of the figure-eight knot as a polynomial in `L`, `M`, `x`, `q`. -/
noncomputable def figureEightPoly : MvPolynomial (Fin 4) ℤ :=
  ∑ i ∈ Finset.range 4,
    figureEightCoeff (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 1 ^ 2) i *
      MvPolynomial.X 0 ^ i

/-- Its operator. -/
theorem recurrenceOperator_figureEightPoly {R : Type*} [CommRing R] (a q : R) :
    recurrenceOperator a q figureEightPoly =
      (figureEightOp a q).map (expand R 2 : R[X] →+* R[X]) := by
  rw [recurrenceOperator, ← MvPolynomial.coe_eval₂Hom, figureEightPoly, figureEightOp, map_sum,
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_figureEightCoeff, Polynomial.map_mul, map_C, map_figureEightCoeff,
    map_figureEightCoeff]
  simp

theorem isMinimalRecurrence_figureEightPoly :
    IsMinimalRecurrence (figureEightSeq AQField.a AQField.q) figureEightPoly := by
  have h0 : atZero figureEightPoly =
        C (MvPolynomial.X 0) * X - C (MvPolynomial.X 1) * X ^ 2 := by
    simp only [figureEightPoly, figureEightCoeff, Finset.sum_range_succ, atZero]
    simp
    ring
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  set φ := LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 11)) isUnit_two_zmod.unit
  have hev : figureEightCubic.map (eval₂RingHom φ (2 ^ 2)) =
      C 3 + C 3 * X + C 10 * X ^ 2 + C 1 * X ^ 3 := by
    obtain ⟨h0, h1, h2, h3⟩ := cubic_mod_eleven_coeff
    rw [show (2 : ZMod 11) ^ 2 = 4 by norm_num, figureEightCubic, map_eval₂_figureEightCubicAt,
      LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec, h0, h1, h2, h3]
  refine isMinimalRecurrence_of_isPrimitive
    (by simpa [figureEightSeq_ne_zero] using Set.infinite_univ) isPrimitive_figureEightOperator
    (recurrenceOperator_figureEightPoly _ _) isRecursion_figureEightSeq (g := figureEightCubic)
    (k := (C (LaurentPolynomial.T 1) ^ 2 * X ^ 2 - 1) ^ 2) ?_ isPrimitive_figureEightCubic ?_ ?_
    φ 2 ?_ ?_ (i := 1) (j := 2) ?_ ?_
  · intro h
    have := congrArg (fun p : ℤ[T;T⁻¹][X] => p.coeff 0) h
    simp [sq] at this
  · rw [natDegree_figureEightCubic, natDegree_figureEightOperator]
  · exact map_one_figureEightOperator
  · rw [hev, natDegree_figureEightCubic]
    compute_degree!
  · rw [hev]
    exact irreducible_cubic_mod_eleven
  · rw [h0]
    simp
  · rw [h0]
    simp

/-- The recurrence of the trefoil as a polynomial in `L`, `M`, `x`, `q`. -/
noncomputable def trefoilPoly : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 2 * trefoilC₀ (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 1 ^ 2) +
    trefoilC₁ (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 1 ^ 2) * MvPolynomial.X 0 +
    MvPolynomial.X 2 * trefoilC₂ (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 1 ^ 2) *
      MvPolynomial.X 0 ^ 2

/-- Its operator. -/
theorem recurrenceOperator_trefoilPoly {R : Type*} [CommRing R] (a q : R) :
    recurrenceOperator a q trefoilPoly = (trefoilOp a q).map (expand R 2 : R[X] →+* R[X]) := by
  rw [recurrenceOperator, ← MvPolynomial.coe_eval₂Hom, trefoilPoly, trefoilOp]
  simp [trefoilC₀, trefoilC₁, trefoilC₂]

/-- The quadratic factor of the recurrence of the trefoil at `q = 1`. -/
noncomputable def trefoilQuadratic : ℤ[T;T⁻¹][X][X] :=
  let a : ℤ[T;T⁻¹][X] := C (LaurentPolynomial.T 1)
  C (a * (a ^ 2 * X - 1)) +
    C (a ^ 4 * X ^ 4 - a ^ 4 * X ^ 3 + 2 * a ^ 4 * X ^ 2 - 2 * a ^ 2 * X ^ 2 - a ^ 2 * X + 1) * X -
      C (a ^ 5 * X ^ 3 * (X - 1)) * X ^ 2

/-- The recurrence of the trefoil at `q = 1`. -/
theorem trefoilA_eq :
    trefoilA = C (C (LaurentPolynomial.T 1) ^ 2 * X ^ 2 - 1) * trefoilQuadratic := by
  simp only [trefoilA, trefoilOp, trefoilC₀, trefoilC₁, trefoilC₂, trefoilQuadratic, map_mul,
    map_add, map_sub, map_pow, map_neg, map_one, map_ofNat]
  ring

/-- The order of the quadratic factor, and some of its coefficients. -/
theorem trefoilQuadratic_coeff :
    trefoilQuadratic.natDegree = 2 ∧
      trefoilQuadratic.coeff 0 =
        C (LaurentPolynomial.T 1) * (C (LaurentPolynomial.T 1) ^ 2 * X - 1) ∧
      trefoilQuadratic.coeff 2 = -(C (LaurentPolynomial.T 1) ^ 5 * X ^ 3 * (X - 1)) := by
  have h2 : trefoilQuadratic.coeff 2 = -(C (LaurentPolynomial.T 1) ^ 5 * X ^ 3 * (X - 1)) := by
    simp [trefoilQuadratic, -map_mul, -map_add, -map_sub]
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_, ?_, h2⟩
  · rw [trefoilQuadratic]
    compute_degree
  · rw [h2]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2
      (LaurentPolynomial.isUnit_T 1).ne_zero)) (pow_ne_zero _ X_ne_zero)) (X_sub_C_ne_zero 1))
  · simp [trefoilQuadratic, coeff_X, coeff_C, -map_mul, -map_add, -map_sub]

/-- The quadratic factor is primitive. -/
theorem isPrimitive_trefoilQuadratic : trefoilQuadratic.IsPrimitive := by
  intro r hr
  set a : ℤ[T;T⁻¹] := LaurentPolynomial.T 1 with ha
  have ha' : IsUnit a := LaurentPolynomial.isUnit_T 1
  obtain ⟨-, e0, e2⟩ := trefoilQuadratic_coeff
  have h0 := (C_dvd_iff_dvd_coeff _ _).1 hr 0
  have h2 := (C_dvd_iff_dvd_coeff _ _).1 hr 2
  rw [e0, ← ha] at h0
  rw [e2, ← ha] at h2
  have hlead : IsUnit (C a * (C a ^ 2 * X - 1)).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, show C a ^ 2 * X - 1 = C (a ^ 2) * X + C (-1) by
      simp; ring, leadingCoeff_linear (ha'.pow 2).ne_zero]
    exact ha'.mul (ha'.pow 2)
  obtain ⟨s, hs⟩ := h0
  have hr' : IsUnit r.leadingCoeff := by
    rw [hs, leadingCoeff_mul] at hlead
    exact isUnit_of_mul_isUnit_left hlead
  -- the specialisation at `a = 2`
  let φ : ℤ[T;T⁻¹] →+* ℚ :=
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)
  have hφ : φ a = 2 := by simp [φ, ha]
  have d0 : r.map φ ∣ 2 * (4 * (X : ℚ[X]) - 1) := by
    refine (Polynomial.map_dvd φ ⟨s, hs⟩).trans (dvd_of_eq ?_)
    simp [hφ, map_ofNat]
    norm_num
  have d2 : r.map φ ∣ -32 * (X : ℚ[X]) ^ 3 * (X - 1) := by
    refine (Polynomial.map_dvd φ h2).trans (dvd_of_eq ?_)
    simp [hφ, map_ofNat]
    norm_num
  have hu : IsUnit (r.map φ) := by
    refine isUnit_of_dvd_unit ((dvd_add (d0.mul_left (64 * X ^ 3 - 48 * X ^ 2 - 12 * X - 3))
      (d2.mul_left 16)).trans (dvd_of_eq (b := C (6 : ℚ)) ?_))
      (isUnit_C.2 (isUnit_iff_ne_zero.2 (by norm_num)))
    rw [map_ofNat]
    ring
  have hdeg : r.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero φ (hr'.map φ).ne_zero]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg]
  refine isUnit_C.2 ?_
  rwa [leadingCoeff, hdeg] at hr'

/-- The quadratic factor at `(a, x) = (3, 3)` modulo `11` has no roots. -/
theorem quadratic_mod_eleven_ne_zero (y : ZMod 11) : 1 + 1 * y + 1 * y ^ 2 ≠ 0 := by
  revert y
  decide

/-- The number `3` is a unit modulo `11`. -/
theorem isUnit_three_zmod : IsUnit (3 : ZMod 11) := by
  decide

/-- The coefficients of the quadratic factor at `(a, x) = (3, 5 ^ 2)` modulo `11`. -/
theorem quadratic_mod_eleven_coeff : (3 * (3 ^ 2 * 5 ^ 2 - 1) : ZMod 11) = 1 ∧
    (3 ^ 4 * (5 ^ 2) ^ 4 - 3 ^ 4 * (5 ^ 2) ^ 3 + 2 * 3 ^ 4 * (5 ^ 2) ^ 2 -
      2 * 3 ^ 2 * (5 ^ 2) ^ 2 - 3 ^ 2 * 5 ^ 2 + 1 : ZMod 11) = 1 ∧
    (3 ^ 5 * (5 ^ 2) ^ 3 * (5 ^ 2 - 1) : ZMod 11) = -1 := by
  decide

theorem isMinimalRecurrence_trefoilPoly :
    IsMinimalRecurrence (trefoilSeq AQField.a AQField.q) trefoilPoly := by
  have h0 : atZero trefoilPoly =
        C (MvPolynomial.X 0) - C (MvPolynomial.X 1) * X := by
    simp only [trefoilPoly, trefoilC₀, trefoilC₁, trefoilC₂, atZero]
    simp
    ring
  have hf : {n | trefoilSeq AQField.a AQField.q n ≠ 0}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    rcases trefoilSeq_ne_zero_or (two_ne_zero (α := AQField)) independent_AQField (n + 1)
      with h | h
    exacts [⟨_, h, by omega⟩, ⟨_, h, by omega⟩]
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  set φ := LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 11)) isUnit_three_zmod.unit with hφ
  have hφ' : φ (LaurentPolynomial.T 1) = 3 := by simp [hφ]
  have hev : trefoilQuadratic.map (eval₂RingHom φ (5 ^ 2)) = C 1 + C 1 * X + C 1 * X ^ 2 := by
    obtain ⟨e0, e1, e2⟩ := quadratic_mod_eleven_coeff
    rw [trefoilQuadratic, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, map_C, map_C, map_C, map_X, Polynomial.map_pow, map_X]
    simp only [map_sub (eval₂RingHom φ (5 ^ 2)), map_add (eval₂RingHom φ (5 ^ 2)),
      map_mul (eval₂RingHom φ (5 ^ 2)), map_pow (eval₂RingHom φ (5 ^ 2)), map_one, map_ofNat,
      coe_eval₂RingHom, eval₂_C, eval₂_X, hφ', e0, e1, e2]
    rw [map_neg, neg_mul, sub_neg_eq_add, map_one]
  have hd : (C 1 + C 1 * X + C 1 * X ^ 2 : (ZMod 11)[X]).natDegree = 2 := by
    compute_degree!
  have hk : (C (LaurentPolynomial.T 1) ^ 2 * X ^ 2 - 1 : ℤ[T;T⁻¹][X]) ≠ 0 := fun h => by
    have := congrArg (fun p : ℤ[T;T⁻¹][X] => p.coeff 0) h
    simp [sq] at this
  refine isMinimalRecurrence_of_isPrimitive hf isPrimitive_trefoilOperator
    (recurrenceOperator_trefoilPoly _ _) isRecursion_trefoilSeq hk isPrimitive_trefoilQuadratic
    ?_ ?_ φ 5 ?_ ?_ (i := 0) (j := 1) ?_ ?_
  · rw [trefoilQuadratic_coeff.1]
    refine le_antisymm (le_trans ?_ (natDegree_map_le
      (f := mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1))))
      natDegree_trefoilOperator_le
    rw [map_one_trefoilOperator, trefoilA_eq, natDegree_C_mul hk, trefoilQuadratic_coeff.1]
  · rw [← trefoilA_eq]
    exact map_one_trefoilOperator
  · rw [hev, hd, trefoilQuadratic_coeff.1]
  · rw [hev, irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro y hy
    have h := (mem_roots'.1 hy).2
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
    exact quadratic_mod_eleven_ne_zero y h
  · rw [h0]
    simp
  · rw [h0]
    simp

/-- The recurrence of the unknot as a polynomial in `L`, `M`, `x`, `q`. -/
noncomputable def unknotPoly : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 2 * (1 - MvPolynomial.X 3 ^ 2 * MvPolynomial.X 1 ^ 2) * MvPolynomial.X 0 -
    MvPolynomial.X 3 * (1 - MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1 ^ 2)

/-- The recurrence of the unknot is minimal. -/
theorem isMinimalRecurrence_unknotPoly : IsMinimalRecurrence symmetricUnknotValue unknotPoly := by
  have h0 : atZero unknotPoly = C (MvPolynomial.X 0) * X - C (MvPolynomial.X 1) := by
    simp [atZero, unknotPoly]
  have hP : MvPolynomial.finSuccEquiv ℤ 3 unknotPoly =
      C (-MvPolynomial.X 2 * (1 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2)) +
        C (MvPolynomial.X 1 * (1 - MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2)) * X := by
    simp only [unknotPoly, map_sub, map_mul, map_one, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      finSuccEquiv_X_one, finSuccEquiv_X_two, finSuccEquiv_X_three, map_neg]
    ring
  refine isMinimalRecurrence_of_linear
    (by simpa [symmetricUnknotValue_ne_zero] using Set.infinite_univ) hP (fun n => ?_)
    fun r h1 h2 => isUnit_of_rename_dvd (P := unknotPoly) (i := 1) (j := 0) (by simp [h0])
      (by simp [h0]) ?_ (rename_dvd_iff.2 fun i => ?_)
  · have h2 := unknotValue_recurrence independent_AQField n
    have ha := AQField.a.ne_zero
    have hq := AQField.q.ne_zero
    rw [symmetricUnknotValue_eq, symmetricUnknotValue_eq]
    simp only [unknotLead, unknotConst, coeffHom, mul_comm 2 n, pow_mul] at h2 ⊢
    simp at h2 ⊢
    field_simp at h2 ⊢
    linear_combination -h2
  · obtain ⟨s, hs⟩ : r ∣ MvPolynomial.rename Fin.succ
        (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0) := by
      refine (dvd_add (h2.mul_left (MvPolynomial.X 1 ^ 2))
        (h1.mul_left (MvPolynomial.X 2 * MvPolynomial.X 1))).trans (dvd_of_eq ?_)
      simp
      ring
    have h6 : (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 :
        MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h => by
      have := congrArg (MvPolynomial.eval ![2, 1]) h
      norm_num at this
    rw [← map_ne_zero_iff _ (MvPolynomial.rename_injective _ (Fin.succ_injective _)), hs] at h6
    have h7 := congrArg (MvPolynomial.degreeOf 0) hs
    rw [← MvPolynomial.natDegree_finSuccEquiv, finSuccEquiv_rename_succ, natDegree_C,
      MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul h6) (right_ne_zero_of_mul h6)] at h7
    omega
  · rw [hP, coeff_add, coeff_C_mul, coeff_C, coeff_X]
    refine dvd_add ?_ (h2.mul_right _)
    split_ifs
    exacts [h1, dvd_zero r]

end Published2.SymmetricHomfly

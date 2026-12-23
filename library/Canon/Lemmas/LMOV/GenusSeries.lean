/-
The genus expansion of a function as a series: its coefficients are unique, and for finitely many
of them it is a finite sum.
-/
import Canon.LMOV.Basic
import Canon.Lemmas.LMOV.Assembly.LocalRing
import Mathlib.RingTheory.Filtration

/-!
# The genus expansion as a series

Liu and Peng write the expansion of the functions `P_B` as a sum over all genera, a series in
`z = q - q⁻¹` at `q = 1`.  In the local ring at `q = 1` the variable `z` is not a unit, and a
Laurent polynomial in `a` is a unit unless it is zero.  So the coefficients of the series are
unique, and by Krull's intersection theorem a series with finitely many nonzero coefficients is
the finite sum of its terms.

## Main results

* `LMOV.IsBPSNumbers.unique`: the BPS numbers of a function are unique;
* `LMOV.isBPSNumbers_iff_sum`: finitely many nonzero numbers are the BPS numbers of a function
  exactly when the function is the finite sum of the expansion.
-/

noncomputable section

namespace LMOV

open Assembly Homfly MvPolynomial

/-- The Laurent polynomial `∑_j c_j a^j`, with `a = t^(1/2)`. -/
def laurentInA (c : ℤ →₀ ℚ) : AQField :=
  c.sum fun j r => algebraMap ℚ AQField r * ((AQField.a ^ j : AQFieldˣ) : AQField)

/-- The Laurent polynomial as a sum over all exponents. -/
theorem finsum_eq_laurentInA (c : ℤ →₀ ℚ) :
    ∑ᶠ j : ℤ, algebraMap ℚ AQField (c j) * ((AQField.a ^ j : AQFieldˣ) : AQField) =
      laurentInA c := by
  rw [laurentInA, Finsupp.sum]
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact fun h => hj (by simp only [h, map_zero, zero_mul])

/-- A polynomial is divisible by `q - 1` exactly when it is zero at `q = 1`. -/
theorem rootPoly_one_dvd_iff {r : MvPolynomial (Fin 2) ℚ} :
    rootPoly 1 ∣ r ↔ aeval ![Polynomial.X, 1] r = (0 : Polynomial ℚ) := by
  have h1 : rootPoly 1 = X 1 - 1 := by simp [rootPoly, qPoly]
  rw [h1]
  constructor
  · rintro ⟨s, rfl⟩
    simp
  · intro h
    have key : ∀ s : MvPolynomial (Fin 2) ℚ,
        X 1 - 1 ∣ s - Polynomial.aeval (X 0) (aeval ![Polynomial.X, 1] s : Polynomial ℚ) := by
      intro s
      induction s using MvPolynomial.induction_on with
      | C c => simp [algebraMap_eq]
      | add s t hs ht =>
        rw [map_add, map_add, add_sub_add_comm]
        exact dvd_add hs ht
      | mul_X s i hs =>
        obtain ⟨t, ht⟩ := hs
        rw [sub_eq_iff_eq_add] at ht
        rw [map_mul, map_mul, aeval_X]
        fin_cases i
        · refine ⟨t * X 0, ?_⟩
          simp only [Fin.zero_eta, Matrix.cons_val_zero, Polynomial.aeval_X]
          linear_combination X 0 * ht
        · refine ⟨t * X 1 + Polynomial.aeval (X 0) (aeval ![Polynomial.X, 1] s : Polynomial ℚ), ?_⟩
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_one]
          linear_combination X 1 * ht
    simpa [h] using key r

/-- The expansion in terms of the local ring at `q = 1`. -/
theorem isBPSNumbers_iff_rootRing {P : AQField} {N : ℕ × ℤ → ℚ} {M : ℕ → ℤ →₀ ℚ}
    (hM : ∀ g j, N (g, j) = M g j) :
    IsBPSNumbers P N ↔ ∀ G : ℕ, ∃ x ∈ rootRing 1,
      P * genusVariable ^ 2 = ∑ g ∈ Finset.range G, laurentInA (M g) * genusVariable ^ (2 * g) +
        genusVariable ^ (2 * G) * x := by
  have hfin : ∀ g, {j | N (g, j) ≠ 0}.Finite := fun g =>
    (M g).support.finite_toSet.subset fun j hj => by
      rwa [Finset.mem_coe, Finsupp.mem_support_iff, ← hM]
  have h1 : (X 1 - 1 : MvPolynomial (Fin 2) ℚ) = rootPoly 1 := by simp [rootPoly, qPoly]
  simp only [IsBPSNumbers, hM, finsum_eq_laurentInA, h1]
  refine (and_iff_right (by simpa only [hM] using hfin)).trans (forall_congr' fun G => ⟨?_, ?_⟩)
  · rintro ⟨p, r, hr, h⟩
    refine ⟨_, (mem_rootRing_iff 1).2 ⟨p, r, hr, ?_⟩, h⟩
    refine div_mul_cancel₀ _ ((map_ne_zero_iff _ algebraMap_AQField_injective).2 fun h0 => hr ?_)
    rw [h0]
    exact dvd_zero _
  · rintro ⟨x, hx, h⟩
    obtain ⟨p, r, hr, hx⟩ := (mem_rootRing_iff 1).1 hx
    refine ⟨p, r, hr, ?_⟩
    rw [h, ← hx, mul_div_cancel_right₀]
    exact (map_ne_zero_iff _ algebraMap_AQField_injective).2 fun h0 => hr (h0 ▸ dvd_zero _)

/-- The variable `z` in the local ring at `q = 1`. -/
def genusRoot : rootRing 1 :=
  (rootQ 1 : rootRing 1) - ((rootQ 1)⁻¹ : (rootRing 1)ˣ)

/-- The element is the variable `z`. -/
theorem coe_genusRoot : (genusRoot : AQField) = genusVariable := by
  have h : (((rootQ 1)⁻¹ : (rootRing 1)ˣ) : AQField) = ((AQField.q⁻¹ : AQFieldˣ) : AQField) := by
    rw [← map_rootQ 1, ← map_inv]
    rfl
  rw [genusRoot, genusVariable, ← h]
  rfl

/-- The variable `z` as `q⁻¹ (q² - 1)`. -/
theorem genusRoot_eq : genusRoot = ((rootQ 1)⁻¹ : (rootRing 1)ˣ) *
    Polynomial.aeval (rootQ 1 : rootRing 1) (Polynomial.X ^ 2 - 1 : Polynomial ℚ) := by
  simp [genusRoot, mul_sub, sq]

/-- The variable `z` is zero at `q = 1`. -/
theorem not_isUnit_genusRoot : ¬IsUnit genusRoot := by
  rw [genusRoot_eq, Units.isUnit_units_mul,
    isUnit_aeval_rootQ_iff (N := 1) (ζ := 1) IsPrimitiveRoot.one]
  simp

/-- The variable `z` is not the constant zero. -/
theorem genusRoot_ne_zero : genusRoot ≠ 0 := by
  rw [genusRoot_eq, Ne, Units.mul_right_eq_zero, aeval_rootQ]
  intro h
  have h1 := algebraMap_AQField_injective ((congrArg Subtype.val h).trans (map_zero _).symm)
  have h2 := aeval_qPoly (Polynomial.X ^ 2 - 1)
  rw [h1, map_zero] at h2
  simpa using congrArg (Polynomial.coeff · 0) h2

/-- A Laurent polynomial in `a` belongs to the local ring at `q = 1`, where it is a unit unless
it is zero. -/
theorem exists_coe_eq_laurentInA (c : ℤ →₀ ℚ) :
    ∃ x : rootRing 1, (x : AQField) = laurentInA c ∧ (c ≠ 0 → IsUnit x) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j ∈ c.support, 0 ≤ j + J := by
    refine ⟨c.support.sup Int.natAbs, fun j h => ?_⟩
    have := Finset.le_sup (f := Int.natAbs) h
    omega
  set f : Polynomial ℚ := ∑ j ∈ c.support, Polynomial.monomial (j + J).toNat (c j) with hf
  have haf : (Polynomial.aeval (AQField.a : AQField) f) =
      ((AQField.a ^ J : AQFieldˣ) : AQField) * laurentInA c := by
    rw [hf, map_sum, laurentInA, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j h => ?_
    rw [Polynomial.aeval_monomial, ← Units.val_pow_eq_pow_val, mul_left_comm, ← Units.val_mul,
      ← zpow_natCast AQField.a J, ← zpow_add, ← zpow_natCast, Int.toNat_of_nonneg (hJ j h),
      add_comm]
  refine ⟨((rootA 1)⁻¹ ^ J : (rootRing 1)ˣ) * rootMap 1 (Polynomial.aeval (X 0) f), ?_, ?_⟩
  · have h1 : (((rootA 1)⁻¹ ^ J : (rootRing 1)ˣ) : AQField) =
        (((AQField.a ^ J)⁻¹ : AQFieldˣ) : AQField) := by
      rw [← map_rootA 1, ← map_pow, ← map_inv, inv_pow]
      rfl
    have h2 : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (Polynomial.aeval (X 0) f) =
        Polynomial.aeval (AQField.a : AQField) f :=
      (Polynomial.aeval_algebraMap_apply AQField (X 0 : MvPolynomial (Fin 2) ℚ) f).symm
    rw [Subalgebra.coe_mul, coe_rootMap, h1, h2, haf, Units.inv_mul_cancel_left]
  · intro hc
    rw [Units.isUnit_units_mul, isUnit_rootMap_iff, rootPoly_one_dvd_iff,
      ← Polynomial.aeval_algHom_apply, aeval_X]
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hc
    intro h0
    have h1 := congrArg (Polynomial.coeff · (j + J).toNat) h0
    simp only [Matrix.cons_val_zero, Polynomial.aeval_X_left_apply, Polynomial.coeff_zero] at h1
    rw [hf, Polynomial.finsetSum_coeff, Finset.sum_eq_single j] at h1
    · rw [Polynomial.coeff_monomial, if_pos rfl] at h1
      exact Finsupp.mem_support_iff.1 hj h1
    · intro i hi hij
      rw [Polynomial.coeff_monomial, if_neg]
      have := hJ i hi
      have := hJ j hj
      omega
    · exact fun h => absurd hj h

/-- The difference of two Laurent polynomials. -/
theorem laurentInA_sub (c d : ℤ →₀ ℚ) : laurentInA (c - d) = laurentInA c - laurentInA d :=
  Finsupp.sum_sub_index fun _ _ _ => by rw [map_sub, sub_mul]

/-- **The BPS numbers of a function are unique.** -/
theorem IsBPSNumbers.unique {P : AQField} {N N' : ℕ × ℤ → ℚ} (h : IsBPSNumbers P N)
    (h' : IsBPSNumbers P N') : N = N' := by
  set M : ℕ → ℤ →₀ ℚ := fun g => Finsupp.ofSupportFinite (fun j => N (g, j)) (h.1 g)
  set M' : ℕ → ℤ →₀ ℚ := fun g => Finsupp.ofSupportFinite (fun j => N' (g, j)) (h'.1 g)
  rw [isBPSNumbers_iff_rootRing (M := M) fun _ _ => rfl] at h
  rw [isBPSNumbers_iff_rootRing (M := M') fun _ _ => rfl] at h'
  suffices hMM : ∀ g, M g = M' g from funext fun gj => DFunLike.congr_fun (hMM gj.1) gj.2
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    obtain ⟨x, hx, hN⟩ := h (g + 1)
    obtain ⟨x', hx', hN'⟩ := h' (g + 1)
    by_contra hne
    obtain ⟨u, hu, hunit⟩ := exists_coe_eq_laurentInA (M g - M' g)
    have hu' := hunit (sub_ne_zero.2 hne)
    have hz : genusVariable ≠ 0 := coe_genusRoot ▸ fun h => genusRoot_ne_zero (Subtype.ext h)
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => by
      rw [ih i (Finset.mem_range.1 hi)]] at hN
    rw [Finset.sum_range_succ] at hN'
    have h1 : (u : AQField) = genusVariable ^ 2 * (x' - x) := by
      rw [hu, laurentInA_sub]
      refine mul_right_cancel₀ (pow_ne_zero (2 * g) hz) ?_
      linear_combination hN' - hN
    have h2 : u = genusRoot * (genusRoot * (⟨x', hx'⟩ - ⟨x, hx⟩)) :=
      Subtype.ext (by
        rw [h1]
        simp only [Subalgebra.coe_mul, coe_genusRoot, Subalgebra.coe_sub]
        ring)
    exact not_isUnit_genusRoot (isUnit_of_mul_isUnit_left (h2 ▸ hu'))

/-- The finite sum of an expansion, by genera. -/
theorem sum_eq_sum_range {N : ℕ × ℤ →₀ ℚ} {M : ℕ} (hM : ∀ g, M ≤ g → N.curry g = 0) :
    (N.sum fun gj c => algebraMap ℚ AQField c * genusVariable ^ (2 * gj.1) *
      ((AQField.a ^ gj.2 : AQFieldˣ) : AQField)) =
      ∑ g ∈ Finset.range M, laurentInA (N.curry g) * genusVariable ^ (2 * g) := by
  rw [← Finsupp.sum_curry_index N (fun g j c => algebraMap ℚ AQField c *
    genusVariable ^ (2 * g) * ((AQField.a ^ j : AQFieldˣ) : AQField)),
    Finsupp.sum_of_support_subset (s := Finset.range M)]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [laurentInA, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro g hg
    by_contra h
    exact Finsupp.mem_support_iff.1 hg (hM g (by simpa using h))
  · intro g _
    exact Finsupp.sum_zero_index

/-- **Finitely many nonzero numbers** are the BPS numbers of a function exactly when the function
is the finite sum of the expansion, here multiplied by `z²`. -/
theorem isBPSNumbers_iff_sum {P : AQField} {N : ℕ × ℤ →₀ ℚ} :
    IsBPSNumbers P N ↔ P * genusVariable ^ 2 = N.sum fun gj c =>
      algebraMap ℚ AQField c * genusVariable ^ (2 * gj.1) *
        ((AQField.a ^ gj.2 : AQFieldˣ) : AQField) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ g, M ≤ g → N.curry g = 0 := by
    refine ⟨N.curry.support.sup id + 1, fun g hg => ?_⟩
    by_contra h
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    simp only [id] at this
    omega
  rw [sum_eq_sum_range hM, isBPSNumbers_iff_rootRing (N := N) (M := N.curry) fun _ _ => rfl]
  constructor
  · intro h
    obtain ⟨d, hd, hM'⟩ := h M
    set D : rootRing 1 := genusRoot ^ (2 * M) * ⟨d, hd⟩ with hD
    have hDz : (D : AQField) = genusVariable ^ (2 * M) * d := by
      rw [hD, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_genusRoot]
    have hmem : D ∈ ⨅ i, Ideal.span {genusRoot} ^ i := by
      refine Ideal.mem_iInf.2 fun i => ?_
      obtain ⟨x, hx, hG⟩ := h (i + M)
      have h1 : ∑ g ∈ Finset.range (i + M), laurentInA (N.curry g) * genusVariable ^ (2 * g) =
          ∑ g ∈ Finset.range M, laurentInA (N.curry g) * genusVariable ^ (2 * g) :=
        (Finset.sum_subset (Finset.range_mono (Nat.le_add_left M i)) fun g _ hg => by
          rw [hM g (by simpa using hg), laurentInA, Finsupp.sum_zero_index, zero_mul]).symm
      rw [h1, hM', add_right_inj] at hG
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      refine ⟨genusRoot ^ (i + 2 * M) * ⟨x, hx⟩, Subtype.ext ?_⟩
      rw [hDz, hG]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_genusRoot]
      ring
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (mt Ideal.span_singleton_eq_top.1 not_isUnit_genusRoot),
      Ideal.mem_bot] at hmem
    rw [hM', ← hDz, hmem, ZeroMemClass.coe_zero, add_zero]
  · intro h G
    have h1 : P * genusVariable ^ 2 = ∑ g ∈ Finset.range (G + M),
        laurentInA (N.curry g) * genusVariable ^ (2 * g) := by
      rw [h]
      refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left M G)) fun g _ hg => ?_
      rw [hM g (by simpa using hg), laurentInA, Finsupp.sum_zero_index, zero_mul]
    choose y hy _ using fun g => exists_coe_eq_laurentInA (N.curry g)
    refine ⟨(∑ i ∈ Finset.range M, y (G + i) * genusRoot ^ (2 * i) : rootRing 1), Subtype.prop _,
      ?_⟩
    rw [h1, Finset.sum_range_add, add_right_inj, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_genusRoot, hy]
    ring

end LMOV

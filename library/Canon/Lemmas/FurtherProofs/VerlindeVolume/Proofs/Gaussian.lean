/-
Gaussian integrals in the coordinates on the simple coroots.
-/
import Canon.Lemmas.LowDimensionalTopology.Witten.GaussianWeylProduct
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Gaussian

/-!
# Gaussian integrals for a Cartan datum

The integral of `exp (-(x, M x))` for a positive definite matrix `M`, and the integral of a
Gaussian of the invariant form against the squares of the positive roots, in the coordinates on
the simple coroots.

## Main results

* `FurtherProofs.VerlindeVolume.integral_exp_neg_posDef`
* `FurtherProofs.VerlindeVolume.integral_gaussian_mul_sq_prod_roots`
-/

open Matrix MeasureTheory QuantumGroup Finset
open scoped Real

noncomputable section

namespace FurtherProofs.VerlindeVolume

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Gaussian integral of a positive definite matrix.** -/
theorem integral_exp_neg_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ M *ᵥ x)) = √π ^ Fintype.card ι / √M.det := by
  obtain ⟨P, -, hP, h1, -⟩ :=
    VolumeConjecture.Expansion.exists_congr_one_and_diagonal hM (B := 0) isHermitian_zero
  have hdet : P.det ^ 2 * M.det = 1 := by
    have h := congrArg Matrix.det h1
    rw [det_mul, det_mul, det_transpose, det_one] at h
    linear_combination h
  have hroot : |P.det| = (√M.det)⁻¹ := by
    have h2 : |P.det| * √M.det = 1 := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), hdet, Real.sqrt_one]
    exact eq_inv_of_mul_eq_one_left h2
  have hc : Continuous fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ M *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have e := integral_map (f := fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ M *ᵥ x)))
    (φ := fun y => P *ᵥ y) (μ := volume) (by fun_prop) hc.aestronglyMeasurable
  rw [VolumeConjecture.Expansion.map_mulVec_volume hP, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)] at e
  have h3 : ∀ y : ι → ℝ,
      Real.exp (-((P *ᵥ y) ⬝ᵥ M *ᵥ (P *ᵥ y))) = ∏ i, Real.exp (-1 * y i ^ 2) := by
    intro y
    rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h1, one_mulVec,
      ← Real.exp_sum]
    congr 1
    simp [dotProduct, ← Finset.sum_neg_distrib, sq]
  simp_rw [h3] at e
  rw [integral_fintype_prod_volume_eq_prod fun _ (t : ℝ) => Real.exp (-1 * t ^ 2)] at e
  simp only [integral_gaussian, div_one, prod_const, card_univ] at e
  rw [abs_inv, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (abs_ne_zero.2 hP)] at e
  rw [e, hroot]
  ring

/-- The square root of a power. -/
theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = √x ^ n := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt hx]

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- The symmetrised Cartan matrix is positive definite. -/
theorem posDef_pairing (hC : C.IsFiniteType) :
    ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_
  · simp only [map_apply, of_apply, star_trivial, CartanDatum.pairing]
    exact_mod_cast C.symm j i
  · rw [star_trivial, ← CartanDatum.realForm_eq_dotProduct]
    exact hC.realForm_pos C hx

/-- The determinant of the symmetrised Cartan matrix. -/
theorem det_pairing_eq :
    ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)).det =
      (∏ i, (C.d i : ℝ)) * (C.cartan.det : ℝ) := by
  have h : (Matrix.of C.pairing).map (Int.cast : ℤ → ℝ) =
      diagonal (fun i => (C.d i : ℝ)) * C.cartan.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [CartanDatum.pairing, diagonal_mul]
  rw [h, det_mul, det_diagonal, Int.cast_det]

/-- The Gaussian integral of the invariant form. -/
theorem integral_exp_neg_realForm (hC : C.IsFiniteType) :
    ∫ z : I → ℝ, Real.exp (-(C.realForm z z / 2)) =
      √(2 * π) ^ Fintype.card I / √((∏ i, (C.d i : ℝ)) * (C.cartan.det : ℝ)) := by
  set M := (Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)
  have hpos : M.PosDef := posDef_pairing hC
  have hdet : M.det = (∏ i, (C.d i : ℝ)) * (C.cartan.det : ℝ) := det_pairing_eq
  have h := integral_exp_neg_posDef (hpos.smul (half_pos (zero_lt_one' ℝ)))
  have hM : 0 < M.det := hpos.det_pos
  have h1 : ∀ z : I → ℝ, z ⬝ᵥ ((1 / 2 : ℝ) • M) *ᵥ z = C.realForm z z / 2 := fun z => by
    rw [smul_mulVec, dotProduct_smul, ← CartanDatum.realForm_eq_dotProduct, smul_eq_mul]
    ring
  simp only [h1] at h
  rw [h, det_smul, ← hdet, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
    mul_pow]
  have h2 : √((1 / 2 : ℝ) ^ Fintype.card I) = (√2 ^ Fintype.card I)⁻¹ := by
    rw [one_div, inv_pow, Real.sqrt_inv, sqrt_pow_eq zero_le_two]
  rw [h2]
  have : √M.det ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have : √(2 : ℝ) ≠ 0 := by positivity
  field_simp

omit [DecidableEq I] in
/-- A root in the coordinates on the simple coroots. -/
theorem realForm_div_d (β : I → ℤ) (y : I → ℝ) :
    C.realForm (fun i => (β i : ℝ)) (fun i => y i / C.d i) = ∑ i, (C.toWeight β i : ℝ) * y i := by
  rw [CartanDatum.realForm_comm, CartanDatum.realForm_eq_sum_coroot]
  refine sum_congr rfl fun i _ => ?_
  have : (C.d i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  rw [CartanDatum.toWeight_apply]
  push_cast
  rw [div_mul_cancel₀ _ this, mul_comm]
  exact congrArg (· * _) (sum_congr rfl fun k _ => mul_comm _ _)

/-- **The Gaussian integral against the squares of the roots** in the coordinates on the simple
coroots. -/
theorem integral_gaussian_mul_sq_prod_roots (hC : C.IsFiniteType) {a : ℝ} (ha : 0 < a) :
    ∫ y : I → ℝ, Real.exp (-(a * C.realForm (fun i => y i / C.d i) fun i => y i / C.d i)) *
        (∏ β ∈ hC.finite_positiveRoots.toFinset, ∑ i, (C.toWeight β i : ℝ) * y i) ^ 2 =
      (Nat.card C.weylGroup : ℝ) *
        (∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β C.rho : ℝ)) *
        (√(2 * π) ^ Fintype.card I * √((∏ i, (C.d i : ℝ)) / (C.cartan.det : ℝ)) /
          √(2 * a) ^ (Fintype.card I + 2 * C.positiveRoots.ncard)) := by
  set S := hC.finite_positiveRoots.toFinset
  set c := √(2 * a)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcc : c ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  set D := ∏ i, (C.d i : ℝ)
  have hd : ∀ i, (0 : ℝ) < C.d i := fun i => Nat.cast_pos.2 (C.d_pos i)
  have hD : 0 < D := prod_pos fun i _ => hd i
  -- the substitution
  let A : Matrix I I ℝ := diagonal fun i => (C.d i : ℝ) / c
  have hA : A.det = D / c ^ Fintype.card I := by
    rw [det_diagonal, prod_div_distrib, prod_const, card_univ]
  have hA0 : A.det ≠ 0 := by rw [hA]; positivity
  let F : (I → ℝ) → ℝ := fun y =>
    Real.exp (-(a * C.realForm (fun i => y i / C.d i) fun i => y i / C.d i)) *
      (∏ β ∈ S, ∑ i, (C.toWeight β i : ℝ) * y i) ^ 2
  have hFc : Continuous F := by
    simp only [F, CartanDatum.realForm]
    fun_prop
  have e := integral_map (f := F) (φ := fun z => A *ᵥ z) (μ := volume) (by fun_prop)
    hFc.aestronglyMeasurable
  rw [VolumeConjecture.Expansion.map_mulVec_volume hA0, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)] at e
  have hz : ∀ z : I → ℝ, (fun i => (A *ᵥ z) i / (C.d i : ℝ)) = c⁻¹ • z := fun z => by
    funext i
    simp only [A, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    have := (hd i).ne'
    field_simp
  have hF : ∀ z : I → ℝ, F (A *ᵥ z) = (c ^ (2 * S.card))⁻¹ *
      ((∏ β ∈ S, C.realForm (fun i => (β i : ℝ)) z) ^ 2 * Real.exp (-(C.realForm z z / 2))) := by
    intro z
    simp only [F, ← realForm_div_d, hz, C.realForm_smul_left, C.realForm_smul_right,
      prod_mul_distrib, prod_const]
    have h1 : a * (c⁻¹ * (c⁻¹ * C.realForm z z)) = C.realForm z z / 2 := by
      field_simp
      rw [hcc]
      ring
    rw [h1, mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm S.card 2]
    ring
  have hG : ∫ z : I → ℝ, (∏ β ∈ S, C.realForm (fun i => (β i : ℝ)) z) ^ 2 *
      Real.exp (-(C.realForm z z / 2)) = (Nat.card C.weylGroup : ℝ) *
        (∏ β ∈ S, (C.form β C.rho : ℝ)) *
          (√(2 * π) ^ Fintype.card I / √(D * (C.cartan.det : ℝ))) :=
    (LowDimensionalTopology.Witten.integral_sq_prod_realForm_mul_gaussian hC).trans
      (congrArg _ (integral_exp_neg_realForm hC))
  simp only [hF, integral_const_mul, hG] at e
  have hdet : 0 < (C.cartan.det : ℝ) := Int.cast_pos.2 hC.det_cartan_pos
  have hN : S.card = C.positiveRoots.ncard :=
    (Set.ncard_eq_toFinset_card _ hC.finite_positiveRoots).symm
  have hAp : 0 < A.det := by rw [hA]; positivity
  rw [abs_inv, abs_of_pos hAp, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hA0] at e
  have hs : √(D / (C.cartan.det : ℝ)) = D / √(D * (C.cartan.det : ℝ)) := by
    rw [Real.sqrt_div hD.le, Real.sqrt_mul hD.le]
    have := Real.sqrt_pos.2 hD
    have := Real.sqrt_pos.2 hdet
    field_simp
    exact Real.sq_sqrt hD.le
  refine e.trans ?_
  rw [hA, hs, hN, pow_add]
  field_simp

end FurtherProofs.VerlindeVolume

end

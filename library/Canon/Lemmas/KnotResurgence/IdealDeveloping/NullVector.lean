/-
Isometries of hyperbolic 3-space as linear maps of Minkowski space, and the null vectors at
infinity.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.HermitianVector
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Mathlib.LinearAlgebra.Determinant

/-!
# Linear maps of isometries, null vectors of ideal points

Every isometry of hyperbolic 3-space is the restriction to the sheet of a linear map of Minkowski
space that preserves the pairing, and it is the Poincaré extension of a Möbius transformation
exactly when the determinant of that map is positive.  A point at infinity gives the null vector
of its Hermitian matrix, which the linear map of a Möbius transformation carries to a positive
multiple of the null vector of the image.

## Main definitions

* `Hyperbolic.nullVector`: the null vector of a point at infinity.
* `Hyperbolic.linearOf`: the linear map of an isometry.

## Main results

* `Hyperbolic.det_linearOf_pos_iff`: orientation is the sign of the determinant.
* `Hyperbolic.exists_smul_nullVector`: equivariance of the null vectors.
* `Hyperbolic.exists_isometryEquiv_linearOf_eq`: isometries from linear maps.
-/

noncomputable section

open Matrix Complex
open scoped MatrixGroups OnePoint ComplexConjugate

namespace Hyperbolic

open Hyperbolic.UpperHalfSpace Turnover
open _root_.UpperHalfSpace (minkowskiPairing minkowskiPairing_comm
  minkowskiPairing_add_left minkowskiPairing_add_right minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_pos)

/-- The vector of a Hermitian matrix. -/
def unherm (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![((M 0 0).re + (M 1 1).re) / 2, (M 0 1).re, (M 0 1).im, ((M 0 0).re - (M 1 1).re) / 2]

/-- A Hermitian matrix is the matrix of its vector. -/
theorem herm_unherm {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Mᴴ = M) : herm (unherm M) = M := by
  have h : ∀ i j, conj (M j i) = M i j := fun i j => by
    have := congrFun (congrFun hM i) j
    simpa [Matrix.conjTranspose_apply] using this
  have h00 := (Complex.conj_eq_iff_re.1 (h 0 0))
  have h11 := (Complex.conj_eq_iff_re.1 (h 1 1))
  have h10 := h 1 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm, unherm]
  · rw [← h00]; simp; ring
  · apply Complex.ext <;> simp
  · rw [← h10]; apply Complex.ext <;> simp
  · rw [← h11]; simp; ring

/-- The matrix of a vector is Hermitian. -/
theorem conjTranspose_herm (x : Fin 4 → ℝ) : (herm x)ᴴ = herm x := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [herm, Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- The null vector of a point of the sphere at infinity. -/
def nullVector (w : OnePoint ℂ) : Fin 4 → ℝ :=
  unherm (idealPointMatrix w)

theorem nullVector_infty : nullVector ∞ = ![1 / 2, 0, 0, 1 / 2] := by
  simp [nullVector, unherm, idealPointMatrix_infty]

theorem nullVector_coe (v : ℂ) :
    nullVector (v : OnePoint ℂ) = ![(normSq v + 1) / 2, v.re, v.im, (normSq v - 1) / 2] := by
  simp [nullVector, unherm, idealPointMatrix_coe]

/-- The matrix of the null vector is the null matrix. -/
theorem herm_nullVector (w : OnePoint ℂ) : herm (nullVector w) = idealPointMatrix w := by
  refine herm_unherm ?_
  induction w using OnePoint.rec with
  | infty =>
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [idealPointMatrix_infty, Matrix.conjTranspose_apply]
  | coe v =>
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [idealPointMatrix_coe, Matrix.conjTranspose_apply]

/-- Null vectors are null. -/
@[simp] theorem minkowskiPairing_nullVector_self (w : OnePoint ℂ) :
    minkowskiPairing (nullVector w) (nullVector w) = 0 := by
  induction w using OnePoint.rec with
  | infty => simp [nullVector_infty, minkowskiPairing]
  | coe v =>
    simp [nullVector_coe, minkowskiPairing, normSq_apply]
    ring

/-- The pairing of `∞` with a point of the plane. -/
@[simp] theorem minkowskiPairing_nullVector_infty (v : ℂ) :
    minkowskiPairing (nullVector ∞) (nullVector v) = 1 / 2 := by
  simp [nullVector_infty, nullVector_coe, minkowskiPairing]
  ring

/-- The pairing of a point of the plane with `∞`. -/
@[simp] theorem minkowskiPairing_nullVector_coe_infty (v : ℂ) :
    minkowskiPairing (nullVector v) (nullVector ∞) = 1 / 2 := by
  rw [minkowskiPairing_comm, minkowskiPairing_nullVector_infty]

/-- The pairing of two points of the plane. -/
@[simp] theorem minkowskiPairing_nullVector_coe (u v : ℂ) :
    minkowskiPairing (nullVector u) (nullVector v) = normSq (u - v) / 2 := by
  simp [nullVector_coe, minkowskiPairing, normSq_apply]
  ring

/-- Null vectors point to the future. -/
theorem nullVector_zero_pos (w : OnePoint ℂ) : 0 < nullVector w 0 := by
  induction w using OnePoint.rec with
  | infty => simp [nullVector_infty]
  | coe v =>
    have := normSq_nonneg v
    simp [nullVector_coe]
    linarith

/-- Two null vectors pair positively unless the points agree. -/
theorem minkowskiPairing_nullVector_pos {u w : OnePoint ℂ} (h : u ≠ w) :
    0 < minkowskiPairing (nullVector u) (nullVector w) := by
  induction u using OnePoint.rec with
  | infty =>
    induction w using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe v => simp
  | coe a =>
    induction w using OnePoint.rec with
    | infty => simp
    | coe v =>
      simp only [minkowskiPairing_nullVector_coe]
      have : a - v ≠ 0 := sub_ne_zero.2 fun e => h (congrArg _ e)
      have := normSq_pos.2 this
      linarith

/-- Proportional null vectors belong to one point. -/
theorem eq_of_nullVector_eq_smul {u w : OnePoint ℂ} {c : ℝ}
    (h : nullVector u = c • nullVector w) : u = w := by
  by_contra hne
  have h1 := minkowskiPairing_nullVector_pos hne
  rw [h, minkowskiPairing_smul_left, minkowskiPairing_nullVector_self, mul_zero] at h1
  exact lt_irrefl _ h1

/-- The congruence by a matrix, on vectors. -/
def moebiusLinear (g : SL(2, ℂ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := unherm ((g : Matrix (Fin 2) (Fin 2) ℂ) * herm x * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
  map_add' x y := by
    have : herm (x + y) = herm x + herm y := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [herm] <;> ring
    rw [this, Matrix.mul_add, Matrix.add_mul]
    funext i
    fin_cases i <;> simp [unherm] <;> ring
  map_smul' c x := by
    have : herm (c • x) = (c : ℂ) • herm x := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [herm] <;> ring
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
    funext i
    fin_cases i <;> simp [unherm] <;> ring

/-- The matrix of the congruent vector. -/
theorem herm_moebiusLinear (g : SL(2, ℂ)) (x : Fin 4 → ℝ) :
    herm (moebiusLinear g x) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * herm x * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  herm_unherm (by simp [Matrix.conjTranspose_mul, conjTranspose_herm, Matrix.mul_assoc])

/-- The congruence is the action on the sheet. -/
theorem moebiusLinear_sheetVector (g : SL(2, ℂ)) (X : UpperHalfSpace) :
    moebiusLinear g (sheetVector X) = sheetVector (g • X) :=
  herm_injective (by rw [herm_moebiusLinear, herm_sheetVector_smul])

/-- **Equivariance of the null vectors.** -/
theorem exists_smul_nullVector (g : SL(2, ℂ)) (w : OnePoint ℂ) :
    ∃ κ : ℝ, 0 < κ ∧ moebiusLinear g (nullVector w) = κ • nullVector (moebiusAtInfinity g w) := by
  obtain ⟨κ, hκ, h⟩ := exists_smul_idealPointMatrix g w
  refine ⟨κ, hκ, herm_injective ?_⟩
  rw [herm_moebiusLinear, herm_nullVector, h]
  have : herm (κ • nullVector (moebiusAtInfinity g w)) =
      (κ : ℂ) • herm (nullVector (moebiusAtInfinity g w)) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [herm] <;> ring
  rw [this, herm_nullVector]
  ext a b
  simp [moebiusAtInfinity, Complex.real_smul]

/-- The congruence keeps the pairing. -/
theorem minkowskiPairing_moebiusLinear (g : SL(2, ℂ)) (x y : Fin 4 → ℝ) :
    minkowskiPairing (moebiusLinear g x) (moebiusLinear g y) = minkowskiPairing x y := by
  have h : ∀ z, minkowskiPairing (moebiusLinear g z) (moebiusLinear g z) = minkowskiPairing z z :=
    fun z => by
      have := det_herm (moebiusLinear g z)
      rw [herm_moebiusLinear, det_mul, det_mul, det_conjTranspose, g.det_coe, det_herm] at this
      simpa using this.symm
  have hxy := h (x + y)
  simp only [map_add, minkowskiPairing_add_left, minkowskiPairing_add_right, h,
    minkowskiPairing_comm y x, minkowskiPairing_comm (moebiusLinear g y) (moebiusLinear g x)]
    at hxy
  linarith

/-- The congruence by the identity. -/
theorem moebiusLinear_one : moebiusLinear 1 = LinearMap.id :=
  LinearMap.ext fun x => herm_injective (by simp [herm_moebiusLinear])

/-- The square of the determinant of a map that keeps the pairing is one. -/
theorem det_sq_eq_one {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hL : ∀ x y, minkowskiPairing (L x) (L y) = minkowskiPairing x y) :
    LinearMap.det L ^ 2 = 1 := by
  set η : Fin 4 → ℝ := ![1, -1, -1, -1] with hη
  set M := LinearMap.toMatrix' L with hM
  have hp : ∀ u v : Fin 4 → ℝ, minkowskiPairing u v = ∑ i, η i * (u i * v i) := fun u v => by
    simp only [minkowskiPairing, Fin.sum_univ_four, hη, Matrix.cons_val]; ring
  have h : M.transpose * Matrix.diagonal η * M = Matrix.diagonal η := by
    ext i j
    have hij := hL (Pi.single i 1) (Pi.single j 1)
    rw [hp, hp] at hij
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hM, LinearMap.toMatrix'_apply]
    calc ∑ k, L (Pi.single i 1) k * η k * L (Pi.single j 1) k
        = ∑ k, η k * (L (Pi.single i 1) k * L (Pi.single j 1) k) := by
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, η k * ((Pi.single i 1 : Fin 4 → ℝ) k * (Pi.single j 1 : Fin 4 → ℝ) k) := hij
      _ = Matrix.diagonal η i j := by
          rw [Matrix.diagonal_apply, Fin.sum_univ_four]
          fin_cases i <;> fin_cases j <;> simp [hη]
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, det_diagonal] at hd
  have hη0 : ∏ i, η i = -1 := by simp [hη, Fin.prod_univ_four]
  rw [hη0, hM, LinearMap.det_toMatrix'] at hd
  linarith

/-- The congruence has determinant one. -/
theorem det_moebiusLinear (g : SL(2, ℂ)) : LinearMap.det (moebiusLinear g) = 1 := by
  obtain ⟨a, ha, ha0, ha1⟩ := exists_path_to_one g
  have hd : Continuous fun s => LinearMap.det (moebiusLinear (a s)) := by
    simp only [← LinearMap.det_toMatrix']
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [LinearMap.toMatrix'_apply]
    have hA : Continuous fun s => ((a s : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtype_val.comp ha
    have hU : Continuous unherm := by
      refine continuous_pi fun k => ?_
      fin_cases k <;> simp [unherm] <;> fun_prop
    exact (continuous_apply i).comp (hU.comp ((hA.matrix_mul continuous_const).matrix_mul
      hA.matrix_conjTranspose))
  have hsq : ∀ s, LinearMap.det (moebiusLinear (a s)) = 1 ∨
      LinearMap.det (moebiusLinear (a s)) = -1 := fun s =>
    sq_eq_one_iff.1 (det_sq_eq_one (minkowskiPairing_moebiusLinear _))
  have h1 : LinearMap.det (moebiusLinear (a 1)) = 1 := by
    rw [ha1, moebiusLinear_one, LinearMap.det_id]
  rw [← ha0]
  refine (hsq 0).resolve_right fun h0 => ?_
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hd.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (LinearMap.det (moebiusLinear (a 0)))
      (LinearMap.det (moebiusLinear (a 1))) by rw [h0, h1]; norm_num)
  have hs' : LinearMap.det (moebiusLinear (a s)) = 0 := hs
  rcases hsq s with h | h <;> linarith

/-- The linear map of the reflection `(z, t) ↦ (conj z, t)`. -/
def reflectionLinear : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Matrix.toLin' (Matrix.diagonal ![1, 1, -1, 1])

/-- The reflection on the sheet. -/
theorem reflectionLinear_sheetVector (X : UpperHalfSpace) :
    reflectionLinear (sheetVector X) = sheetVector (reflection X) := by
  have h : ∀ Y : UpperHalfSpace, sheetVector Y =
      ![(Y.z.re ^ 2 + Y.z.im ^ 2 + Y.t ^ 2 + 1) / (2 * Y.t), Y.z.re / Y.t,
        Y.z.im / Y.t, (Y.z.re ^ 2 + Y.z.im ^ 2 + Y.t ^ 2 - 1) / (2 * Y.t)] := fun Y => rfl
  funext i
  simp only [reflectionLinear, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [h, h]
  fin_cases i <;> simp [reflection_apply_z, reflection_apply_t, neg_div]

theorem minkowskiPairing_reflectionLinear (x y : Fin 4 → ℝ) :
    minkowskiPairing (reflectionLinear x) (reflectionLinear y) = minkowskiPairing x y := by
  simp [reflectionLinear, minkowskiPairing, Matrix.mulVec_diagonal]

theorem det_reflectionLinear : LinearMap.det reflectionLinear = -1 := by
  simp [reflectionLinear, Fin.prod_univ_four]

/-- Linear maps that agree on the sheet agree. -/
theorem linearMap_ext_sheetVector {L L' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (h : ∀ X : UpperHalfSpace, L (sheetVector X) = L' (sheetVector X)) : L = L' := by
  have hs : ∀ (z : ℂ) (t : ℝ) (ht : 0 < t), sheetVector (UpperHalfSpace.mk z t ht) =
      ![(z.re ^ 2 + z.im ^ 2 + t ^ 2 + 1) / (2 * t), z.re / t,
        z.im / t, (z.re ^ 2 + z.im ^ 2 + t ^ 2 - 1) / (2 * t)] := fun z t ht => rfl
  set s0 := sheetVector (UpperHalfSpace.mk 0 1 one_pos) with hs0
  set s1 := sheetVector (UpperHalfSpace.mk 0 2 two_pos) with hs1
  set s2 := sheetVector (UpperHalfSpace.mk 1 1 one_pos) with hs2
  set s3 := sheetVector (UpperHalfSpace.mk Complex.I 1 one_pos) with hs3
  refine LinearMap.ext fun x => ?_
  have hx : x = (x 0 - (5 / 3) * x 3 - (2 / 3) * x 1 - (2 / 3) * x 2) • s0 +
      ((4 / 3) * x 3 - (2 / 3) * x 1 - (2 / 3) * x 2) • s1 + x 1 • s2 + x 2 • s3 := by
    rw [hs0, hs1, hs2, hs3, hs, hs, hs, hs]
    refine funext fun i => ?_
    match i with
    | 0 => simp [Matrix.vecHead, Matrix.vecTail]; ring
    | 1 => simp [Matrix.vecHead, Matrix.vecTail]
    | 2 => simp [Matrix.vecHead, Matrix.vecTail]
    | 3 => simp [Matrix.vecHead, Matrix.vecTail]; ring
  rw [hx]
  simp only [map_add, map_smul, hs0, hs1, hs2, hs3, h]

/-- Every isometry is the restriction of a linear map that keeps the pairing, whose determinant
is positive exactly for the extensions of Möbius transformations. -/
theorem exists_linear (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), (∀ X, L (sheetVector X) = sheetVector (f X)) ∧
      (∀ x y, minkowskiPairing (L x) (L y) = minkowskiPairing x y) ∧
      (0 < LinearMap.det L ↔ f ∈ moebius.range) := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · exact ⟨moebiusLinear A, moebiusLinear_sheetVector A, minkowskiPairing_moebiusLinear A,
      iff_of_true (by simp [det_moebiusLinear]) ⟨A, rfl⟩⟩
  · refine ⟨moebiusLinear A ∘ₗ reflectionLinear, fun X => ?_, fun x y => ?_, ?_⟩
    · rw [LinearMap.comp_apply, reflectionLinear_sheetVector, moebiusLinear_sheetVector]
      rfl
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, minkowskiPairing_moebiusLinear,
        minkowskiPairing_reflectionLinear]
    · rw [LinearMap.det_comp, det_moebiusLinear, det_reflectionLinear]
      refine ⟨fun h => absurd h (by norm_num), fun ⟨B, hB⟩ => ?_⟩
      have h1 : moebiusLinear (A⁻¹ * B) = reflectionLinear := linearMap_ext_sheetVector fun X => by
        rw [reflectionLinear_sheetVector, moebiusLinear_sheetVector]
        congr 1
        show moebius (A⁻¹ * B) X = reflection X
        rw [map_mul, hB, map_inv, inv_mul_cancel_left]
      have h2 := congrArg LinearMap.det h1
      rw [det_moebiusLinear, det_reflectionLinear] at h2
      norm_num at h2

/-- The linear map of an isometry. -/
def linearOf (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (exists_linear f).choose

variable (f g : UpperHalfSpace ≃ᵢ UpperHalfSpace)

theorem linearOf_sheetVector (X : UpperHalfSpace) :
    linearOf f (sheetVector X) = sheetVector (f X) :=
  (exists_linear f).choose_spec.1 X

theorem minkowskiPairing_linearOf (x y : Fin 4 → ℝ) :
    minkowskiPairing (linearOf f x) (linearOf f y) = minkowskiPairing x y :=
  (exists_linear f).choose_spec.2.1 x y

/-- **Orientation is the sign of the determinant.** -/
theorem det_linearOf_pos_iff : 0 < LinearMap.det (linearOf f) ↔ f ∈ moebius.range :=
  (exists_linear f).choose_spec.2.2

theorem linearOf_mul : linearOf (f * g) = linearOf f ∘ₗ linearOf g :=
  linearMap_ext_sheetVector fun X => by
    simp [linearOf_sheetVector, IsometryEquiv.mul_apply]

theorem linearOf_one : linearOf 1 = LinearMap.id :=
  linearMap_ext_sheetVector fun X => by simp [linearOf_sheetVector]

theorem linearOf_moebius (A : SL(2, ℂ)) : linearOf (moebius A) = moebiusLinear A :=
  linearMap_ext_sheetVector fun X => by
    rw [linearOf_sheetVector, moebiusLinear_sheetVector]
    rfl

theorem det_linearOf_ne_zero : LinearMap.det (linearOf f) ≠ 0 := fun h => by
  simpa [h] using det_sq_eq_one (minkowskiPairing_linearOf f)

theorem linearOf_injective : Function.Injective (linearOf f) := fun x y h => by
  have := congrArg (linearOf f⁻¹) h
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← linearOf_mul, inv_mul_cancel,
    linearOf_one] at this

/-- An isometry is determined by its linear map. -/
theorem eq_of_linearOf_eq {f g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : linearOf f = linearOf g) : f = g :=
  IsometryEquiv.ext fun X => sheetVector_injective
    (by rw [← linearOf_sheetVector, h, linearOf_sheetVector])

/-- A linear map that keeps the pairing and the future of one point of the sheet is that of an
isometry. -/
theorem exists_isometryEquiv_linearOf_eq {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hL : ∀ x y, minkowskiPairing (L x) (L y) = minkowskiPairing x y)
    {X₀ : UpperHalfSpace} (h0 : 0 < L (sheetVector X₀) 0) :
    ∃ f : UpperHalfSpace ≃ᵢ UpperHalfSpace, linearOf f = L := by
  have hfut : ∀ X : UpperHalfSpace, 0 < L (sheetVector X) 0 := fun X => by
    have hp : 0 < minkowskiPairing (L (sheetVector X)) (L (sheetVector X₀)) := by
      rw [hL, ← cosh_dist_eq_pairing]
      positivity
    have hX : minkowskiPairing (L (sheetVector X)) (L (sheetVector X)) = 1 := by
      rw [hL, sheetVector_self]
    have hX₀ : minkowskiPairing (L (sheetVector X₀)) (L (sheetVector X₀)) = 1 := by
      rw [hL, sheetVector_self]
    generalize L (sheetVector X) = u at *
    generalize L (sheetVector X₀) = w at *
    simp only [minkowskiPairing] at hp hX hX₀
    by_contra hu
    push Not at hu
    nlinarith [sq_nonneg (u 1 * w 2 - u 2 * w 1), sq_nonneg (u 1 * w 3 - u 3 * w 1),
      sq_nonneg (u 2 * w 3 - u 3 * w 2), mul_nonpos_of_nonpos_of_nonneg hu h0.le]
  obtain ⟨G, hG, hGL⟩ := exists_isometry_sheetVector_eq L hL hfut
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
    have h : ∀ y, minkowskiPairing x y = 0 := fun y => by
      rw [← hL, hx]
      simp [minkowskiPairing]
    funext i
    have := h (Pi.single i 1)
    fin_cases i <;> simpa [minkowskiPairing] using this
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  have hbij : Function.Bijective G := by
    refine ⟨hG.injective, fun Y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj (sheetVector Y)
    have hxx : minkowskiPairing x x = 1 := by rw [← hL, hx, sheetVector_self]
    rcases lt_trichotomy (x 0) 0 with hn | hz | hp
    · obtain ⟨X, hX⟩ := exists_sheetVector_eq (x := -x)
        (by rw [← hxx]; simp [minkowskiPairing]) (by simp [hn])
      have := hfut X
      rw [hX, map_neg, hx] at this
      linarith [sheetVector_zero_pos Y, show -(sheetVector Y 0) > 0 from this]
    · exfalso
      simp only [minkowskiPairing, hz] at hxx
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    · obtain ⟨X, hX⟩ := exists_sheetVector_eq hxx hp
      exact ⟨X, sheetVector_injective (by rw [hGL, hX, hx])⟩
  refine ⟨⟨Equiv.ofBijective G hbij, hG⟩, linearMap_ext_sheetVector fun X => ?_⟩
  rw [linearOf_sheetVector]
  exact hGL X

end Hyperbolic

/-
Almost complex structures with the same vector field are homotopic.
-/
import Canon.Lemmas.InstantonFloer.SurfaceEquation
import Canon.Lemmas.Links3.Riemannian.SmoothInverse

/-!
# The homotopy of almost complex structures with one vector field

Let `J` and `J'` be almost complex structures on `ℝ × S³` that induce its orientation, such that the
parts of `J(∂/∂t)` and `J'(∂/∂t)` tangent to the sphere are positive multiples of each other.  Then
`N = J + s J'` is invertible for `s ≥ 0`, and `N J N⁻¹` is a structure of the same kind.  It is `J`
for `s = 0` and `J'` for `s = 1`.

## Main results

* `structureBetween`: the structure `N J N⁻¹`.
* `AlmostComplexStructure.exists_homotopy`: almost complex structures on the cylinder over a link
  that are invariant under translations and belong to the same vector field are homotopic.
-/

open scoped Manifold Quaternion ContDiff
open Metric Matrix

noncomputable section

namespace SingularInstanton

/-- The structure `N J N⁻¹` for `N = J + s J'`, which is `J` for `s = 0` and `J'` for `s = 1`. -/
def structureBetween (J J' : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (J + s • J') * J * (J + s • J')⁻¹

variable {J J' : Matrix (Fin 4) (Fin 4) ℝ}

/-- The determinant of `∂/∂t` and three vectors is that of their parts tangent to the sphere. -/
theorem det_time (c x y : Fin 4 → ℝ) : (Matrix.of ![Pi.single 0 1, c, x, y]).det =
    c 1 * (x 2 * y 3 - x 3 * y 2) + c 2 * (x 3 * y 1 - x 1 * y 3) +
      c 3 * (x 1 * y 2 - x 2 * y 1) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  ring

/-- The determinant of a matrix with square `-1` is not negative. -/
theorem det_nonneg_of_mul_self (h : J * J = -1) : 0 ≤ J.det := by
  have h1 : (1 + J) * (1 + J) = (2 : ℝ) • J := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h, two_smul]
    simp
    abel
  have h2 := congrArg det h1
  rw [det_mul, det_smul] at h2
  have h3 := mul_self_nonneg (1 + J).det
  rw [h2] at h3
  exact nonneg_of_mul_nonneg_right h3 (by positivity)

/-- The square of the structure on a vector. -/
theorem mulVec_mulVec_of_mul_self (h : J * J = -1) (u : Fin 4 → ℝ) : J *ᵥ J *ᵥ u = -u := by
  rw [mulVec_mulVec, h, neg_mulVec, one_mulVec]

/-- The vectors `u` and `J u` are independent if `u` is not zero. -/
theorem eq_zero_of_smul_add_smul (h : J * J = -1) {u : Fin 4 → ℝ} (hu : u ≠ 0) {a b : ℝ}
    (h0 : a • u + b • J *ᵥ u = 0) : a = 0 ∧ b = 0 := by
  have h2 := congrArg (fun v => a • v - b • J *ᵥ v) h0
  simp only [mulVec_add, mulVec_smul, mulVec_mulVec_of_mul_self h, mulVec_zero, smul_zero,
    sub_zero] at h2
  have h3 : (a ^ 2 + b ^ 2) • u = 0 := by
    rw [← h2]
    module
  simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).1
    ((smul_eq_zero.1 h3).resolve_right hu)

/-- A vector `w` for which `∂/∂t`, `J(∂/∂t)`, `w` and `J w` are dependent is a combination of the
first two. -/
theorem exists_eq_of_det_eq_zero (h : J * J = -1) {w : Fin 4 → ℝ}
    (hw : (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, w, J *ᵥ w]).det = 0) :
    ∃ a b : ℝ, w = a • Pi.single 0 1 + b • J *ᵥ Pi.single 0 1 := by
  have he : (Pi.single 0 1 : Fin 4 → ℝ) ≠ 0 := by simp
  generalize (Pi.single 0 1 : Fin 4 → ℝ) = e at *
  obtain ⟨v, hv, h0⟩ := exists_vecMul_eq_zero_iff.2 hw
  have h1 : v 0 • e + v 1 • J *ᵥ e + (v 2 • w + v 3 • J *ᵥ w) = 0 := by
    rw [← h0, vecMul_eq_sum, Fin.sum_univ_four]
    exact add_assoc _ _ _ |>.symm
  have h2 := congrArg (fun u => v 2 • u - v 3 • J *ᵥ u) h1
  simp only [mulVec_add, mulVec_smul, mulVec_mulVec_of_mul_self h, mulVec_zero, smul_zero,
    sub_zero] at h2
  have h3 : v 2 ^ 2 + v 3 ^ 2 ≠ 0 := fun h3 => by
    obtain ⟨h4, h5⟩ : v 2 = 0 ∧ v 3 = 0 := by
      simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h3
    rw [h4, h5, zero_smul, zero_smul, add_zero, add_zero] at h1
    obtain ⟨h6, h7⟩ := eq_zero_of_smul_add_smul h he h1
    refine hv (funext fun i => ?_)
    fin_cases i <;> assumption
  refine ⟨-(v 2 ^ 2 + v 3 ^ 2)⁻¹ * (v 2 * v 0 + v 3 * v 1),
    -(v 2 ^ 2 + v 3 ^ 2)⁻¹ * (v 2 * v 1 - v 3 * v 0), ?_⟩
  have h4 : (v 2 ^ 2 + v 3 ^ 2) • w = -((v 2 * v 0 + v 3 * v 1) • e +
      (v 2 * v 1 - v 3 * v 0) • J *ᵥ e) := by
    rw [eq_neg_iff_add_eq_zero, ← h2]
    module
  rw [← one_smul ℝ w, ← inv_mul_cancel₀ h3, mul_smul, h4]
  module

section Pair

variable {e : Fin 4 → ℝ} {p q s : ℝ}

/-- The value of `J'` on `J e`, if `J' e` is a combination of `e` and `J e`. -/
theorem mulVec_mulVec_of_eq (h' : J' * J' = -1) (hq : 0 < q)
    (he : J' *ᵥ e = p • e + q • J *ᵥ e) :
    J' *ᵥ J *ᵥ e = -((1 + p ^ 2) / q) • e - p • J *ᵥ e := by
  have h1 := mulVec_mulVec_of_mul_self h' e
  rw [he, mulVec_add, mulVec_smul, mulVec_smul, he] at h1
  have h2 : J' *ᵥ J *ᵥ e = q⁻¹ • q • J' *ᵥ J *ᵥ e := by
    rw [smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
  rw [h2, ← add_sub_cancel_left (p • (p • e + q • J *ᵥ e)) (q • J' *ᵥ J *ᵥ e), h1]
  match_scalars
  · field_simp
    ring
  · field_simp

/-- The values of `J + s J'` on the plane of `e` and `J e`. -/
theorem add_smul_mulVec_of_eq (h : J * J = -1) (h' : J' * J' = -1) (hq : 0 < q)
    (he : J' *ᵥ e = p • e + q • J *ᵥ e) (a b : ℝ) :
    (J + s • J') *ᵥ (a • e + b • J *ᵥ e) =
      (a * (s * p) - b * (1 + s * ((1 + p ^ 2) / q))) • e +
        (a * (1 + s * q) - b * (s * p)) • J *ᵥ e := by
  rw [add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
    mulVec_smul, mulVec_mulVec_of_mul_self h, mulVec_mulVec_of_eq h' hq he, he]
  module

/-- The determinants for two structures with the same plane. -/
theorem det_time_of_eq (he : J' *ᵥ Pi.single 0 1 = p • Pi.single 0 1 + q • J *ᵥ Pi.single 0 1)
    (x y : Fin 4 → ℝ) : (Matrix.of ![Pi.single 0 1, J' *ᵥ Pi.single 0 1, x, y]).det =
      q * (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, x, y]).det := by
  rw [he, det_time, det_time]
  simp
  ring

/-- The sum `J + s J'` is invertible for `s ≥ 0`. -/
theorem det_add_smul_ne_zero (h : J * J = -1) (h' : J' * J' = -1) (hp : IsPositive J)
    (hp' : IsPositive J') (hq : 0 < q)
    (he : J' *ᵥ Pi.single 0 1 = p • Pi.single 0 1 + q • J *ᵥ Pi.single 0 1) (hs : 0 ≤ s) :
    (J + s • J').det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hN⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h1 := hp w
  have h2 := hp' w
  rw [det_time_of_eq he] at h2
  have h3 := nonneg_of_mul_nonneg_right h2 hq
  have h4 : J *ᵥ w = -(s • J' *ᵥ w) := by
    rw [eq_neg_iff_add_eq_zero, ← hN, add_mulVec, smul_mulVec]
  have h5 : (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, w, J *ᵥ w]).det =
      -(s * (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, w, J' *ᵥ w]).det) := by
    rw [h4, det_time, det_time]
    simp
    ring
  obtain ⟨a, b, rfl⟩ := exists_eq_of_det_eq_zero h
    (le_antisymm (h5.trans_le (neg_nonpos.2 (mul_nonneg hs h3))) h1)
  rw [add_smul_mulVec_of_eq h h' hq he] at hN
  obtain ⟨h6, h7⟩ := eq_zero_of_smul_add_smul h (by simp) hN
  have h8 : a ^ 2 + (b ^ 2 + s * ((q * a - p * b) ^ 2 + b ^ 2) / q) = 0 := by
    have h9 : a ^ 2 + (b ^ 2 + s * ((q * a - p * b) ^ 2 + b ^ 2) / q) =
        a * (a * (1 + s * q) - b * (s * p)) -
          b * (a * (s * p) - b * (1 + s * ((1 + p ^ 2) / q))) := by
      field_simp
      ring
    rw [h9, h6, h7, mul_zero, mul_zero, sub_zero]
  have h9 : 0 ≤ s * ((q * a - p * b) ^ 2 + b ^ 2) / q := by positivity
  have h10 : a = 0 := by
    by_contra h
    have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg b]
  have h11 : b = 0 := by
    by_contra h
    have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg a]
  exact hw (by rw [h10, h11, zero_smul, zero_smul, add_zero])

/-- The structure between `J` and `J'` has the same plane. -/
theorem exists_structureBetween_mulVec (h : J * J = -1) (h' : J' * J' = -1) (hq : 0 < q)
    (he : J' *ᵥ e = p • e + q • J *ᵥ e) (hs : 0 ≤ s) (hN : (J + s • J').det ≠ 0) :
    ∃ p' q' : ℝ, 0 < q' ∧ structureBetween J J' s *ᵥ e = p' • e + q' • J *ᵥ e := by
  set k := (1 + s * q) * (1 + s * ((1 + p ^ 2) / q)) - (s * p) ^ 2 with hk
  have hk0 : 0 < k := by
    have h1 : k = 1 + s * q + s * ((1 + p ^ 2) / q) + s ^ 2 := by
      rw [hk]
      field_simp
      ring
    rw [h1]
    positivity
  have h1 : (J + s • J') *ᵥ ((-(s * p) / k) • e + (-(1 + s * q) / k) • J *ᵥ e) = e := by
    rw [add_smul_mulVec_of_eq h h' hq he]
    match_scalars
    · rw [mul_one, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_one_iff_eq hk0.ne', hk]
      ring
    · field_simp
      ring
  have h2 : (J + s • J')⁻¹ *ᵥ e = (-(s * p) / k) • e + (-(1 + s * q) / k) • J *ᵥ e := by
    conv_lhs => rw [← h1]
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hN), one_mulVec]
  refine ⟨(1 + s * q) / k * (s * p) - -(s * p) / k * (1 + s * ((1 + p ^ 2) / q)),
    ((1 + s * q) ^ 2 + (s * p) ^ 2) / k, by positivity, ?_⟩
  have h3 : J *ᵥ ((-(s * p) / k) • e + (-(1 + s * q) / k) • J *ᵥ e) =
      ((1 + s * q) / k) • e + (-(s * p) / k) • J *ᵥ e := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec_of_mul_self h]
    module
  rw [structureBetween, ← mulVec_mulVec, ← mulVec_mulVec, h2, h3, add_smul_mulVec_of_eq h h' hq he]
  module

/-- The determinant of four vectors, two of which are replaced by combinations. -/
theorem det_combination (e f x y : Fin 4 → ℝ) (a b c d : ℝ) :
    (Matrix.of ![a • e + b • f, c • e + d • f, x, y]).det =
      (a * d - b * c) * (Matrix.of ![e, f, x, y]).det := by
  rw [det_succ_row_zero, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  ring

/-- The determinants of the images of two vectors. -/
theorem det_image (h' : J' * J' = -1) (hq : 0 < q) (he : J' *ᵥ e = p • e + q • J *ᵥ e)
    (x y : Fin 4 → ℝ) : (Matrix.of ![e, J *ᵥ e, J' *ᵥ x, J' *ᵥ y]).det =
      J'.det * (Matrix.of ![e, J *ᵥ e, x, y]).det := by
  have h1 : (Matrix.of ![-p • e + -q • J *ᵥ e, ((1 + p ^ 2) / q) • e + p • J *ᵥ e, x, y]) * J'ᵀ =
      Matrix.of ![e, J *ᵥ e, J' *ᵥ x, J' *ᵥ y] := by
    have key (v : Fin 4 → ℝ) : v ᵥ* J'ᵀ = J' *ᵥ v := vecMul_transpose _ _
    have h2 := mulVec_mulVec_of_eq h' hq he
    have h3 : J' *ᵥ (-p • e + -q • J *ᵥ e) = e := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, he, h2]
      match_scalars
      · field_simp
        ring
      · ring
    have h4 : J' *ᵥ (((1 + p ^ 2) / q) • e + p • J *ᵥ e) = J *ᵥ e := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, he, h2]
      match_scalars
      · ring
      · field_simp
        ring
    ext μ ν
    fin_cases μ
    · exact congrFun ((key _).trans h3) ν
    · exact congrFun ((key _).trans h4) ν
    · exact congrFun (key _) ν
    · exact congrFun (key _) ν
  rw [← h1, det_mul, det_transpose, det_combination]
  field_simp
  ring

/-- The structure between `J` and `J'` induces the orientation. -/
theorem isPositive_structureBetween (h : J * J = -1) (h' : J' * J' = -1) (hp : IsPositive J)
    (hp' : IsPositive J') (hq : 0 < q)
    (he : J' *ᵥ Pi.single 0 1 = p • Pi.single 0 1 + q • J *ᵥ Pi.single 0 1) (hs : 0 ≤ s) :
    IsPositive (structureBetween J J' s) := by
  have hN := det_add_smul_ne_zero h h' hp hp' hq he hs
  have hu := isUnit_iff_ne_zero.2 hN
  intro w
  obtain ⟨p', q', hq', he'⟩ := exists_structureBetween_mulVec h h' hq he hs hN
  rw [det_time_of_eq he']
  refine mul_nonneg hq'.le ?_
  obtain ⟨y, rfl⟩ : ∃ y, (J + s • J') *ᵥ y = w :=
    ⟨(J + s • J')⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩
  have h1 : structureBetween J J' s *ᵥ (J + s • J') *ᵥ y = -y + s • J' *ᵥ J *ᵥ y := by
    rw [structureBetween, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
      ← mulVec_mulVec, add_mulVec, smul_mulVec, mulVec_mulVec_of_mul_self h]
  have hD (x : Fin 4 → ℝ) :
      0 ≤ (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, x, J' *ᵥ x]).det := by
    have h2 := hp' x
    rw [det_time_of_eq he] at h2
    exact nonneg_of_mul_nonneg_right h2 hq
  have h2 : (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, (J + s • J') *ᵥ y,
      -y + s • J' *ᵥ J *ᵥ y]).det =
        (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, y, J *ᵥ y]).det +
        s * (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, J *ᵥ y, J' *ᵥ J *ᵥ y]).det +
        s * (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, y, J' *ᵥ y]).det +
        s ^ 2 * (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, J' *ᵥ y, J' *ᵥ J *ᵥ y]).det := by
    rw [add_mulVec, smul_mulVec]
    simp only [det_time, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, det_image h' hq he]
  have h3 := hD y
  have h4 := hD (J *ᵥ y)
  have h5 := hp y
  have h6 := det_nonneg_of_mul_self h'
  positivity

end Pair

/-- The square of the structure between `J` and `J'`. -/
theorem structureBetween_mul_self (h : J * J = -1) {s : ℝ} (hN : (J + s • J').det ≠ 0) :
    structureBetween J J' s * structureBetween J J' s = -1 := by
  have hu := isUnit_iff_ne_zero.2 hN
  calc structureBetween J J' s * structureBetween J J' s
      = (J + s • J') * J * ((J + s • J')⁻¹ * (J + s • J')) * J * (J + s • J')⁻¹ := by
        simp only [structureBetween, Matrix.mul_assoc]
    _ = (J + s • J') * (J * J) * (J + s • J')⁻¹ := by
        rw [nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.mul_assoc (J + s • J') J J]
    _ = -1 := by rw [h, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, mul_nonsing_inv _ hu]

theorem structureBetween_zero (h : J * J = -1) : structureBetween J J' 0 = J := by
  have h1 : J * -J = 1 := by rw [Matrix.mul_neg, h, neg_neg]
  rw [structureBetween, zero_smul, add_zero, inv_eq_right_inv h1, Matrix.mul_assoc, h1,
    Matrix.mul_one]

theorem structureBetween_one (h : J * J = -1) (h' : J' * J' = -1) (hN : (J + J').det ≠ 0) :
    structureBetween J J' 1 = J' := by
  have h1 : (J + J') * J = J' * (J + J') := by
    rw [Matrix.add_mul, Matrix.mul_add, h, h', add_comm]
  rw [structureBetween, one_smul, h1, Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hN), Matrix.mul_one]

/-- The structure between `J` and `J'` preserves the subspaces that both preserve. -/
theorem structureBetween_mulVec_mem {T : Submodule ℝ (Fin 4 → ℝ)} (h : ∀ c ∈ T, J *ᵥ c ∈ T)
    (h' : ∀ c ∈ T, J' *ᵥ c ∈ T) {s : ℝ} (hN : (J + s • J').det ≠ 0) {c : Fin 4 → ℝ} (hc : c ∈ T) :
    structureBetween J J' s *ᵥ c ∈ T := by
  have hu := isUnit_iff_ne_zero.2 hN
  have h1 (c) (hc : c ∈ T) : (J + s • J').mulVecLin c ∈ T := by
    rw [mulVecLin_apply, add_mulVec, smul_mulVec]
    exact T.add_mem (h c hc) (T.smul_mem s (h' c hc))
  have h2 : Function.Surjective ((J + s • J').mulVecLin.restrict h1) :=
    LinearMap.injective_iff_surjective.1 fun x y hxy =>
      Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu)
        (congrArg Subtype.val hxy))
  obtain ⟨y, hy⟩ := h2 ⟨c, hc⟩
  obtain rfl : (J + s • J') *ᵥ y = c := congrArg Subtype.val hy
  rw [structureBetween, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
    ← mulVec_mulVec]
  exact h1 _ (h _ y.2)

/-- The value on `∂/∂t` of a structure whose field is a positive multiple of that of `J`. -/
theorem exists_mulVec_single_eq (h : ∃ q > 0, ∀ k : Fin 3, J' k.succ 0 = q * J k.succ 0) :
    ∃ p q : ℝ, 0 < q ∧
      J' *ᵥ Pi.single 0 1 = p • Pi.single 0 1 + q • J *ᵥ Pi.single 0 1 := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨J' 0 0 - q * J 0 0, q, hq, ?_⟩
  ext μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp
  · simp [h k]

section Fields

variable {S : Set (ℝ × ℍ[ℝ])} {F F' : Gram4}

/-- The structures between two fields of structures depend smoothly on the parameter and the
point. -/
theorem contDiffOn_structureBetween
    (hF : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => F p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0})
    (hF' : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => F' p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0})
    (hN : ∀ (s : ℝ) t x, ‖x‖ = 1 → (F t x + s ^ 2 • F' t x).det ≠ 0) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℍ[ℝ] => structureBetween (F r.2.1 (‖r.2.2‖⁻¹ • r.2.2))
      (F' r.2.1 (‖r.2.2‖⁻¹ • r.2.2)) (r.1 ^ 2) μ ν) {r | r.2.2 ≠ 0} := by
  have h1 (μ ν) : ContDiffOn ℝ ∞
      (fun r : ℝ × ℝ × ℍ[ℝ] => F r.2.1 (‖r.2.2‖⁻¹ • r.2.2) μ ν) {r | r.2.2 ≠ 0} :=
    (hF μ ν).comp contDiff_snd.contDiffOn fun r hr => hr
  have h2 (μ ν) : ContDiffOn ℝ ∞
      (fun r : ℝ × ℝ × ℍ[ℝ] => F' r.2.1 (‖r.2.2‖⁻¹ • r.2.2) μ ν) {r | r.2.2 ≠ 0} :=
    (hF' μ ν).comp contDiff_snd.contDiffOn fun r hr => hr
  have h3 (μ ν) : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℍ[ℝ] => (F r.2.1 (‖r.2.2‖⁻¹ • r.2.2) +
      r.1 ^ 2 • F' r.2.1 (‖r.2.2‖⁻¹ • r.2.2)) μ ν) {r | r.2.2 ≠ 0} :=
    (h1 μ ν).add ((contDiff_fst.pow 2).contDiffOn.smul (h2 μ ν))
  have h4 := Published3.Riemannian.contDiffOn_matrix_inv h3
    fun r hr => hN r.1 r.2.1 _ (norm_smul_inv_norm hr)
  simp only [structureBetween, mul_apply]
  exact ContDiffOn.sum fun ρ _ => (ContDiffOn.sum fun σ _ => (h3 μ σ).mul (h1 σ ρ)).mul (h4 ρ ν)

/-- The structures between two almost complex structures on a pair whose fields are positive
multiples of each other are almost complex structures on the pair. -/
theorem IsAlmostComplex.structureBetween (hF : IsAlmostComplex S F) (hF' : IsAlmostComplex S F')
    (h : ∀ t x, ‖x‖ = 1 → ∃ q > 0, ∀ k : Fin 3, F' t x k.succ 0 = q * F t x k.succ 0) (s : ℝ) :
    IsAlmostComplex S fun t x => SingularInstanton.structureBetween (F t x) (F' t x) (s ^ 2) := by
  have hN (s : ℝ) (t x) (hx : ‖x‖ = 1) : (F t x + s ^ 2 • F' t x).det ≠ 0 := by
    obtain ⟨p, q, hq, he⟩ := exists_mulVec_single_eq (h t x hx)
    exact det_add_smul_ne_zero (hF.mul_self t x hx) (hF'.mul_self t x hx) (hF.isPositive t x hx)
      (hF'.isPositive t x hx) hq he (sq_nonneg s)
  refine ⟨hF.isSurface, fun μ ν => ?_, fun t x hx => ?_, fun t x hx => ?_,
    fun U ζ hζ p hp c hc => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (s, p)) {p | p.2 ≠ 0} :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have h2 := (contDiffOn_structureBetween hF.contDiffOn hF'.contDiffOn hN μ ν).comp h1
      fun p hp => hp
    simpa only [Function.comp_def] using h2
  · exact structureBetween_mul_self (hF.mul_self t x hx) (hN s t x hx)
  · obtain ⟨p, q, hq, he⟩ := exists_mulVec_single_eq (h t x hx)
    exact isPositive_structureBetween (hF.mul_self t x hx) (hF'.mul_self t x hx)
      (hF.isPositive t x hx) (hF'.isPositive t x hx) hq he (sq_nonneg s)
  · let L : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
      { toFun := surfaceDeriv ζ p
        map_add' := surfaceDeriv_add_right ζ p
        map_smul' := surfaceDeriv_smul_right ζ p }
    exact structureBetween_mulVec_mem (T := LinearMap.ker L) (hF.tangent U ζ hζ p hp)
      (hF'.tangent U ζ hζ p hp) (hN s _ _ (hF.isSurface.1 p hp.1)) hc

end Fields

/-- **Translation invariant almost complex structures are determined up to homotopy by their vector
field.**  Let `j` and `j'` be almost complex structures on `(ℝ × S³, S)` that are invariant under
translations and belong to the field `J`.  They are joined by a smooth family of such structures. -/
theorem AlmostComplexStructure.exists_homotopy {n : ℕ} {S : Set (ℝ × ℍ[ℝ])}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {J : TangentField K}
    (j j' : AlmostComplexStructure S J J)
    (hj : ∀ t x, ‖x‖ = 1 → j.toFun t x = j.toFun 0 x)
    (hj' : ∀ t x, ‖x‖ = 1 → j'.toFun t x = j'.toFun 0 x) :
    ∃ H : ℝ → AlmostComplexStructure S J J,
      (∀ s t x, ‖x‖ = 1 → (H s).toFun t x = (H s).toFun 0 x) ∧
      (∀ μ ν, ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℍ[ℝ] =>
        (H r.1).toFun r.2.1 (‖r.2.2‖⁻¹ • r.2.2) μ ν) {r | r.2.2 ≠ 0}) ∧
      ∀ t x, ‖x‖ = 1 → (H 0).toFun t x = j.toFun t x ∧ (H 1).toFun t x = j'.toFun t x := by
  have h (t x) (hx : ‖x‖ = 1) : ∃ q > 0, ∀ k : Fin 3,
      j'.toFun t x k.succ 0 = q * j.toFun t x k.succ 0 := by
    obtain ⟨r, hr, h1⟩ := j.field₁ x hx
    obtain ⟨r', hr', h2⟩ := j'.field₁ x hx
    refine ⟨r' / r, by positivity, fun k => ?_⟩
    rw [hj t x hx, hj' t x hx, h1, h2]
    field_simp
  have hN (s : ℝ) (t x) (hx : ‖x‖ = 1) : (j.toFun t x + s ^ 2 • j'.toFun t x).det ≠ 0 := by
    obtain ⟨p, q, hq, he⟩ := exists_mulVec_single_eq (h t x hx)
    exact det_add_smul_ne_zero (j.isAlmostComplex.mul_self t x hx)
      (j'.isAlmostComplex.mul_self t x hx) (j.isAlmostComplex.isPositive t x hx)
      (j'.isAlmostComplex.isPositive t x hx) hq he (sq_nonneg s)
  have hf (s : ℝ) (t x) (hx : ‖x‖ = 1) : ∃ r > 0, ∀ k : Fin 3,
      structureBetween (j.toFun t x) (j'.toFun t x) (s ^ 2) k.succ 0 = r * J.toFun k x := by
    obtain ⟨p, q, hq, he⟩ := exists_mulVec_single_eq (h t x hx)
    obtain ⟨p', q', hq', he'⟩ := exists_structureBetween_mulVec (j.isAlmostComplex.mul_self t x hx)
      (j'.isAlmostComplex.mul_self t x hx) hq he (sq_nonneg s) (hN s t x hx)
    obtain ⟨r, hr, h1⟩ := j.field₁ x hx
    refine ⟨q' * r, by positivity, fun k => ?_⟩
    have h2 := congrFun he' k.succ
    simp only [mulVec_single_one, col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [h2, hj t x hx, h1]
    simp [mul_assoc]
  have hi (s : ℝ) (t t' x) (hx : ‖x‖ = 1) :
      structureBetween (j.toFun t x) (j'.toFun t x) (s ^ 2) =
        structureBetween (j.toFun t' x) (j'.toFun t' x) (s ^ 2) := by
    rw [hj t x hx, hj' t x hx, hj t' x hx, hj' t' x hx]
  refine ⟨fun s =>
    { toFun := fun t x => structureBetween (j.toFun t x) (j'.toFun t x) (s ^ 2)
      surface_ends := j.surface_ends
      isAlmostComplex := j.isAlmostComplex.structureBetween j'.isAlmostComplex h s
      invariant := ⟨fun t _ x hx => hi s t 0 x hx, fun t _ x hx => hi s t 1 x hx⟩
      field₁ := hf s 0
      field₀ := hf s 1 }, fun s t x hx => hi s t 0 x hx,
    contDiffOn_structureBetween j.isAlmostComplex.contDiffOn j'.isAlmostComplex.contDiffOn hN,
    fun t x hx => ⟨?_, ?_⟩⟩
  · simpa using structureBetween_zero (j.isAlmostComplex.mul_self t x hx)
  · have h1 := hN 1 t x hx
    rw [one_pow, one_smul] at h1
    simpa using structureBetween_one (j.isAlmostComplex.mul_self t x hx)
      (j'.isAlmostComplex.mul_self t x hx) h1

end SingularInstanton

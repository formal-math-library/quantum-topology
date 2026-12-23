import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Images
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Motion

/-!
# The bent sphere

At the end of the motion the first diagonal entry runs through the upper half of the unit circle.

## Main definitions and results

* `FurtherNotions.AbouzaidSmith.Sphere.bentSphere`: the end of the motion.
* `FurtherNotions.AbouzaidSmith.Sphere.mem_bentSphere_iff`: its points.
* `FurtherNotions.AbouzaidSmith.Sphere.im_eq_zero_of_mem_tangent_round`,
  `FurtherNotions.AbouzaidSmith.Sphere.im_eq_zero_of_mem_tangent_bent`: two functions of the tangent
  vectors of both spheres are real.
-/

open Set EmbeddedKahler SymplecticKhovanov KhovanovStudies.SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

/-- The sphere at the end of the motion. -/
abbrev bentSphere : Set (Slice 1) := motion 1 '' roundSphere

/-- Numbers of the same modulus whose product is a square of a real number. -/
theorem eq_conj_of_mul {p q : ℂ} (h : ‖p‖ = ‖q‖) {c : ℝ} (hc : 0 ≤ c) (hpq : p * q = c) :
    q = conj p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [norm_zero, eq_comm, norm_eq_zero] at h
    rw [h, map_zero]
  · refine mul_left_cancel₀ hp ?_
    have h1 := congrArg norm hpq
    rw [norm_mul, ← h, Complex.norm_real, Real.norm_of_nonneg hc] at h1
    rw [hpq, ← h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]

/-- The points of the sphere of Hermitian matrices. -/
theorem mem_roundSphere_iff {Q : Slice 1} : Q ∈ roundSphere ↔
    ((entries Q).2.2 ^ 2 + (entries Q).1 * (entries Q).2.1 = 1 ∧
      ‖(entries Q).1‖ = ‖(entries Q).2.1‖) ∧ (entries Q).2.2.im = 0 ∧ ‖(entries Q).2.2‖ ≤ 1 := by
  rw [mem_sphere_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h3, by rw [h1, Complex.norm_conj]⟩, h2, ?_⟩
    rw [h1, Complex.mul_conj] at h3
    have h4 := congrArg Complex.re h3
    have h5 := Complex.normSq_nonneg (entries Q).1
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, sq, Complex.mul_re, h2, Complex.ofReal_re, Complex.one_re] at h4 ⊢
    linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have h5 : (entries Q).2.2 = ((entries Q).2.2.re : ℂ) := Complex.ext rfl h3
    rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one] at h4
    refine ⟨⟨eq_conj_of_mul (c := 1 - (entries Q).2.2.re ^ 2) h2 (by linarith [sq (entries Q).2.2.re])
      ?_, h3⟩, h1⟩
    rw [h5] at h1
    push_cast
    linear_combination h1

/-- The points of the bent sphere. -/
theorem mem_bentSphere_iff {Q : Slice 1} : Q ∈ bentSphere ↔
    ((entries Q).2.2 ^ 2 + (entries Q).1 * (entries Q).2.1 = 1 ∧
      ‖(entries Q).1‖ = ‖(entries Q).2.1‖) ∧ ‖(entries Q).2.2‖ = 1 ∧ 0 ≤ (entries Q).2.2.im := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_roundSphere_iff.1 hP
    rw [entries_motion]
    have h5 := arcPoint_sq_add 1 (entries P).2.2.re
    have h6 := ofReal_re hP
    set z := (entries P).2.2.re
    have h7 : z ^ 2 ≤ 1 := by
      rw [← h6, Complex.norm_real] at h4
      exact (sq_le_one_iff_abs_le_one z).2 h4
    have h8 : arcPoint 1 z = ⟨2 * z / (1 + z ^ 2), (1 - z ^ 2) / (1 + z ^ 2)⟩ := by
      have h9 : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
      rw [arcPoint, div_eq_iff (one_add_ne_zero 1 z)]
      refine Complex.ext ?_ ?_ <;> simp <;> field_simp <;> ring
    refine ⟨⟨?_, by simp [h2]⟩, ?_, ?_⟩
    · rw [← h6] at h1
      linear_combination h5 + stretch 1 z ^ 2 * h1
    · rw [h8, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_mk]
      field_simp
      ring
    · rw [h8]
      exact div_nonneg (by linarith) (by positivity)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨⟨x, y, a, b⟩, rfl⟩ := entries.symm.surjective Q
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h1 h2 h3 h4
    have h5 : a ^ 2 + b ^ 2 = 1 := by
      have h6 := congrArg (· ^ 2) h3
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_mk] at h6
      linarith
    have h6 : 0 < 1 + b := by linarith
    set z : ℝ := a / (1 + b) with hz
    have hz1 : arcPoint 1 z = ⟨a, b⟩ := by
      have h7 : z * (1 + b) = a := div_mul_cancel₀ a h6.ne'
      have h8 : a * z = 1 - b := by
        rw [hz]
        field_simp
        linear_combination h5
      rw [arcPoint, div_eq_iff (one_add_ne_zero 1 z)]
      refine Complex.ext ?_ ?_ <;> simp
      · linear_combination h7
      · linear_combination -h8
    have hz2 : z ^ 2 ≤ 1 := by
      rw [hz, div_pow, div_le_one (by positivity)]
      nlinarith
    have h7 := stretch_ne_zero 1 z
    have h8 := arcPoint_sq_add 1 z
    rw [hz1] at h8
    refine ⟨entries.symm (x / stretch 1 z, y / stretch 1 z, z), mem_roundSphere_iff.2 ?_, ?_⟩
    · simp only [ContinuousLinearEquiv.apply_symm_apply, Complex.ofReal_im, norm_div, h2,
        Complex.norm_real, Real.norm_eq_abs, true_and, and_true]
      refine ⟨?_, (sq_le_one_iff_abs_le_one z).1 hz2⟩
      field_simp
      linear_combination h1 - h8
    · refine entries.injective ?_
      simp [entries_motion, hz1, mul_div_cancel₀ _ h7]

/-- Two functions of the tangent vectors of the sphere of Hermitian matrices are real. -/
theorem im_eq_zero_of_mem_tangent_round {Q v : Slice 1} (hQ : Q ∈ roundSphere)
    (hv : v ∈ tangent roundSphere Q) :
    ((entries v).2.2 / ((entries Q).1 * (entries Q).2.1)).im = 0 ∧
      (Complex.I * ((entries v).1 / (entries Q).1 - (entries v).2.1 / (entries Q).2.1)).im = 0 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := (mem_tangent_sphere_iff hQ).1 hv
  obtain ⟨⟨h3, -⟩, -⟩ := mem_sphere_iff.1 hQ
  rw [h1, h3, ← map_div₀ (starRingEnd ℂ), Complex.mul_conj, Complex.div_ofReal_im, h2, zero_div,
    Complex.I_mul_im, Complex.sub_re, Complex.conj_re, sub_self]
  exact ⟨rfl, rfl⟩

variable (hM : IsExactPath (2 * 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ)) roundSphere
  motion)
include hM

/-- The tangent vectors of the bent sphere. -/
theorem tangent_bentSphere {Q : Slice 1} (hQ : Q ∈ roundSphere) :
    tangent bentSphere (motion 1 Q) =
      (tangent roundSphere Q).map (fderiv ℝ (motion 1) Q : Slice 1 →ₗ[ℝ] Slice 1) :=
  (isSubmanifold_image hM.isCompact hM.isSubmanifold (contDiff_motion.comp (contDiff_prodMk_right 1))
    (hM.injOn 1 (right_mem_Icc.2 zero_le_one)) (hM.injective_fderiv 1 (right_mem_Icc.2 zero_le_one))).2
      Q hQ

/-- The same two functions of the tangent vectors of the bent sphere are real. -/
theorem im_eq_zero_of_mem_tangent_bent {Q v : Slice 1} (hQ : Q ∈ bentSphere)
    (hv : v ∈ tangent bentSphere Q) :
    ((entries v).2.2 / ((entries Q).1 * (entries Q).2.1)).im = 0 ∧
      (Complex.I * ((entries v).1 / (entries Q).1 - (entries v).2.1 / (entries Q).2.1)).im = 0 := by
  obtain ⟨P, hP, rfl⟩ := hQ
  rw [tangent_bentSphere hM hP] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have key := im_eq_zero_of_mem_tangent_round hP hw
  obtain ⟨⟨h1, h2⟩, -⟩ := (mem_tangent_sphere_iff hP).1 hw
  have h3 : ((entries w).2.2.re : ℂ) = (entries w).2.2 := Complex.ext rfl h2.symm
  have h4 := stretch_ne_zero 1 (entries P).2.2.re
  have h5 := entries_fderiv_motion 1 P w
  have h6 := entries_motion 1 P
  set b : ℂ := -(√(1 + 1 ^ 2) * (1 : ℝ) * Complex.I) /
    (1 + (1 : ℝ) * (entries P).2.2.re * Complex.I) ^ 2
  set c : ℂ := (1 + (1 : ℝ) ^ 2) / (1 + (1 : ℝ) * (entries P).2.2.re * Complex.I) ^ 2 with hc
  have h7 : stretch 1 (entries P).2.2.re ^ 2 = c := by rw [stretch, div_pow, sqrt_sq]
  set a := stretch 1 (entries P).2.2.re
  have h8 (p q : ℂ) : (a * p + (entries w).2.2.re * b * q) / (a * q) =
      p / q + if q = 0 then 0 else (entries w).2.2.re * b / a := by
    split_ifs with hq
    · simp [hq]
    · field_simp
  have h9 : (entries P).1 = 0 ↔ (entries P).2.1 = 0 := by
    rw [← norm_eq_zero, (mem_roundSphere_iff.1 hP).1.2, norm_eq_zero]
  simp only [ContinuousLinearMap.coe_coe, h5, h6, h8, h9, add_sub_add_right_eq_sub]
  refine ⟨?_, key.2⟩
  rw [mul_mul_mul_comm, ← sq, h7, h3, mul_comm c, mul_div_mul_right _ _ (h7 ▸ pow_ne_zero 2 h4)]
  exact key.1

end FurtherNotions.AbouzaidSmith.Sphere

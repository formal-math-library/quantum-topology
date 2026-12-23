/-
The boundary geodesics of a compact hyperbolic surface are closed.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.GeodesicBoundary.Ends

/-!
# Closed boundary geodesics

The geodesic of a removed half disc is the axis of a deck transformation.  Otherwise infinitely many
disjoint translates of the half disc would come near to one point, but three do not.

## Main statement

* `GarsideBaxter.HigherTeichmuller.IsGeodesicUniformization.exists_mem_diagonal`
-/

open Filter Function Set Topology Matrix Teichmuller
open scoped MatrixGroups UpperHalfPlane

namespace GarsideBaxter.HigherTeichmuller

/-- Three disjoint half discs do not come near to one point, by their quadratic forms. -/
theorem false_of_three {a b c : Fin 3 → ℝ} (h1 : ∀ k, b k ^ 2 - 4 * (a k * c k) = 1)
    (h2 : ∀ j k, j < k → b j * b k - 2 * (a j * c k + c j * a k) ≤ -1)
    (h3 : ∀ k, |a k + c k| ≤ 1 / 3) : False := by
  have h4 : (a 0 + c 0 + (a 1 + c 1) + (a 2 + c 2)) ^ 2 ≤ 1 := by
    refine (sq_le_one_iff_abs_le_one _).2 (((abs_add_three _ _ _).trans (add_le_add_three (h3 0)
      (h3 1) (h3 2))).trans_eq (by norm_num))
  linarith [h1 0, h1 1, h1 2, h2 0 1 (by decide), h2 0 2 (by decide), h2 1 2 (by decide),
    sq_nonneg (b 0 + b 1 + b 2), sq_nonneg (a 0 + a 1 + a 2 - (c 0 + c 1 + c 2))]

/-- A quadratic function without linear term that is not positive on the positive numbers. -/
theorem nonpos_of_forall_pos {A B : ℝ} (h : ∀ y : ℝ, 0 < y → A * y ^ 2 + B ≤ 0) :
    A ≤ 0 ∧ B ≤ 0 := by
  have key : ∀ t : ℝ, 0 < t → A * t + B ≤ 0 := fun t ht => by
    simpa [Real.sq_sqrt ht.le] using h _ (Real.sqrt_pos.2 ht)
  refine ⟨?_, ?_⟩
  · by_contra! hA
    have := key ((|B| + 1) / A) (by positivity)
    rw [mul_div_cancel₀ _ hA.ne'] at this
    linarith [neg_abs_le B]
  · by_contra! hB
    have hA : 0 < |A| + 1 := by positivity
    have := key (B / (|A| + 1)) (by positivity)
    rw [mul_div_assoc', div_add' _ _ _ hA.ne', div_le_iff₀ hA] at this
    nlinarith [neg_abs_le A]

variable {Δ : Subgroup SL(2, ℝ)} {ι S : Type*} [TopologicalSpace S] {P : ι → SL(2, ℝ)}
  {p : withoutHalfDiscs P → S}

/-- **The boundary geodesics are closed.**  Some deck transformation moves the points of the
geodesic of a removed half disc along the geodesic. -/
theorem IsGeodesicUniformization.exists_mem_diagonal [CompactSpace S]
    (hp : IsGeodesicUniformization P Δ p) (i : ι) :
    ∃ g ∈ Δ, ((P i)⁻¹ * g * P i) 0 1 = 0 ∧ ((P i)⁻¹ * g * P i) 1 0 = 0 ∧
      1 < ((P i)⁻¹ * g * P i) 0 0 ^ 2 := by
  let u : ℕ → ℍ := fun n => ⟨⟨0, 2 ^ n⟩, by positivity⟩
  obtain ⟨w, hw⟩ := hp.exists_cluster (z := fun n => P i • u n)
    fun n => hp.smul_mem_of_re_eq_zero i rfl
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop
    (hw (Real.log (4 / 3)) (Real.log_pos (by norm_num)))
  choose M hM hd using h
  obtain ⟨W, hW⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I (w : ℍ)
  have hno : ∀ g ∈ Δ, ((P i)⁻¹ * g * P i) 0 0 * ((P i)⁻¹ * g * P i) 1 0 ≤ 0 ∧
      ((P i)⁻¹ * g * P i) 0 1 * ((P i)⁻¹ * g * P i) 1 1 ≤ 0 := fun g hg => by
    refine nonpos_of_forall_pos fun y hy => ?_
    have h1 := mem_withoutHalfDiscs.1 (hp.smul_mem g hg _
      (hp.smul_mem_of_re_eq_zero i (z := ⟨⟨0, y⟩, hy⟩) rfl)) i
    rw [← mul_smul, ← mul_smul, re_smul_nonpos_iff] at h1
    simpa [Complex.normSq_apply, pow_two, mul_assoc] using h1
  by_contra! hcon
  let N : Fin 3 → SL(2, ℝ) := fun k => W⁻¹ * M k * P i
  have hN : ∀ j k, (N j)⁻¹ * N k = (P i)⁻¹ * ((M j)⁻¹ * M k) * P i := fun j k => by
    simp only [N]
    group
  have hpair : ∀ j k : Fin 3, j < k → ((N j)⁻¹ * N k) 0 0 * ((N j)⁻¹ * N k) 1 1 +
      ((N j)⁻¹ * N k) 0 1 * ((N j)⁻¹ * N k) 1 0 ≤ 0 := fun j k hjk => by
    rw [hN]
    refine (diagonal_or_nonpos hno (mul_mem (inv_mem (hM j)) (hM k))).resolve_left
      fun ⟨h01, h10⟩ => ?_
    have h1 := hcon _ (mul_mem (inv_mem (hM j)) (hM k)) h01 h10
    have h2 := hcon _ (inv_mem (mul_mem (inv_mem (hM j)) (hM k)))
    rw [show (P i)⁻¹ * ((M j)⁻¹ * M k)⁻¹ * P i = ((P i)⁻¹ * ((M j)⁻¹ * M k) * P i)⁻¹ by group] at h2
    obtain ⟨T, hT⟩ : ∃ T, T = (P i)⁻¹ * ((M j)⁻¹ * M k) * P i := ⟨_, rfl⟩
    rw [← hT] at h01 h10 h1 h2
    simp [Matrix.adjugate_fin_two, h01, h10] at h2
    have hdet := sl2_det T
    rw [h01, zero_mul, sub_zero] at hdet
    have h00 : T 0 0 ^ 2 = 1 := by
      have := mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).2 h2) (sq_nonneg (T 0 0))
      rw [← mul_pow, hdet] at this
      linarith
    have hu : T • u (φ k) = u (φ k) := UpperHalfPlane.ext (by
      rw [smul_coe_of_lower_left_eq_zero h10, h00, h01]
      simp)
    have hd' : dist (u (φ k)) (u (φ j)) ≤ 2 * Real.log (4 / 3) := by
      have h3 : M j • P i • T • u (φ k) = M k • P i • u (φ k) := by
        rw [hT]
        simp only [← mul_smul]
        congr 1
        group
      rw [hu] at h3
      rw [← dist_smul (P i), ← dist_smul (M j), h3]
      linarith [dist_triangle_right (M k • P i • u (φ k)) (M j • P i • u (φ j)) w, hd k, hd j]
    have h4 := (UpperHalfPlane.im_le_im_mul_exp_dist (u (φ k)) (u (φ j))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hd') (u (φ j)).im_pos.le)
    rw [mul_comm 2, Real.exp_mul, Real.exp_log (by norm_num)] at h4
    have h5 : (2 : ℝ) ^ (φ j + 1) ≤ 2 ^ φ k := pow_le_pow_right₀ one_le_two (hφ hjk)
    have h6 : (2 : ℝ) ^ φ k ≤ 2 ^ φ j * _ := h4
    rw [pow_succ] at h5
    norm_num at h6
    linarith [pow_pos (two_pos : (0 : ℝ) < 2) (φ j)]
  refine false_of_three (a := fun k => -(N k 1 1 * N k 1 0)) (c := fun k => -(N k 0 1 * N k 0 0))
    (b := fun k => N k 1 1 * N k 0 0 + N k 0 1 * N k 1 0) (fun k => ?_) (fun j k hjk => ?_)
    fun k => ?_
  · have := sl2_det (N k)
    linear_combination (N k 0 0 * N k 1 1 - N k 0 1 * N k 1 0 + 1) * this
  · have h1 := hpair j k hjk
    have h2 := hno _ (mul_mem (inv_mem (hM j)) (hM k))
    rw [← hN] at h2
    have hdet := sl2_det ((N j)⁻¹ * N k)
    have h3 := mul_nonneg_of_nonpos_of_nonpos h2.1 h2.2
    have h4 : ((N j)⁻¹ * N k) 0 0 * ((N j)⁻¹ * N k) 1 1 +
      ((N j)⁻¹ * N k) 0 1 * ((N j)⁻¹ * N k) 1 0 ≤ -1 := by nlinarith
    refine h4.trans' (le_of_eq ?_)
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    ring
  · have h1 := SurfaceSubgroups.re_div_im_smul (N k)⁻¹ UpperHalfPlane.I
    simp [Matrix.adjugate_fin_two] at h1
    have h2 : dist (u (φ k)) ((N k)⁻¹ • UpperHalfPlane.I) ≤ Real.log (4 / 3) := by
      rw [← dist_smul (N k), smul_inv_smul, ← dist_smul W, hW]
      refine (le_of_eq ?_).trans (hd k).le
      simp only [N, ← mul_smul]
      congr 2
      group
    set ζ := (N k)⁻¹ • UpperHalfPlane.I
    rw [← h1, abs_div, abs_of_pos ζ.im_pos, div_le_iff₀' ζ.im_pos]
    have h3 := (Complex.abs_re_le_norm ((u (φ k) : ℂ) - ζ)).trans_eq (dist_eq_norm _ _).symm
    have h4 := (UpperHalfPlane.dist_coe_le (u (φ k)) ζ).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.2 h2) 1) ζ.im_pos.le)
    rw [Real.exp_log (by norm_num)] at h4
    simp [u] at h3
    linarith

end GarsideBaxter.HigherTeichmuller

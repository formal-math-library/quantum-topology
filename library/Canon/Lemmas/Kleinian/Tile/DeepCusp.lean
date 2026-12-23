/-
A translation of a disc containing large round discs is no accidental parabolic.
-/
import Canon.Lemmas.Kleinian.Tile.ParabolicFibre
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Translations preserving a disc with deep points

Let `φ` be a univalent map of the upper half-plane which carries an automorphism `f` of the
half-plane to a translation.  If the image contains round discs of every radius, for instance a
half-plane, then `f` is not hyperbolic: a translation hardly moves the centre of a large disc,
while a hyperbolic automorphism moves every point by at least its translation length.  This is
the case at the cusp of a component between two tangent circles or along a punctured face.

## Main results

* `Kleinian.Tile.sq_trace_sub_four_mul_le`: a lower bound for the displacement.
* `Kleinian.Tile.sq_trace_le_four_of_deep`: no deep points for an accidental parabolic.
* `Kleinian.Tile.sq_trace_le_four_of_halfPlane_subset`: the case of a half-plane.
-/

open Complex Filter Metric Set Topology
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace Kleinian.Tile

/-- An automorphism of the half-plane moves a point by at least what its trace says. -/
theorem sq_trace_sub_four_mul_le (f : SL(2, ℝ)) (z : ℍ) :
    ((f 0 0 + f 1 1) ^ 2 - 4) * (z.im * (f • z).im) ≤ ‖((f • z : ℍ) : ℂ) - z‖ ^ 2 := by
  have hdet : f 0 0 * f 1 1 - f 0 1 * f 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact f.2
  set den : ℂ := (f 1 0 : ℂ) * z + f 1 1
  have hden : den ≠ 0 := by
    simpa [den, denom] using UpperHalfPlane.denom_ne_zero (f : GL (Fin 2) ℝ) z
  have hcoe : ((f • z : ℍ) : ℂ) = ((f 0 0 : ℂ) * z + f 0 1) / den := by
    rw [coe_specialLinearGroup_apply]
    simp [den]
  have him : (f • z).im * normSq den = z.im := by
    rw [← coe_im, hcoe, Complex.div_im, sub_mul, div_mul_cancel₀ _ (normSq_pos.2 hden).ne',
      div_mul_cancel₀ _ (normSq_pos.2 hden).ne']
    simp [den]
    linear_combination z.im * hdet
  have hdiff : (((f • z : ℍ) : ℂ) - z) * den =
      -((f 1 0 : ℂ) * z ^ 2 + ((f 1 1 : ℂ) - f 0 0) * z - f 0 1) := by
    rw [hcoe, sub_mul, div_mul_cancel₀ _ hden]
    ring
  refine le_of_mul_le_mul_right ?_ (normSq_pos.2 hden)
  rw [Complex.sq_norm, ← normSq_mul, hdiff, normSq_neg,
    show ((f 0 0 + f 1 1) ^ 2 - 4) * (z.im * (f • z).im) * normSq den =
      ((f 0 0 + f 1 1) ^ 2 - 4) * z.im ^ 2 by
        linear_combination ((f 0 0 + f 1 1) ^ 2 - 4) * z.im * him]
  have key : normSq ((f 1 0 : ℂ) * (z : ℂ) ^ 2 + ((f 1 1 : ℂ) - f 0 0) * z - f 0 1) =
      ((f 0 0 + f 1 1) ^ 2 - 4) * z.im ^ 2 +
        (f 1 0 * z.re ^ 2 + (f 1 1 - f 0 0) * z.re - f 0 1 + f 1 0 * z.im ^ 2) ^ 2 := by
    simp [normSq_apply, pow_two]
    linear_combination -4 * z.im ^ 2 * hdet
  rw [key]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {φ : ℂ → ℂ} {τ : ℂ} {f : SL(2, ℝ)}

/-- **No deep points.**  If a univalent map of the half-plane carries `f` to a translation and its
image contains round discs of every radius, then `f` is not hyperbolic. -/
theorem sq_trace_le_four_of_deep (hφ : DifferentiableOn ℂ φ {z | 0 < z.im})
    (hinj : InjOn φ {z | 0 < z.im}) (hfφ : ∀ z : ℍ, φ ((f • z : ℍ) : ℂ) = φ z + τ)
    (hdeep : ∀ R : ℝ, ∃ z : ℂ, 0 < z.im ∧ ball (φ z) R ⊆ φ '' {z | 0 < z.im}) :
    (f 0 0 + f 1 1) ^ 2 ≤ 4 := by
  by_contra h
  set s := (f 0 0 + f 1 1) ^ 2 - 4 with hs'
  have hs : 0 < s := by linarith
  set R := (‖τ‖ + 1) * (1 + 4 / s)
  obtain ⟨z₀, hz₀, hball⟩ := hdeep R
  set z : ℍ := ⟨z₀, hz₀⟩
  set w : ℍ := f • z
  have h4 : 0 ≤ 4 / s := by positivity
  have hτR : ‖τ‖ < R := by nlinarith [norm_nonneg τ]
  have hd : ‖φ w - φ z‖ = ‖τ‖ := by rw [hfφ, add_sub_cancel_left]
  have h1 := norm_sub_le_of_ball_subset hφ hinj z.im_pos w.im_pos hball (by rwa [hd])
  rw [hd] at h1
  have h2 : ‖(w : ℂ) - z‖ ^ 2 * R ^ 2 ≤ ‖τ‖ ^ 2 * ‖(w : ℂ) - conj (z : ℂ)‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (by linarith [norm_nonneg τ])) h1 2
  have h3 : ‖(w : ℂ) - conj (z : ℂ)‖ ^ 2 = ‖(w : ℂ) - z‖ ^ 2 + 4 * (z.im * w.im) := by
    simp [Complex.sq_norm, normSq_apply]
    ring
  have h5 : s * (z.im * w.im) ≤ ‖(w : ℂ) - z‖ ^ 2 := sq_trace_sub_four_mul_le f z
  have hy : 0 < z.im * w.im := mul_pos z.im_pos w.im_pos
  have hR : ‖τ‖ ^ 2 * (1 + 4 / s) < R ^ 2 := by
    simp only [R, mul_pow]
    calc ‖τ‖ ^ 2 * (1 + 4 / s) < (‖τ‖ + 1) ^ 2 * (1 + 4 / s) :=
          mul_lt_mul_of_pos_right (by nlinarith [norm_nonneg τ]) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h6 : ‖τ‖ ^ 2 * (s + 4) < s * R ^ 2 := by
    calc ‖τ‖ ^ 2 * (s + 4) = s * (‖τ‖ ^ 2 * (1 + 4 / s)) := by field_simp
      _ < s * R ^ 2 := mul_lt_mul_of_pos_left hR hs
  rw [h3] at h2
  have h7 : 0 ≤ R ^ 2 - ‖τ‖ ^ 2 := by nlinarith [norm_nonneg τ]
  nlinarith [mul_lt_mul_of_pos_left h6 hy, mul_le_mul_of_nonneg_right h5 h7]

/-- **A half-plane in the image.**  If a univalent map of the half-plane carries `f` to a
translation and its image contains a half-plane, then `f` is not hyperbolic. -/
theorem sq_trace_le_four_of_halfPlane_subset (hφ : DifferentiableOn ℂ φ {z | 0 < z.im})
    (hinj : InjOn φ {z | 0 < z.im}) (hfφ : ∀ z : ℍ, φ ((f • z : ℍ) : ℂ) = φ z + τ) {a : ℂ}
    {r : ℝ} (ha : a ≠ 0) (hsub : {u : ℂ | r < (u * conj a).re} ⊆ φ '' {z | 0 < z.im}) :
    (f 0 0 + f 1 1) ^ 2 ≤ 4 := by
  refine sq_trace_le_four_of_deep hφ hinj hfφ fun R => ?_
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  set s := (|r| + |R| * ‖a‖ + 1) / ‖a‖ ^ 2
  have hball : ball ((s : ℂ) * a) R ⊆ φ '' {z | 0 < z.im} := fun v hv => hsub <| by
    rw [mem_ball, dist_eq_norm] at hv
    have h1 : |((v - s * a) * conj a).re| ≤ R * ‖a‖ :=
      (abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]; gcongr)
    have h2 : ((s : ℂ) * a * conj a).re = |r| + |R| * ‖a‖ + 1 := by
      rw [mul_assoc, mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ofReal_re,
        div_mul_cancel₀ _ (by positivity)]
    rw [sub_mul, Complex.sub_re, h2, abs_le] at h1
    have h3 : R * ‖a‖ ≤ |R| * ‖a‖ := by gcongr; exact le_abs_self R
    show r < (v * conj a).re
    linarith [h1.1, le_abs_self r]
  obtain ⟨z, hz, hzs⟩ := hsub (show r < ((s : ℂ) * a * conj a).re by
    rw [mul_assoc, mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ofReal_re,
      div_mul_cancel₀ _ (by positivity)]
    linarith [le_abs_self r, mul_nonneg (abs_nonneg R) hna.le])
  exact ⟨z, hz, hzs ▸ hball⟩

end Kleinian.Tile

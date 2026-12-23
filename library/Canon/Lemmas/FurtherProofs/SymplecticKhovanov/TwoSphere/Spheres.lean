/-
The spheres over the two halves of the unit circle.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Images
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.Lens

/-!
# Spheres over half circles

The motion of the sphere of Hermitian matrices leads to the spheres over the two halves of the unit
circle.  They meet in the two diagonal matrices, and there their tangent planes are those of the
first sphere turned by an angle.

## Main results

* `SeidelSmith.mem_image_lens_iff`: the spheres over half circles.
* `SeidelSmith.fderiv_lens_of_diagonal`: the motion at the diagonal matrices.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov
open scoped ComplexConjugate ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

/-- The Hermitian matrices in the fibre over two points. -/
def hermitianSphere : Set (Slice 1) :=
  {y | y ∈ fibre 1 (fun k => (symmetricPoints 1 k : ℂ)) ∧ mirror 1 y = y}

variable {r t : ℝ} {y v z : Slice 1}

/-- The real and the imaginary part of the height. -/
theorem lensHeight_eq (r t : ℝ) : lensHeight r t = (t * (1 + r ^ 2) / (1 + (r * t) ^ 2) : ℝ) +
    (r * (1 - t ^ 2) / (1 + (r * t) ^ 2) : ℝ) * Complex.I := by
  have hD := one_add_mul_mul_I_ne_zero r t
  obtain ⟨N, hN⟩ : ∃ N : ℂ, N = 1 + (r * t) ^ 2 := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by
    have : (1 + (r * t) ^ 2 : ℝ) ≠ 0 := by positivity
    rw [hN]
    exact_mod_cast this
  rw [lensHeight, div_eq_iff hD]
  push_cast
  rw [← hN]
  field_simp
  rw [hN]
  linear_combination (-(r ^ 2 * t * (1 - t ^ 2)) : ℂ) * Complex.I_sq

/-- **The spheres over half circles.** -/
theorem mem_image_lens_iff (hr : r ^ 2 = 1) : z ∈ lens r '' hermitianSphere ↔
    entry 0 1 z * entry 1 0 z = 1 - entry 0 0 z ^ 2 ∧ ‖entry 0 0 z‖ = 1 ∧
      0 ≤ r * (entry 0 0 z).im ∧ ‖entry 0 1 z‖ = ‖entry 1 0 z‖ := by
  constructor
  · rintro ⟨y, ⟨hy, hm⟩, rfl⟩
    refine ⟨mem_fibre_one_iff.1 (lens_mem_fibre hy hm), ?_, ?_, ?_⟩
    · have h1 : ((√(((entry 0 0 y).re) ^ 2 + r ^ 2)) : ℝ) =
          √(1 ^ 2 + (r * (entry 0 0 y).re) ^ 2) := by
        rw [mul_pow, hr, one_mul, one_pow, add_comm]
      have h2 := Complex.norm_add_mul_I (entry 0 0 y).re r
      have h3 := Complex.norm_add_mul_I 1 (r * (entry 0 0 y).re)
      push_cast at h2 h3
      change ‖lensHeight r (entry 0 0 y).re‖ = 1
      rw [lensHeight, norm_div, h2, h3, h1, div_self]
      exact (Real.sqrt_pos.2 (by positivity)).ne'
    · have h1 := mem_fibre_one_iff.1 hy
      have h2 : entry 0 0 y = (entry 0 0 y).re :=
        Complex.ext rfl (by simpa using (mirror_one_eq_iff.1 hm).2)
      rw [(mirror_one_eq_iff.1 hm).1, h2, Complex.mul_conj] at h1
      have h3 : Complex.normSq (entry 0 1 y) = 1 - (entry 0 0 y).re ^ 2 := by exact_mod_cast h1
      have h4 := Complex.normSq_nonneg (entry 0 1 y)
      change 0 ≤ r * (lensHeight r (entry 0 0 y).re).im
      rw [lensHeight_eq, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
        zero_add, mul_one, mul_div_assoc', ← mul_assoc, ← sq, hr, one_mul, ← h3]
      positivity
    · simp [lens, (mirror_one_eq_iff.1 hm).1]
  · rintro ⟨h1, h2, h3, h4⟩
    set x := (entry 0 0 z).re with hx
    set w := (entry 0 0 z).im with hw
    have hxw : x ^ 2 + w ^ 2 = 1 := by
      have h5 := Complex.sq_norm (entry 0 0 z)
      rw [h2, Complex.normSq_apply] at h5
      linarith
    have hz : entry 0 0 z = x + w * Complex.I := (Complex.re_add_im _).symm
    have h0 : 1 + r * w ≠ 0 := by positivity
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x / (1 + r * w) := ⟨_, rfl⟩
    have hD := one_add_mul_mul_I_ne_zero r t
    have hh : lensHeight r t = entry 0 0 z := by
      have h0' : (1 + r * w : ℂ) ≠ 0 := by exact_mod_cast h0
      have hxw' : (x ^ 2 + w ^ 2 : ℂ) = 1 := by exact_mod_cast hxw
      have hr' : (r ^ 2 : ℂ) = 1 := by exact_mod_cast hr
      rw [lensHeight, div_eq_iff hD, hz, ht]
      push_cast
      field_simp
      linear_combination (-r * Complex.I) * hxw' + (w * Complex.I) * hr' -
        (r * x * w : ℂ) * Complex.I_sq
    have hl := lensFactor_ne_zero r t
    have hab : entry 0 1 z / lensFactor r t * (entry 1 0 z / lensFactor r t) =
        ((1 - t ^ 2 : ℝ) : ℂ) := by
      rw [div_mul_div_comm, h1, ← hh, ← sq, div_eq_iff (pow_ne_zero 2 hl), lensFactor, lensHeight,
        div_pow, div_pow, sq_sqrt_one_add_sq]
      have hD2 := pow_ne_zero 2 hD
      rw [← mul_div_assoc, eq_comm, div_eq_iff hD2, sub_mul, div_mul_cancel₀ _ hD2]
      push_cast
      linear_combination (r ^ 2 * (1 - t ^ 2) : ℂ) * Complex.I_sq
    have ht1 : 0 ≤ 1 - t ^ 2 := by
      rw [ht, div_pow, sub_nonneg, div_le_one (by positivity)]
      nlinarith
    refine ⟨ofEntries (entry 0 1 z / lensFactor r t, entry 1 0 z / lensFactor r t, t),
      ⟨mem_fibre_one_iff.2 ?_, mirror_one_eq_iff.2 ⟨?_, by simp⟩⟩, ?_⟩
    · simpa using hab
    · simp only [entry_zero_one_ofEntries, entry_one_zero_ofEntries]
      have h5 : ‖entry 0 1 z / lensFactor r t‖ = ‖entry 1 0 z / lensFactor r t‖ := by
        rw [norm_div, norm_div, h4]
      generalize entry 0 1 z / lensFactor r t = a at *
      generalize entry 1 0 z / lensFactor r t = b at *
      rcases eq_or_ne a 0 with rfl | ha
      · rw [norm_zero] at h5
        rw [norm_eq_zero.1 h5.symm, map_zero]
      · refine mul_left_cancel₀ ha ?_
        have h6 := congrArg norm hab
        rw [norm_mul, ← h5, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht1] at h6
        rw [hab, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq ‖a‖, h6]
    · refine slice_one_ext ?_ ?_ ?_
      · simp [lens, mul_div_cancel₀ _ hl]
      · simp [lens, mul_div_cancel₀ _ hl]
      · simpa [lens] using hh

/-- The equation of the tangent vectors of the fibre. -/
theorem tangent_fibre_one {A : Set (Slice 1)}
    (hA : A ⊆ fibre 1 fun k => (symmetricPoints 1 k : ℂ)) (hy : y ∈ A) (hv : v ∈ tangent A y) :
    entry 0 1 y * entry 1 0 v + entry 1 0 y * entry 0 1 v + 2 * entry 0 0 y * entry 0 0 v = 0 := by
  have he : ∀ i j, HasFDerivAt (fun y => entry i j y) ((entry i j).restrictScalars ℝ) y :=
    fun i j => ((entry i j).restrictScalars ℝ).hasFDerivAt
  have h1 := ((he 0 1).mul (he 1 0)).add ((he 0 0).mul (he 0 0))
  have h2 := fderiv_apply_eq_of_eqOn h1.differentiableAt (differentiableAt_const (1 : ℂ))
    (fun z hz => by
      have := mem_fibre_one_iff.1 (hA hz)
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination this) hy hv
  rw [h1.fderiv] at h2
  simp at h2
  linear_combination h2

section Pole

variable (hy : y ∈ hermitianSphere) (h0 : entry 0 1 y = 0)
include hy h0

/-- The diagonal matrices. -/
theorem entry_of_diagonal : entry 1 0 y = 0 ∧ entry 0 0 y = (entry 0 0 y).re ∧
    (entry 0 0 y).re ^ 2 = 1 := by
  have h1 := mirror_one_eq_iff.1 hy.2
  have h2 : entry 0 0 y = (entry 0 0 y).re := Complex.ext rfl (by simpa using h1.2)
  have h3 := mem_fibre_one_iff.1 hy.1
  rw [h0, zero_mul, h2, eq_comm, sub_eq_zero] at h3
  exact ⟨by rw [h1.1, h0, map_zero], h2, by exact_mod_cast h3.symm⟩

/-- The motion fixes the diagonal matrices. -/
theorem lens_eq_self (r : ℝ) : lens r y = y := by
  obtain ⟨h1, h2, h3⟩ := entry_of_diagonal hy h0
  refine slice_one_ext (by simp [lens, h0]) (by simp [lens, h1]) ?_
  have hD := one_add_mul_mul_I_ne_zero r (entry 0 0 y).re
  have h4 : ((entry 0 0 y).re ^ 2 : ℂ) = 1 := by exact_mod_cast h3
  change lensHeight r (entry 0 0 y).re = entry 0 0 y
  rw [h2, Complex.ofReal_re, lensHeight, div_eq_iff hD]
  linear_combination -(r * Complex.I) * h4

/-- At a diagonal matrix the derivative of the motion is a multiplication. -/
theorem fderiv_lens_of_diagonal (r : ℝ) (hv : v ∈ tangent hermitianSphere y) :
    fderiv ℝ (lens r) y v = lensFactor r (entry 0 0 y).re • v := by
  obtain ⟨h1, h2, h3⟩ := entry_of_diagonal hy h0
  have h4 := tangent_fibre_one (fun z hz => hz.1) hy hv
  rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add] at h4
  have h5 : entry 0 0 v = 0 := by
    refine (mul_eq_zero.1 h4).resolve_left (mul_ne_zero two_ne_zero fun h => ?_)
    rw [h] at h3
    simp at h3
  rw [fderiv_lens_apply, h0, h1, h5]
  exact slice_one_ext (by simp) (by simp) (by simp [h5])

end Pole

end SeidelSmith

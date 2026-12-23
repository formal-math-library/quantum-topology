/-
A band beside a marked point of a torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.MarkedPlane
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The band beside a marked point

The band `saddleBand` is a diffeomorphism of the plane.  It is an annulus in the torus.

## Main results

* `FurtherProofs.PropertyP.isLocalDiffeomorph_saddleBand`
* `FurtherProofs.PropertyP.saddleBand_mem`: the band lies in the torus without the marked points.
* `FurtherProofs.PropertyP.saddleBand_add`, `FurtherProofs.PropertyP.eq_of_saddleBand_eq_add`:
  it closes up after the time `2 π`, and is an annulus.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace FurtherProofs.PropertyP

theorem contDiff_saddleBand : ContDiff ℝ ∞ saddleBand := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have h3 : ContDiff ℝ ∞ fun z : ℂ => smoothTransition (-2 * cos z.im) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact Complex.equivRealProdCLM.symm.contDiff.comp (g := Complex.equivRealProdCLM.symm)
    (f := fun w : ℂ => (1 / 2 + smoothTransition (-2 * cos w.im) / 8 + w.re / 40,
      1 / 2 + w.im / (2 * π))) (by fun_prop)

/-- The inverse of the band. -/
private def bandInverse (z : ℂ) : ℂ :=
  ⟨40 * (z.re - 1 / 2 - smoothTransition (-2 * cos (2 * π * (z.im - 1 / 2))) / 8),
    2 * π * (z.im - 1 / 2)⟩

private theorem contDiff_bandInverse : ContDiff ℝ ∞ bandInverse := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have h3 : ContDiff ℝ ∞ fun z : ℂ => smoothTransition (-2 * cos (2 * π * (z.im - 1 / 2))) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact Complex.equivRealProdCLM.symm.contDiff.comp (g := Complex.equivRealProdCLM.symm)
    (f := fun z : ℂ =>
      (40 * (z.re - 1 / 2 - smoothTransition (-2 * cos (2 * π * (z.im - 1 / 2))) / 8),
        2 * π * (z.im - 1 / 2))) (by fun_prop)

/-- The band is a diffeomorphism of the plane. -/
def bandDiffeomorph : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun := saddleBand
  invFun := bandInverse
  left_inv w := by
    have h1 : 2 * π * (1 / 2 + w.im / (2 * π) - 1 / 2) = w.im := by
      field_simp
      ring
    simp only [saddleBand, bandInverse, h1]
    exact Complex.ext (by ring) rfl
  right_inv z := by
    have h1 : 2 * π * (z.im - 1 / 2) / (2 * π) = z.im - 1 / 2 := by field_simp
    simp only [saddleBand, bandInverse, h1]
    exact Complex.ext (by ring) (by ring)
  contMDiff_toFun := contDiff_saddleBand.contMDiff
  contMDiff_invFun := contDiff_bandInverse.contMDiff

theorem isLocalDiffeomorph_saddleBand :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ saddleBand :=
  bandDiffeomorph.isLocalDiffeomorph

theorem saddleBand_add (w : ℂ) (k : ℤ) :
    saddleBand (w + k * (2 * π * Complex.I)) = saddleBand w + ⟨0, k⟩ := by
  have h1 : (w + k * (2 * π * Complex.I)).im = w.im + k * (2 * π) := by simp
  have h2 : (w + k * (2 * π * Complex.I)).re = w.re := by simp
  have h3 : (k * (2 * π)) / (2 * π) = (k : ℝ) := by field_simp
  simp only [saddleBand, h1, h2, cos_add_int_mul_two_pi, add_div, h3]
  exact Complex.ext (add_zero _).symm (add_assoc _ _ _).symm

/-- The real parts of the points of the band. -/
theorem re_saddleBand_mem {w : ℂ} (hw : |w.re| < 4) :
    (saddleBand w).re ∈ Set.Ioo (2 / 5 : ℝ) (29 / 40) := by
  have h1 := smoothTransition.nonneg (-2 * cos w.im)
  have h2 := smoothTransition.le_one (-2 * cos w.im)
  obtain ⟨h3, h4⟩ := abs_lt.1 hw
  exact ⟨by simp only [saddleBand]; linarith, by simp only [saddleBand]; linarith⟩

theorem saddleBand_mem {w : ℂ} (hw : |w.re| < 4) : saddleBand w ∈ markedPlane := by
  obtain ⟨h1, h2⟩ := re_saddleBand_mem hw
  have hint : ∀ m : ℤ, 1 / 8 < |(saddleBand w).re - m| := fun m => by
    rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      exact lt_abs.2 (Or.inl (by linarith))
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact lt_abs.2 (Or.inr (by linarith))
  refine ⟨fun m n => Or.inl (hint m), fun m n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h3 : (saddleBand w).re = m + 1 / 2 := congrArg Complex.re h
    have h4 : 1 / 2 + w.im / (2 * π) = n := congrArg Complex.im h
    obtain rfl : m = 0 := by
      have h5 : (-1 : ℝ) < m := by linarith
      have h6 : (m : ℝ) < 1 := by linarith
      have h7 : -1 < m := by exact_mod_cast h5
      have h8 : m < 1 := by exact_mod_cast h6
      omega
    have h5 : w.im = n * (2 * π) - π := by
      have : w.im / (2 * π) = n - 1 / 2 := by linarith
      rw [div_eq_iff (by positivity)] at this
      linarith
    have h6 : smoothTransition (-2 * cos w.im) = 1 := smoothTransition.one_of_one_le (by
      rw [h5, cos_int_mul_two_pi_sub_pi]
      norm_num)
    have h7 := (abs_lt.1 hw).1
    simp only [saddleBand, h6] at h3
    push_cast at h3
    linarith
  · have h3 := hint m
    rw [h, sub_self, abs_zero] at h3
    linarith

/-- The band is an annulus in the torus. -/
theorem eq_of_saddleBand_eq_add {w w' : ℂ} (hw : |w.re| < 4) (hw' : |w'.re| < 4) {m n : ℤ}
    (h : saddleBand w' = saddleBand w + ⟨m, n⟩) : w' = w + n * (2 * π * Complex.I) := by
  obtain ⟨h1, h2⟩ := re_saddleBand_mem hw
  obtain ⟨h3, h4⟩ := re_saddleBand_mem hw'
  have h5 : (saddleBand w').re = (saddleBand w).re + m := congrArg Complex.re h
  obtain rfl : m = 0 := by
    have h5 : (-1 : ℝ) < m := by linarith
    have h6 : (m : ℝ) < 1 := by linarith
    have h7 : -1 < m := by exact_mod_cast h5
    have h8 : m < 1 := by exact_mod_cast h6
    omega
  exact bandDiffeomorph.injective (h.trans (by rw [Int.cast_zero]; exact (saddleBand_add w n).symm))

end FurtherProofs.PropertyP

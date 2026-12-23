/-
The twist that undoes an isotopy of the surface far down on the left.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Twist
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The twist of an isotopy

An isotopy `Φ` of the surface, the identity at time zero and off a closed set far from the puncture,
gives the twist `z ↦ Φ (λ z) ∘ (Φ 1)⁻¹`, where `λ` is one over the right half of the strip and above
the height one, and zero on the left edge below the height zero.  So the twist carries the image
of a curve under `Φ 1` back to the curve far down on the left edge, and far up nothing moves.

## Main definitions

* `BorderedFloer.Isotopy.Twist.ofIsotopy`: the twist.

## Main results

* `BorderedFloer.Isotopy.Twist.ofIsotopy_top`, `BorderedFloer.Isotopy.Twist.ofIsotopy_bot`: what it
  does far up and far down.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The time of the isotopy at a point of the strip. -/
def isotopyTime (z : ℂ) : ℝ :=
  1 - Real.smoothTransition (2 - 4 * z.re) * Real.smoothTransition (1 - z.im)

/-- It is smooth. -/
theorem contDiff_isotopyTime : ContDiff ℝ ∞ isotopyTime :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul Complex.reCLM.contDiff))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub Complex.imCLM.contDiff)))

/-- Over the right half of the strip it is one. -/
theorem isotopyTime_right {z : ℂ} (hz : 1 / 2 ≤ z.re) : isotopyTime z = 1 := by
  rw [isotopyTime, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]

/-- Above the height one it is one. -/
theorem isotopyTime_top {z : ℂ} (hz : 1 ≤ z.im) : isotopyTime z = 1 := by
  rw [isotopyTime, Real.smoothTransition.zero_of_nonpos (x := 1 - z.im) (by linarith), mul_zero,
    sub_zero]

/-- Below the height zero it only depends on the abscissa. -/
theorem isotopyTime_bot {z : ℂ} (hz : z.im ≤ 0) :
    isotopyTime z = 1 - Real.smoothTransition (2 - 4 * z.re) := by
  rw [isotopyTime, Real.smoothTransition.one_of_one_le (x := 1 - z.im) (by linarith), mul_one]

/-- On the left edge below the height zero it is zero. -/
theorem isotopyTime_left {t : ℝ} (ht : t ≤ 0) : isotopyTime (t * Complex.I) = 0 := by
  rw [isotopyTime_bot (by simpa using ht), Real.smoothTransition.one_of_one_le (by simp), sub_self]

namespace Twist

/-- The twist of an isotopy. -/
def ofIsotopy (Φ : ℝ → H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × H.Surface => Φ p.1 p.2)
    {K : Set H.Surface} (hK : IsClosed K) (hdisj : Disjoint K H.endChart.source)
    (hfix : ∀ t, ∀ a ∉ K, Φ t a = a) : Twist H where
  toFun z a := Φ (isotopyTime z) ((Φ 1).symm a)
  inv z a := Φ 1 ((Φ (isotopyTime z)).symm a)
  inv_toFun z a := by simp
  toFun_inv z a := by simp
  contMDiff_toFun := hΦ.comp ((contDiff_isotopyTime.contMDiff.comp contMDiff_fst).prodMk
    ((Φ 1).symm.contMDiff.comp contMDiff_snd))
  contMDiff_inv := by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        fun p : ℝ × H.Surface => (Φ p.1).symm p.2 := fun _ =>
      Manifold.contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint
    exact (Φ 1).contMDiff.comp (h.comp
      ((contDiff_isotopyTime.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  support := K
  isClosed_support := hK
  disjoint_support := hdisj
  toFun_of_notMem z a ha := by
    rw [show (Φ 1).symm a = a from (Φ 1).injective (by simp [hfix 1 a ha]), hfix _ a ha]
  toFun_right z hz a := by rw [isotopyTime_right hz, Diffeomorph.apply_symm_apply]
  height := 1
  toFun_top z hz := by
    simp only [isotopyTime_top hz, isotopyTime_top (z := z.re + (1 : ℝ) * Complex.I) (by simp)]
  toFun_bot z hz := by
    simp only [isotopyTime_bot (hz.trans (by norm_num)),
      isotopyTime_bot (z := z.re - (1 : ℝ) * Complex.I) (by simp)]
    simp

section Values

variable {Φ : ℝ → H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface}
  {hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × H.Surface => Φ p.1 p.2}
  {K : Set H.Surface} {hK : IsClosed K} {hdisj : Disjoint K H.endChart.source}
  {hfix : ∀ t, ∀ a ∉ K, Φ t a = a}

/-- Far up nothing moves. -/
theorem ofIsotopy_top (z : ℂ) (a : H.Surface) : (ofIsotopy Φ hΦ hK hdisj hfix).top z a = a := by
  show Φ (isotopyTime (z.re + (1 : ℝ) * Complex.I)) ((Φ 1).symm a) = a
  rw [isotopyTime_top (by simp), Diffeomorph.apply_symm_apply]

/-- Far down on the left edge the isotopy is undone. -/
theorem ofIsotopy_bot (h0 : ∀ a, Φ 0 a = a) (t : ℝ) (a : H.Surface) :
    (ofIsotopy Φ hΦ hK hdisj hfix).bot (t * Complex.I) (Φ 1 a) = a := by
  have h : isotopyTime ((t * Complex.I : ℂ).re + (-1 : ℝ) * Complex.I) = 0 := by
    have := isotopyTime_left (t := -1) (by norm_num)
    simpa using this
  show Φ (isotopyTime ((t * Complex.I : ℂ).re + (-1 : ℝ) * Complex.I)) ((Φ 1).symm (Φ 1 a)) = a
  rw [h, Diffeomorph.symm_apply_apply, h0]

end Values

end Twist

end BorderedFloer.Isotopy

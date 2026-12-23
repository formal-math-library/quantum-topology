/-
The page of an open book as a disc with bands in explicit coordinates.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Boundary
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Space
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The disc with bands

A surface covered by a chart of an open disc and a chart of each of `d` bands, which leave the disc
in `2 d` directions.  The part where the height is not negative is a compact surface with boundary;
every page of an open book has this form.  It carries a one-form whose Liouville field has one
source, in the middle of the disc, and one saddle in the middle of each band.

## Main definitions

* `ContactClass.BandedPlane`: the charts and the height.
* `ContactClass.saddleProfile`: the odd function that interpolates between the ends of a band.
* `ContactClass.BandedPlane.IsLiouville`: the values of the one-form in the charts.

## Main results

* `ContactClass.exists_nonempty_bandedPlane`: every pairing of the directions has such a surface.
-/

open Set Function Complex FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff

noncomputable section

namespace ContactClass

/-- Charts of a disc and of bands that cover a surface, with a height in which the compact surface
with boundary is the part that is not negative. -/
structure BandedPlane {d : ℕ} (e : Fin d × Bool → Fin (2 * d)) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] where
  /-- The height. -/
  height : Y → ℝ
  /-- The chart of the disc of radius `√5`. -/
  disc : ℂ → Y
  /-- The charts of the bands, in the coordinates angle and distance from the middle. -/
  strip : Fin d → ℂ → Y
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ height
  /-- The chart of the disc is a local diffeomorphism. -/
  isLocalDiffeomorphAt_disc : ∀ ζ, normSq ζ < 5 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ disc ζ
  /-- The charts of the bands are local diffeomorphisms. -/
  isLocalDiffeomorphAt_strip : ∀ i, ∀ z ∈ band d,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (strip i) z
  /-- The chart of the disc is injective. -/
  injOn_disc : InjOn disc {ζ | normSq ζ < 5}
  /-- The charts of the bands are injective and disjoint. -/
  eq_of_strip_eq : ∀ i j, ∀ z ∈ band d, ∀ w ∈ band d,
    strip i z = strip j w → i = j ∧ z = w
  /-- The two ends of a band are glued to the disc. -/
  disc_eq_strip_iff : ∀ ζ, normSq ζ < 5 → ∀ i, ∀ z ∈ band d,
    (disc ζ = strip i z ↔ z.im ≠ 0 ∧ gluePoint e i z = ζ)
  /-- The charts cover the surface. -/
  exists_eq : ∀ y, (∃ ζ, normSq ζ < 5 ∧ disc ζ = y) ∨ ∃ i, ∃ z ∈ band d, strip i z = y
  /-- The height in the disc. -/
  height_disc : ∀ ζ, normSq ζ < 5 → height (disc ζ) = profile d ζ
  /-- The height in the bands. -/
  height_strip : ∀ i, ∀ z ∈ band d, height (strip i z) = bandProfile d z

/-- **The disc with bands exists** for every pairing of the directions. -/
theorem exists_nonempty_bandedPlane {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} (he : Injective e) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y)
      (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y), Nonempty (BandedPlane e Y) := by
  obtain ⟨Y, _, _, _, _, -, H, c, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_bandedPlane e he
  exact ⟨Y, _, _, ‹_›, ‹_›, ⟨⟨H, c, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩⟩

/-- The odd function that leads from `-1` to `1` in the middle half of a band. -/
def saddleProfile (t : ℝ) : ℝ := 2 * Real.smoothTransition (t + 1 / 2) - 1

/-- The profile is smooth. -/
theorem contDiff_saddleProfile : ContDiff ℝ ∞ saddleProfile :=
  ((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).const_smul
    (2 : ℝ)).sub contDiff_const

/-- The profile is constant near the ends. -/
theorem saddleProfile_of_le {t : ℝ} (h : 1 / 2 ≤ t) : saddleProfile t = 1 := by
  rw [saddleProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The profile is odd. -/
theorem saddleProfile_neg (t : ℝ) : saddleProfile (-t) = -saddleProfile t := by
  have h := Real.smoothTransition.pos_denom (t + 1 / 2)
  simp only [saddleProfile, Real.smoothTransition]
  rw [show 1 - (t + 1 / 2) = -t + 1 / 2 by ring] at h ⊢
  rw [show 1 - (-t + 1 / 2) = t + 1 / 2 by ring]
  generalize expNegInvGlue (t + 1 / 2) = A at *
  generalize expNegInvGlue (-t + 1 / 2) = B at *
  rw [add_comm B A]
  field_simp
  ring

/-- The profile is monotone. -/
theorem monotone_saddleProfile : Monotone saddleProfile := fun a b h => by
  have := Real.smoothTransition.monotone (add_le_add_left h (1 / 2))
  simp only [saddleProfile]
  linarith

/-- The profile lies above the diagonal. -/
theorem le_saddleProfile {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ saddleProfile t := by
  rcases le_or_gt (1 / 2) t with h | h
  · rwa [saddleProfile_of_le h]
  have hA : 0 < expNegInvGlue (t + 1 / 2) := expNegInvGlue.pos_of_pos (by linarith)
  have hB : 0 < expNegInvGlue (1 - (t + 1 / 2)) := expNegInvGlue.pos_of_pos (by linarith)
  have hAB : (1 + 8 * t) * expNegInvGlue (1 - (t + 1 / 2)) ≤ expNegInvGlue (t + 1 / 2) := by
    rw [expNegInvGlue, if_neg (by linarith), expNegInvGlue, if_neg (by linarith)]
    have h2 : 8 * t ≤ (1 - (t + 1 / 2))⁻¹ - (t + 1 / 2)⁻¹ := by
      rw [inv_sub_inv (by linarith) (by linarith), le_div_iff₀ (by nlinarith)]
      nlinarith [mul_nonneg h0 (mul_self_nonneg t)]
    calc (1 + 8 * t) * Real.exp (-(1 - (t + 1 / 2))⁻¹)
        ≤ Real.exp ((1 - (t + 1 / 2))⁻¹ - (t + 1 / 2)⁻¹) * Real.exp (-(1 - (t + 1 / 2))⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp ((1 - (t + 1 / 2))⁻¹ - (t + 1 / 2)⁻¹)]
      _ = Real.exp (-(t + 1 / 2)⁻¹) := by rw [← Real.exp_add]; ring_nf
  rw [saddleProfile, Real.smoothTransition]
  generalize expNegInvGlue (t + 1 / 2) = A at *
  generalize expNegInvGlue (1 - (t + 1 / 2)) = B at *
  rw [le_sub_iff_add_le, mul_div_assoc', le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg h0 hB.le]

/-- A one-form on the disc with bands is the *Liouville form* if it is `r² dφ` in the disc and
`-t dδ + 5 d (s (t) δ)` in the bands, in the coordinates `δ + i t`.  Its Liouville field is half the
radial field in the disc and `(t - 5 s (t)) ∂ₜ + 5 s' (t) δ ∂_δ` in the bands. -/
structure BandedPlane.IsLiouville {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    (B : BandedPlane e Y) (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  /-- The form is smooth. -/
  isSmoothForm : Manifold.IsSmoothForm (𝓡 2) lam
  /-- The values in the disc. -/
  apply_disc : ∀ ζ : ℂ, normSq ζ ≤ 9 / 2 → ∀ v : ℂ,
    lam (B.disc ζ) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc ζ v] = ζ.re * v.im - ζ.im * v.re
  /-- The values in the bands. -/
  apply_strip : ∀ i, ∀ z ∈ band d, -1 / 2 < Real.cos (2 * d * z.re) → ∀ v : ℂ,
    lam (B.strip i z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (B.strip i) z v] =
      (5 * saddleProfile z.im - z.im) * v.re + 5 * deriv saddleProfile z.im * z.re * v.im

end ContactClass

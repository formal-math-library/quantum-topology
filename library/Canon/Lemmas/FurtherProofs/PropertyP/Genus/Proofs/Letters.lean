/-
The surface in the middle slice of a neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.Letters

/-!
# Surfaces for letters

The surface of a neck lies in the middle slice of the product of the line and a framed
three-manifold, so tubes with this surface in the middle are letters.

## Main results

* `FurtherProofs.PropertyP.isMiddleSurface_neckRadius`: functions with values in the plane.
* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.isMiddleSurface`: the surface of a neck.
-/

open scoped Manifold ContDiff ComplexConjugate
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N]

/-- **A function with values in the plane** whose norm is one in the middle slice only: the places
where it is minus one are a surface in this slice. -/
theorem isMiddleSurface_neckRadius {c : ℝ} (hc : c ≠ 0) {x : N → ℂ}
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ x) (hxg : ∀ (g : Fin 2 → ℤˣ) y, x (g • y) = x y)
    (hx' : ∀ y, ‖x y‖ = 1) : IsMiddleSurface fun z => neckRadius (c * z.1) * x z.2 + 1 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (neckRadius (c * p.1) : ℂ) * p.2 + 1 :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_neckRadius.comp
      (contDiff_const.mul contDiff_fst))).mul contDiff_snd).add contDiff_const
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ) ∞ fun z : ℝ × N => (z.1, x z.2) :=
    contMDiff_fst.prodMk_space (hx.comp contMDiff_snd)
  have h3 := h1.comp_contMDiff h2
  refine ⟨h3, fun g t y => by simp only [hxg], fun {t y} h => ?_⟩
  have h4 := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_mul, hx', mul_one, Complex.norm_real, Real.norm_of_nonneg (neckRadius_pos _).le,
    norm_neg, norm_one, ← neckRadius_zero] at h4
  exact (mul_eq_zero.1 (injective_neckRadius h4)).resolve_left hc

/-- **The surface of a neck** lies in the middle slice. -/
theorem SurfaceNeck.IsCylinder.isMiddleSurface {K : SurfaceNeck} {Φ : ℝ × N → K.piece}
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} (h : K.IsCylinder Φ f) :
    IsMiddleSurface fun z => conj (K.plane (Φ z)) + 1 := by
  obtain ⟨c, θ, hc, hθ, hΦ⟩ := h.exists_plane_eq
  obtain rfl : θ = fun y => K.plane (Φ (0, y)) := funext fun y => by
    rw [hΦ, mul_zero, neckRadius_zero, Complex.ofReal_one, one_mul]
  convert isMiddleSurface_neckRadius hc (x := fun y => conj (K.plane (Φ (0, y)))) ?_ ?_ ?_ using 4
  · rw [hΦ, map_mul, Complex.conj_ofReal]
  · exact Complex.conjCLE.contDiff.contMDiff.comp (SurfaceNeck.contMDiff_plane.comp
      ((contMDiffOn_univ.1 (h.isCylinderMap.contMDiffOn.mono fun _ _ => trivial)).comp
        (contMDiff_const.prodMk contMDiff_id)))
  · intro g y
    rw [h.isCylinderMap.smul g 0 y trivial, SurfaceNeck.plane, SurfaceNeck.plane,
      SurfaceNeck.base_smul]
  · exact fun y => (Complex.norm_conj _).trans (hθ y)

end FurtherProofs.PropertyP

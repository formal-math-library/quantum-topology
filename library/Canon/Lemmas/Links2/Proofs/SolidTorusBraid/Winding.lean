/-
Knots that wind along a tube are closed braids traced by a plane curve.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Winding
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Published2.SolidTorusBraid.Winding

/-!
# Winding knots

The winding knot of the proofs is `t ↦ (W t, e^{i w t})` in `ℝ² × ℂ`, scaled to the 3-sphere; the
official closed braid traced by `W` is `t ↦ (e^{i w t}, W t)`.  So the second is the image of the
first under the exchange of the two planes.  This is a rotation of the 3-sphere, and both knots are
isotopic.

## Main results

* `Published2.Links.SolidTorusBraid.isWindingKnot_iff`: the official knot is the image.
* `Published2.Links.SolidTorusBraid.isotopicB_rotate_exchange`: a link and its image are isotopic.
-/

open Metric InnerProductGeometry
open FloerLinks.Greene Manifold3.TunnelOne
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SolidTorusBraid

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The exchange of the two coordinate planes of `ℝ⁴`. -/
def exchange : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((coordRotation 0 2 (by decide) (-(Real.pi / 2))).trans
    (coordRotation 1 3 (by decide) (-(Real.pi / 2)))).trans (coordRotation 2 3 (by decide) Real.pi)

/-- The exchange in coordinates. -/
theorem exchange_apply (x : EuclideanSpace ℝ (Fin 4)) : exchange x = !₂[x 2, x 3, x 0, x 1] := by
  ext i
  simp only [exchange, LinearIsometryEquiv.trans_apply, coordRotation_apply]
  fin_cases i <;> simp

/-- A link of the 3-sphere is isotopic to its image under the exchange. -/
theorem isotopicB_rotate_exchange {m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    L.IsotopicB (L.rotate exchange) := by
  have h := ((L.isotopic_rotate_coordRotation (i := 0) (j := 2) (by decide)
    (-(Real.pi / 2))).trans (Knot.Link.isotopic_rotate_coordRotation _ (i := 1) (j := 3)
      (by decide) (-(Real.pi / 2)))).trans (Knot.Link.isotopic_rotate_coordRotation _ (i := 2)
        (j := 3) (by decide) Real.pi)
  rwa [Knot.Link.rotate_rotate, Knot.Link.rotate_rotate] at h

/-- **Winding knots.**  The closed `w`-braid traced by the plane curve `W` is the image of the
winding knot of `W` under the exchange. -/
theorem isWindingKnot_iff {w : ℕ} (hw : 0 < w) {W : ℝ → ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (hper : Function.Periodic W (2 * Real.pi))
    (hne : ∀ t, ∀ j : ℕ, 0 < j → j < w → W (t + j * (2 * Real.pi / w)) ≠ W t)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Published2.SolidTorusBraid.IsWindingKnot w (fun t => ⟨(W t).1, (W t).2⟩) K ↔
      K = (windingKnot w hw W hW hper hne).rotate exchange := by
  have hr : ∀ t, 0 < (√((W t).1 ^ 2 + (W t).2 ^ 2 + 1))⁻¹ := fun t => by positivity
  have hval : ∀ t, (((windingKnot w hw W hW hper hne).rotate exchange) 0 t :
      EuclideanSpace ℝ (Fin 4)) = (√((W t).1 ^ 2 + (W t).2 ^ 2 + 1))⁻¹ •
        !₂[Real.cos (w * t), Real.sin (w * t), (W t).1, (W t).2] := fun t => by
    rw [Knot.Link.coe_rotate_apply]
    show exchange (doubledPoint (W t) (w * t / 2)) = _
    rw [exchange_apply, doubledPoint, doubledVec, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
    ext i
    fin_cases i <;> simp
  constructor
  · rintro ⟨-, h⟩
    refine Knot.Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨r, hr', h⟩ := h t
    have hn := norm_eq_of_mem_sphere (K 0 t)
    have hn' := norm_eq_of_mem_sphere (((windingKnot w hw W hW hper hne).rotate exchange) 0 t)
    rw [h, norm_smul, Real.norm_of_nonneg hr'.le] at hn
    rw [hval, norm_smul, Real.norm_of_nonneg (hr t).le] at hn'
    rw [h, hval, mul_right_cancel₀ (right_ne_zero_of_mul (hn ▸ one_ne_zero)) (hn.trans hn'.symm)]
  · rintro rfl
    exact ⟨hw, fun t => ⟨_, hr t, hval t⟩⟩

end Published2.Links.SolidTorusBraid

end

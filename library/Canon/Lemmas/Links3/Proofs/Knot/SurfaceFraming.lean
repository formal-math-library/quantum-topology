/-
The framed curves of compression data have the surface framing.
-/
import Canon.Lemmas.Knot.AlexanderOne.Proofs.CurveFraming
import Canon.Lemmas.Knot.SurfaceTangentCone
import Canon.Published3.Knot.SurfaceFraming

/-!
# Curves framed by the normal of a Seifert surface

The proof that knots with Alexander polynomial one bound discs compresses a Seifert surface along
curves that are framed by the unit normal of the surface.  This is the official surface framing.

## Main results

* `Published3.Links.SurfaceFraming.unitNormal`: the normal of the surface as a unit normal field.
* `Published3.Links.SurfaceFraming.framedCurve_eq`: the framed curve has the surface framing.
-/

open Knot.AlexanderOne Metric
open scoped Manifold

namespace Published3.Links.SurfaceFraming

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)

/-- The normal of the Seifert surface as a unit normal field of the whole surface, its boundary
included. -/
def unitNormal : UnitNormalField D.surface where
  toFun b := D.normal b
  continuous_toFun := D.isOriented.2.2.2.1.continuous.comp continuous_subtype_val
  norm_eq_one b := D.isOriented.2.2.2.2.1 b b.2
  inner_eq_zero b _ hv := by
    obtain ⟨-, hs, he, -, -, ho⟩ := D.isOriented
    refine Knot.inner_eq_zero_of_mem_tangentConeAt (C := D.knot.carrier) b.2 ?_
      (fun γ w hγ h0 hw => h0 ▸ (ho γ w hγ hw).1) hv
    by_cases hb : (b : EuclideanSpace ℝ (Fin 3)) ∈ D.knot.carrier
    · exact Or.inr (he b hb)
    · exact Or.inl (hs b ⟨b.2, hb⟩)

/-- The curve to be compressed lies on the surface. -/
theorem bandCore_mem (k : Fin D.genus) (t : ℝ) : D.bandCore k t ∈ D.surface := by
  rw [D.bandCore_eq k]
  exact (D.curve_mem _ _).1

/-- **The framed curve has the surface framing.** -/
theorem framedCurve_eq (k : Fin D.genus) :
    D.framedCurve k = surfaceFraming (unitNormal D) (D.framedCurve k).toLink
      (fun _ => bandCore_mem D k) (D.framedCurve k).contDiff_framing' :=
  rfl

end Published3.Links.SurfaceFraming

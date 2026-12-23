/-
Drawn links with translated diagrams.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.Moved.Plane
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Translated diagrams

The diagram of a drawn link may be translated, the chart taking it back, so the place of a diagram
in its plane does not depend on the place of the link.

## Main definitions

* `FurtherProofs.LasagnaAlgebra.shiftPlane v`: the translation of the plane by `v`.
* `FurtherProofs.LasagnaAlgebra.translatedLink X v`: the drawn link with its diagram translated.
-/

open FloerLinks (OrientedAffine)
open Knot FoamCat GlFoam
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- The translation of the plane by a vector. -/
def shiftPlane (v : ℝ × ℝ) : OrientedAffine where
  map := AffineEquiv.constVAdd ℝ (ℝ × ℝ) v
  scale := 1
  scale_pos := one_pos
  det2_linear u w := by simp

theorem shiftPlane_apply (v x : ℝ × ℝ) : (shiftPlane v).map x = v + x := rfl

/-- A diagram translated, read back by the translated chart, is drawn on the same link. -/
theorem draws_shiftPlane {D : DrawnDiagram} {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L h) (v : ℝ × ℝ) :
    Draws ((shiftPlane v).diagram D) L ((Homeomorph.addLeft (-v)).trans h) := by
  obtain ⟨⟨ψ, hψ⟩, hP, comp, u, hu, hnext, hcov, hover⟩ := hd
  refine ⟨⟨⟨fun t => (Homeomorph.addLeft (-(t • v))).trans (ψ.toFun t), ?_, fun x => ?_⟩,
    fun x => ?_⟩, hP, comp, u,
    fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩, fun e e' he => ?_, hcov,
    fun c s hs s' hs' hss => ?_⟩
  · exact ψ.2.1.comp (continuous_fst.prodMk
      ((continuous_fst.smul continuous_const).neg.add continuous_snd))
  · show ψ.toFun 0 (-((0 : ℝ) • v) + x) = x
    rw [zero_smul, neg_zero, zero_add]
    exact ψ.2.2 x
  · show ψ.toFun 1 (-((1 : ℝ) • v) + x) = h (-v + x)
    rw [one_smul, hψ]
  · rw [(hu e).2.2 s hs]
    show h _ = h (-v + AffineMap.lineMap ((shiftPlane v).map _) ((shiftPlane v).map _) s)
    rw [← AffineEquiv.coe_toAffineMap, ← AffineMap.apply_lineMap, AffineEquiv.coe_toAffineMap,
      shiftPlane_apply, neg_add_cancel_left]
  · exact hnext e e' ((shiftPlane v).map.injective he)
  · refine hover c s hs s' hs' ((shiftPlane v).map.injective ?_)
    exact ((shiftPlane v).map.toAffineMap.apply_lineMap _ _ _).trans
      (hss.trans ((shiftPlane v).map.toAffineMap.apply_lineMap _ _ _).symm)

/-- The drawn link with its diagram translated by `v`. -/
def translatedLink (X : DrawnLink) (v : ℝ × ℝ) : DrawnLink where
  diagram := (shiftPlane v).diagram X.diagram
  uncoloured := X.uncoloured
  apart e e' h := X.apart e e' ((shiftPlane v).map.injective h)
  numComponents := X.numComponents
  link := X.link
  chart := (Homeomorph.addLeft (-v)).trans X.chart
  draws := draws_shiftPlane X.draws v

end FurtherProofs.LasagnaAlgebra

end

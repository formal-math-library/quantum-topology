/-
The isotopy classes of links framed by vector fields, and those of their ribbons.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Published2.FramedLinks.NormalFraming

/-!
# The classes of links framed by fields and of their ribbons

In an oriented three-manifold without boundary the proofs relate the isotopy classes of the links
framed by vector fields with those of the framed links made of annuli. Their bijection is the only
map that takes the class of a link framed by fields to the class of every official ribbon of it.

## Main results

* `Published2.Links.FramedLink.thickens_iff_isRibbonOf`: the ribbons of a framed link.
* `Published2.Links.FramedLink.eq_classEquiv_iff`: the bijection of the classes.
-/

open scoped Manifold ContDiff Real

namespace Published2.Links.FramedLink

open Published2.FramedLinks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {K : _root_.Skein.FramedLink I M} {L : Canon.FramedLink I M}

/-- A union of annuli thickens a link with vector fields along it exactly when it is an official
ribbon of this link, whose components are run through with period `2π` instead of `1`. -/
theorem thickens_iff_isRibbonOf :
    Thickens K L ↔ IsRibbonOf K fun i t => L.band i ((2 * π)⁻¹ * t) := by
  have h (s : ℝ) : (2 * π)⁻¹ * (2 * π * s) = s := inv_mul_cancel_left₀ Real.two_pi_pos.ne' s
  simp only [Thickens, IsRibbonOf, h]

variable [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **The bijection of the isotopy classes** in the proofs is the only map that takes the class of
each link framed by vector fields to the class of every official ribbon of this link. -/
theorem eq_classEquiv_iff (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    {f : Canon.LinkClass I M → _root_.Skein.LinkClass I M} :
    f = _root_.Skein.OtherBridge.classEquiv o hE ↔
      ∀ (L : Canon.FramedLink I M) (K : _root_.Skein.FramedLink I M),
        IsRibbonOf K (fun i t => L.band i ((2 * π)⁻¹ * t)) →
          f (.mk L) = Quotient.mk (_root_.Skein.FramedLink.isotopySetoid I M) K := by
  constructor
  · rintro rfl L K h
    exact classEquiv_mk o hE (thickens_iff_isRibbonOf.2 h)
  · refine fun h => funext fun c => Quotient.inductionOn c fun L => ?_
    obtain ⟨K, hK⟩ := exists_thickens L
    exact (h L K (thickens_iff_isRibbonOf.1 hK)).trans (classEquiv_mk o hE hK).symm

end Published2.Links.FramedLink

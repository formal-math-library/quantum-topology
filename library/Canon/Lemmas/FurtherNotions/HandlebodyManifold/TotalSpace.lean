/-
The 4-manifold of a relative 2-handlebody.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Attachment
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyFace
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Basic

/-!
# The total space of a relative 2-handlebody

A relative 2-handlebody `W` is given by the feet of its 1-handles and by the framed link along which
its 2-handles are attached.  Its total space is an oriented smooth 4-manifold with boundary: the
half-space behind the slab with the 1-handles, to which 2-handles are attached along half tubes
round the components of the link, whose bands `S¹ × [-1, 1]` are the framed link.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace`: the manifold `X` is the total space of
  the handlebody.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

variable {s t : ℕ} (W : Handlebody s t)
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]

/-- The oriented 4-manifold with boundary `(X, o)` is the **total space** of the relative
2-handlebody `W`: the half-space behind the slab with the 1-handles, `W.region.Body`, to which
2-handles are attached along half tubes `T` round the components of the framed link of `W`.  The
bands `S¹ × [-1, 1]` of the half tubes make up the framed link, so they give the framings. -/
structure IsTotalSpace (o : Manifold.Orientation (𝓡∂ 4) X) {n : ℕ}
    (T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body) (f : W.region.Body → X)
    (h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X) : Prop where
  isHalfTubeFamily : IsHalfTubeFamily T
  link_eq : W.region.frontFace '' W.link =
    {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x}
  isTwoHandleAttachment : IsTwoHandleAttachment T f h
  preservesAt : ∀ x ∉ attachingCircles T, W.region.bodyOrientation.PreservesAt o f x

end FurtherNotions.RelativeHandlebody.Handlebody

end

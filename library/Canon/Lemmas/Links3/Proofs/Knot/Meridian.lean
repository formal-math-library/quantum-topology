import Canon.Knot.Peripheral
import Canon.Other.Proofs.Knot.SurgeryCoefficient

/-!
# The meridian of a tube

A tube in the sense of `Canon.IsTube`, the restriction to `S¹ × D²` of an open embedding of
`S¹ × ℂ`, is a tube of its core in the sense of `Knot.IsTube`. Its meridian loop runs through the
official meridian at the point `(1, 1)` of the torus, and the two classes in the group of the
complement are equal.

## Main results

* `Published3.Links.isTube_tubeCore`
* `Published3.Links.meridian_eq_map_meridianLoop`
* `Published3.Links.meridianClass_eq_meridian`
-/

open Canon Topology

namespace Published3.Links

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- A tube is an official tube of its core. -/
theorem isTube_tubeCore (hτ : Canon.IsTube τ) : Knot.IsTube (tubeCore τ) τ := by
  refine ⟨hτ.isEmbedding, Set.ext fun x => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, congrArg τ (Prod.ext rfl (Subtype.ext (Eq.symm hp)))⟩
  · rintro ⟨z, rfl⟩
    exact ⟨SolidTorus.core z, rfl, rfl⟩
  · obtain ⟨f, hf, h⟩ := hτ
    have ho := hf.isOpenMap (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)
      (isOpen_univ.prod Metric.isOpen_ball)
    refine Filter.mem_of_superset (ho.mem_nhdsSet.2 ?_) ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨(z, 0), ⟨trivial, by simp⟩, (h (SolidTorus.core z)).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, Metric.ball_subset_closedBall hp.2⟩), h _⟩

/-- The loop that represents the official meridian at `(1, 1)` runs once, anticlockwise, through
the meridian loop of the tube. -/
theorem boundaryTorus_torusMeridianLoop (hτ : Canon.IsTube τ) (t : unitInterval) :
    (isTube_tubeCore hτ).boundaryTorus (Knot.torusMeridianLoop (1, 1) t) =
      hτ.meridianLoop (Circle.exp (2 * Real.pi * t)) :=
  Subtype.ext (congrArg (fun w => τ (SolidTorus.boundaryMap (1, w))) (one_mul _))

/-- The official meridian at `(1, 1)` is the image, under the meridian loop, of the loop that runs
once round the circle. -/
theorem meridian_eq_map_meridianLoop (hτ : Canon.IsTube τ) :
    (isTube_tubeCore hτ).meridian (1, 1) =
      FundamentalGroup.map hτ.meridianLoop 1 (FundamentalGroup.fromPath ⟦circlePath⟧) :=
  congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (Path.ext (funext (boundaryTorus_torusMeridianLoop hτ)))

/-- The class of the meridian loop of a tube is the official meridian at `(1, 1)`. -/
theorem meridianClass_eq_meridian (hτ : Canon.IsTube τ) :
    hτ.meridianClass = (isTube_tubeCore hτ).meridian (1, 1) :=
  (meridian_eq_map_meridianLoop hτ).symm

end Published3.Links

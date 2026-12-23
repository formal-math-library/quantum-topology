/-
The circle over a pole of the sphere is an admissible curve of the circle times the sphere.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SphereCircle
import Canon.Lemmas.InstantonFloer.Admissible.SectionCurve

/-!
# The circle over a pole

In the product of the circle and the sphere the circle over a pole meets each sphere once.

## Main result

* `FarTopology.Excision.SphereCircle.isAdmissibleCurve_curve`: this circle is admissible.
-/

open scoped Manifold ContDiff
open Set

namespace FarTopology.Excision.SphereCircle

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- **The circle over a pole is admissible.** -/
theorem isAdmissibleCurve_curve (o : Manifold.Orientation (𝓡 3) Y) :
    InstantonFloer.Admissible.IsAdmissibleCurve o curve := by
  let θ : C^∞⟮𝓡 3, Y; 𝓡 1, Circle⟯ :=
    ⟨fun y => (parts y).1, contMDiff_fst.comp Knot.UnknotSurgery.toCarrier.symm.contMDiff⟩
  let c (p : Sphere) : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯ := ⟨fun z => point (z, p),
    Knot.UnknotSurgery.toCarrier.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
  have h (p z) : θ (c p z) = z := congrArg Prod.fst (parts_point (z, p))
  have e : curve = range (c (-north)) := by
    ext y
    refine ⟨fun hy : (parts y).2 = -north => ⟨(parts y).1, ?_⟩, ?_⟩
    · show point ((parts y).1, -north) = y
      rw [← hy]
      exact point_parts y
    · rintro ⟨z, rfl⟩
      exact congrArg Prod.snd (parts_point (z, -north))
  have : ConnectedSpace Sphere := isConnected_iff_connectedSpace.1 <|
    isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one
  have : ConnectedSpace Y := Knot.UnknotSurgery.toCarrier.surjective.connectedSpace
    Knot.UnknotSurgery.toCarrier.continuous
  rw [e]
  refine InstantonFloer.Admissible.isAdmissibleCurve_range o θ _ (h _) fun x _ h0 =>
    InstantonFloer.TorusAxis.mfderiv_comp_ne_zero (h (parts x).2) (parts x).1 ?_
  rw [mfderiv_comp (I' := 𝓡 3) _ (θ.contMDiff.mdifferentiableAt (by simp))
    ((c _).contMDiff.mdifferentiableAt (by simp)),
    show c (parts x).2 (parts x).1 = x from point_parts x, h0]
  exact ContinuousLinearMap.zero_comp _

end FarTopology.Excision.SphereCircle

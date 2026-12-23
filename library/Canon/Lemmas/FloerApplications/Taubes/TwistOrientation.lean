/-
Orientation data on the twist tube: an elliptic orbit all of whose covers are nondegenerate.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.Taubes.TwistAxis

/-!
# Orientation data on the twist tube

For the twist form of speed one the axis is the only closed orbit.  Its linearised flow in the
frame `∂x` turns by `-t`, so the potential of the `k`-fold cover is the scalar `-k`, nondegenerate
as `π` is irrational, and the empty border is a canonical framing of it.

## Main definitions and results

* `FarFloer.Taubes.TwistModel.orientationData`: the data.
-/

open scoped Manifold ContDiff
open Set Manifold3 EmbeddedContact

noncomputable section

namespace FarFloer.Taubes.TwistModel

/-- The data: the axis from height zero, the frame `∂x`, empty borders. -/
def orientationData :
    OrientationData (TwistTube.twistForm 1) (TwistStructure.structureMap 1) where
  start _ := some (SaddleTube.axis 0)
  period _ := 1
  frame _ := TwistStructure.field 1
  framing _ _ := emptyBorder
  order := @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)
  isReebOrbit C hC := by
    obtain rfl : C = range SaddleTube.axis := by rwa [reebOrbits_eq] at hC
    refine ⟨SaddleTube.axis, ⟨one_pos, ?_, SaddleTube.axis_periodic, SaddleTube.axis_injOn⟩, rfl,
      rfl⟩
    rw [show SaddleTube.axis = fun t => TwistTube.flow 1 t (SaddleTube.axis 0) from
      funext fun t => by rw [flow_axis, zero_add]]
    exact (isReebFlow_flow 1).2.2 _
  isFrame C hC := by
    obtain rfl : C = range SaddleTube.axis := by rwa [reebOrbits_eq] at hC
    refine ⟨TwistStructure.contMDiff_field 1, TwistStructure.twistForm_field 1, ?_⟩
    rintro _ ⟨a, rfl⟩
    refine (TwistTube.extDeriv_twistForm 1 _ _ _).trans ?_
    erw [TwistStructure.structureMap_apply]
    simp [TwistStructure.field, TwistStructure.fieldUpstairs, SaddleTube.axis]
  isFraming C _ k hk φ hφ x hx := by
    obtain rfl : φ = TwistTube.flow 1 :=
      Reeb.flow_unique (TwistTube.isContactForm_twistForm 1) hφ (isReebFlow_flow 1)
    obtain rfl : x = SaddleTube.axis 0 := (Option.some_injective _ hx).symm
    refine ⟨?_, ⟨0, rfl⟩, fun j => j.elim0⟩
    rw [endOperator_axis]
    exact isFraming_emptyBorder _
  isCanonical C _ _ k hk φ hφ x hx := by
    obtain rfl : φ = TwistTube.flow 1 :=
      Reeb.flow_unique (TwistTube.isContactForm_twistForm 1) hφ (isReebFlow_flow 1)
    obtain rfl : x = SaddleTube.axis 0 := (Option.some_injective _ hx).symm
    rw [funext (asymptoticPotential_axis 1 0 _)]
    simp only [mul_one]
    exact isCanonicalFraming_emptyBorder (neg_natCast_ne hk)

end FarFloer.Taubes.TwistModel

end

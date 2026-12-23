import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Lemmas.Links2.Proofs.PuncturedPlane.HalfPlaneTuple
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontRelations

/-!
# The half turn of the first two of three points

On the surface of a gluing pattern three framed points stand in the half plane, and the first two
exchange their places by a half turn. Without the framings and the order of the points this is the
half twist of configurations of three points of the plane.

## Main results

* `Published2.Links.FactorizationHomology.exists_frontTurn_eq_pathHom`
-/

open Complex
open Canon (HalfPlaneTuple GluingPattern)
open Published2.Links.PuncturedPlane (configuration configuration_halfTurn)

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {r : ℕ}

/-- A path of tuples is known from its beginning and the configurations without order. -/
private theorem eq_of_configuration_eq {x y : HalfPlaneTuple r} {z z' : Path x y}
    (h : ∀ t, configuration r (z t) = configuration r (z' t)) : z = z' := by
  let shift : C(HalfPlaneTuple r, TopCat.configurationSpace (Fin r) ℂ) :=
    ⟨fun w => ⟨fun i => w.1 i + (1 - I), (add_left_injective (1 - I)).comp w.2.1⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      exact ((continuous_apply i).comp continuous_subtype_val).add continuous_const⟩
  have hs := UnorderedConfigurationSpace.isCoveringMap_mk.eq_of_comp_eq
    (shift.continuous.comp z.continuous) (shift.continuous.comp z'.continuous)
    (funext h) 0 (by simp)
  refine Path.ext (funext fun t => Subtype.ext (funext fun i => ?_))
  exact add_right_cancel (congrFun (congrArg Subtype.val (congrFun hs t)) i)

/-- **The half turns of the first two of three points agree.** Let three points of the half plane
stand in the order `ν`, and let `ν'` be the order in which the first two are exchanged. There is
exactly one path of such points from the one order to the other that is the loop
`Braid.halfTwistLoop` of the first half twist, when the order of the points is forgotten and they
are moved by `1 - I`. The half turn `Canon.GluingPattern.frontTurn` is the class of this path on the
surface of the pattern. -/
theorem exists_frontTurn_eq_pathHom {n : ℕ} (P : GluingPattern n) {ν ν' : Equiv.Perm (Fin 3)}
    (h : ν * Equiv.swap 0 1 = ν') :
    ∃ z : Path (HalfPlaneTuple.standard ν) (HalfPlaneTuple.standard ν'),
      P.frontTurn ν h = Canon.GluingPattern.pathHom (z.map P.ofTuple.continuous) ∧
        ∀ z' : Path (HalfPlaneTuple.standard ν) (HalfPlaneTuple.standard ν'),
          (∀ t, configuration 3 (z' t) = Braid.halfTwistLoop 0 t) ↔ z' = z := by
  refine ⟨(HalfPlaneTuple.halfTurn ν 0 1 rfl).cast rfl (congrArg HalfPlaneTuple.standard h).symm,
    rfl, fun z' => ⟨fun hz => eq_of_configuration_eq fun t => ?_, ?_⟩⟩
  · exact (hz t).trans (configuration_halfTurn ν 0 1 rfl t).symm
  · rintro rfl t
    exact configuration_halfTurn ν 0 1 rfl t

end Published2.Links.FactorizationHomology

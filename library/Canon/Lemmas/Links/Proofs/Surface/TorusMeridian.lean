import Canon.AlgebraicTopology.TQFT.ModularFunctor.Verlinde.MeridianLongitude
import Canon.Lemmas.Virtual.ExampleLinks

/-!
# The meridian and the longitude of the torus

The meridian and the longitude of the torus `Circle × Circle` are defined twice: as the continuous
maps `torusMeridian` and `torusLongitude` on the circle, and as the periodic paths
`Virtual.Witnesses.torusMeridian` and `Virtual.Witnesses.torusLongitude` on the real line.  We prove
that the two versions correspond to each other under the exponential map `t ↦ e^{it}`, which
identifies the maps on the circle with the paths of period `2π`.

## Main results

* `Published.Links.TorusMeridian.torusMeridian_comp_exp`, `eq_torusMeridian_iff`
* `Published.Links.TorusMeridian.torusLongitude_comp_exp`, `eq_torusLongitude_iff`
-/

namespace Published.Links.TorusMeridian

/-- **The meridian of the torus.**  The path `Virtual.Witnesses.torusMeridian` is the map
`torusMeridian` on the circle, run through by `t ↦ e^{it}`. -/
theorem torusMeridian_comp_exp : torusMeridian ∘ Circle.exp = Virtual.Witnesses.torusMeridian :=
  rfl

/-- The map `torusMeridian` is the only map on the circle that gives the path
`Virtual.Witnesses.torusMeridian` when it is run through by `t ↦ e^{it}`. -/
theorem eq_torusMeridian_iff (g : Circle → Circle × Circle) :
    g = torusMeridian ↔ ∀ t, g (Circle.exp t) = Virtual.Witnesses.torusMeridian t := by
  refine ⟨fun h t => h ▸ rfl, fun h => funext fun z => ?_⟩
  rw [← Circle.exp_arg z]
  exact h _

/-- **The longitude of the torus.**  The path `Virtual.Witnesses.torusLongitude` is the map
`torusLongitude` on the circle, run through by `t ↦ e^{it}`. -/
theorem torusLongitude_comp_exp :
    torusLongitude ∘ Circle.exp = Virtual.Witnesses.torusLongitude :=
  rfl

/-- The map `torusLongitude` is the only map on the circle that gives the path
`Virtual.Witnesses.torusLongitude` when it is run through by `t ↦ e^{it}`. -/
theorem eq_torusLongitude_iff (g : Circle → Circle × Circle) :
    g = torusLongitude ↔ ∀ t, g (Circle.exp t) = Virtual.Witnesses.torusLongitude t := by
  refine ⟨fun h t => h ▸ rfl, fun h => funext fun z => ?_⟩
  rw [← Circle.exp_arg z]
  exact h _

end Published.Links.TorusMeridian

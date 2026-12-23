import Canon.Braid.ErasingStrand
import Canon.Lemmas.Braid.DiscMotion.Conf
import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops
import Canon.Lemmas.ConfigurationSpace.SplitSequence

/-!
# Configurations of points of the plane and of the disc in two versions

Ordered configurations of points are the points of `TopCat.configurationSpace`. The tuples of
distinct points of the plane in `ConfigurationSpace.Tuples` form the same space, and the tuples of
distinct points of the open unit disc in `Braid.DiscConf` a homeomorphic one. Erasing the last point
and the graph of a loop of unordered configurations also have the same values in both versions.

## Main results

* `Published2.Links.Configurations.tuples_eq`: the tuples of distinct points of the plane.
* `Published2.Links.Configurations.existsUnique_discConf_homeomorph`: those of the open unit disc.
* `Published2.Links.Configurations.eraseStrand_op`: erasing the last point.
* `Published2.Links.Configurations.loopGraph_eq_graph`: the graph of a loop of configurations.
-/

namespace Published2.Links.Configurations

variable {n : ℕ}

/-- **The tuples of distinct points of the plane agree.** For every number `n` of points
`ConfigurationSpace.Tuples n`, with its topology, is the configuration space of maps from `n` labels
to the complex plane. -/
theorem tuples_eq (n : ℕ) :
    TopCat.of (ConfigurationSpace.Tuples n) = TopCat.configurationSpace (Fin n) ℂ :=
  rfl

/-- **The tuples of distinct points of the open unit disc agree.** For every number `n` of points
exactly one homeomorphism from `Braid.DiscConf n` to the configuration space of maps from `n` labels
to the open unit disc keeps the places of the points. -/
theorem existsUnique_discConf_homeomorph (n : ℕ) :
    ∃! e : Braid.DiscConf n ≃ₜ TopCat.configurationSpace (Fin n) (Metric.ball (0 : ℂ) 1),
      ∀ Q k, ((e Q).1 k : ℂ) = Q.1 k := by
  refine ⟨{ toFun := fun Q => ⟨fun k => ⟨Q.1 k, mem_ball_zero_iff.2 (Q.2.2 k)⟩,
              fun j k h => Q.2.1 (congrArg Subtype.val h)⟩
            invFun := fun Q => ⟨fun k => Q.1 k, fun j k h => Q.2 (Subtype.ext h),
              fun k => mem_ball_zero_iff.1 (Q.1 k).2⟩
            left_inv := fun Q => rfl
            right_inv := fun Q => rfl
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun Q k => rfl, fun e he => ?_⟩
  · exact UnorderedConfigurationSpace.continuous_tuple fun k =>
      ((continuous_apply k).comp continuous_subtype_val).subtype_mk _
  · exact (continuous_pi fun k => continuous_subtype_val.comp
      (UnorderedConfigurationSpace.continuous_entry k)).subtype_mk _
  · exact Homeomorph.ext fun Q => Subtype.ext (funext fun k => Subtype.ext (he Q k))

/-- **Erasing the last point agrees.** For every `n` the homomorphism
`Braid.ConfigPureBraidGroup.eraseStrand` from pure braids on `n + 1` strands to those on `n` strands
is `ConfigurationSpace.eraseLast`, on the opposite groups. -/
theorem eraseStrand_op (n : ℕ) :
    Braid.ConfigPureBraidGroup.eraseStrand n = MonoidHom.op (ConfigurationSpace.eraseLast n) :=
  rfl

/-- **The graphs agree.** For every loop `γ` of configurations of `n` points of the plane at
`{1, …, n}` the graph `Braid.loopGraph γ` is `UnorderedConfigurationSpace.graph γ`. -/
theorem loopGraph_eq_graph (γ : Path (Braid.planeBase n) (Braid.planeBase n)) :
    Braid.loopGraph γ = UnorderedConfigurationSpace.graph γ :=
  rfl

end Published2.Links.Configurations

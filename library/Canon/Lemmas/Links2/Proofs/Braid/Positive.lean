import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.GarsideValues
import Canon.Other.Proofs.Braid.GarsideElement
import Canon.Other.Proofs.Braid.PositiveMonoid

/-!
# Positive braids and the half twist in two versions

The isomorphism `Bridge.Braid.groupEquiv` of the two braid groups that keeps the Artin generators
carries the submonoid `Braid.positiveSubmonoid` of positive braids onto
`Canon.BraidGroup.positiveSubmonoid` and the Garside element `Braid.garside` to
`Canon.BraidGroup.halfTwist`. The two words for the half twist differ: the first is a product of
descending runs, the second a product of ascending runs of generators.

## Main results

* `Published2.Links.Braid.map_groupEquiv_positiveSubmonoid`: the positive braids agree.
* `Published2.Links.Braid.groupEquiv_garside`: the half twists agree.
-/

namespace Published2.Links.Braid

/-- **The positive braids agree.** For every number `n` of strands the isomorphism of the two
braid groups that keeps the Artin generators carries the submonoid `Braid.positiveSubmonoid n` onto
the submonoid `Canon.BraidGroup.positiveSubmonoid n`. -/
theorem map_groupEquiv_positiveSubmonoid (n : ℕ) :
    (_root_.Braid.positiveSubmonoid n).map (Bridge.Braid.groupEquiv n).toMonoidHom =
      Canon.BraidGroup.positiveSubmonoid n := by
  rw [_root_.Braid.positiveSubmonoid, MonoidHom.map_mclosure, ← Set.range_comp]
  exact congrArg (fun f : Fin (n - 1) → Canon.BraidGroup n => Submonoid.closure (Set.range f))
    (funext Bridge.Braid.groupEquiv_σ)

/-- A braid is positive in one version exactly when the corresponding braid is positive in the
other version. -/
theorem groupEquiv_mem_positiveSubmonoid_iff {n : ℕ} (β : _root_.Braid.BraidGroup n) :
    Bridge.Braid.groupEquiv n β ∈ Canon.BraidGroup.positiveSubmonoid n ↔
      β ∈ _root_.Braid.positiveSubmonoid n := by
  rw [← map_groupEquiv_positiveSubmonoid]
  exact Submonoid.mem_map_iff_mem (Bridge.Braid.groupEquiv n).injective

/-- **The half twists agree.** For every number `n` of strands the isomorphism of the two braid
groups that keeps the Artin generators sends the Garside element `Braid.garside n` to the half
twist `Canon.BraidGroup.halfTwist n`. -/
theorem groupEquiv_garside (n : ℕ) :
    Bridge.Braid.groupEquiv n (_root_.Braid.garside n) = Canon.BraidGroup.halfTwist n := by
  rw [_root_.Braid.garside_eq_prod_ascending, map_list_prod, List.map_map,
    Canon.BraidGroup.halfTwist]
  refine congrArg List.prod (List.ext_getElem (by simp) fun k _ _ => ?_)
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply,
    map_list_prod, List.map_map]
  refine congrArg List.prod (List.ext_getElem (by simp) fun i _ _ => ?_)
  simp

end Published2.Links.Braid

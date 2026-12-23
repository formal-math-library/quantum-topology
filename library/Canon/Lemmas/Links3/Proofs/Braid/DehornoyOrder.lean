import Canon.Braid.Dehornoy
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Braid.Dehornoy

/-!
# Two forms of the Dehornoy ordering

The Dehornoy ordering is defined on the braid group `Braid.BraidGroup n` and once more on the braid
group `Canon.BraidGroup n` of some proofs. The isomorphism that keeps the Artin generators carries
the one to the other.

## Main results

* `Published3.Links.isSigmaPositiveWord_iff`: the two notions of a `σ_i`-positive word agree.
* `Published3.Links.isSigmaPositive_groupEquiv_iff`: the isomorphism keeps `σ`-positive braids.
* `Published3.Links.dehornoyLT_groupEquiv_iff`: the isomorphism keeps the Dehornoy ordering.
-/

namespace Published3.Links

open Bridge.Braid

variable {n : ℕ}

/-- The two notions of a `σ_i`-positive word agree: the letter `σ_i` occurs, its inverse does not,
and no letter has a smaller index. -/
theorem isSigmaPositiveWord_iff {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)} :
    Canon.IsSigmaPositiveWord i w ↔ Braid.IsSigmaPositiveWord i w := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun hi => ?_, fun p hp => (h p hp).1⟩, fun h p hp =>
    ⟨h.2 p hp, fun hi => ?_⟩⟩
  · simpa using (h _ hi).2 rfl
  · obtain ⟨j, _ | _⟩ := p
    · exact absurd (hi ▸ hp) h.1
    · rfl

/-- The isomorphism between the braid groups that keeps the Artin generators keeps the
`σ`-positive braids. -/
theorem isSigmaPositive_groupEquiv_iff (β : Braid.BraidGroup n) :
    (groupEquiv n β).IsSigmaPositive ↔ β.IsSigmaPositive := by
  refine exists_congr fun i => exists_congr fun w => and_congr isSigmaPositiveWord_iff ?_
  rw [← (groupEquiv n).injective.eq_iff, map_list_prod, List.map_map, Canon.BraidGroup.ofWord]
  refine Eq.congr (congrArg List.prod (List.map_congr_left fun p _ => ?_)) rfl
  obtain ⟨j, _ | _⟩ := p <;> simp

/-- The isomorphism between the braid groups that keeps the Artin generators keeps the Dehornoy
ordering. -/
theorem dehornoyLT_groupEquiv_iff (β β' : Braid.BraidGroup n) :
    Canon.BraidGroup.dehornoyLT (groupEquiv n β) (groupEquiv n β') ↔ β.DehornoyLT β' := by
  rw [Canon.BraidGroup.dehornoyLT, ← map_inv, ← map_mul, isSigmaPositive_groupEquiv_iff,
    Braid.BraidGroup.DehornoyLT]

end Published3.Links

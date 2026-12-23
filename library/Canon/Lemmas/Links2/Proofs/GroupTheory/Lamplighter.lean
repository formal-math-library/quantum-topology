/-
The relators of the lamplighter group in two versions.
-/
import Canon.Lemmas.GroupTheory.NotFinitelyPresented
import Canon.Published2.GroupTheory.Lamplighter

/-!
# The lamplighter group in two versions

The proof that the lamplighter group has no finite presentation numbers its relators.  They are the
published ones, so the two groups are isomorphic.

## Main definition

* `Published2.Links.Lamplighter.groupEquiv`: the isomorphism of the two groups.

## Main result

* `Published2.Links.Lamplighter.range_rel`
-/

namespace Published2.Links.Lamplighter

/-- The numbered relators are the published relators of the lamplighter group. -/
theorem range_rel : Set.range _root_.Lamplighter.rel = Published2.Lamplighter.relators := by
  ext r
  constructor
  · rintro ⟨_ | n, rfl⟩
    · exact .inl (pow_two _).symm
    · exact .inr ⟨n + 1, n.succ_pos, rfl⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨0, (pow_two _).symm⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
      exact ⟨n + 1, rfl⟩

/-- The two lamplighter groups are isomorphic, by an isomorphism that keeps the generators. -/
def groupEquiv : _root_.Lamplighter.Group ≃* LamplighterGroup :=
  QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure range_rel)

/-- The isomorphism of the two lamplighter groups keeps the generators. -/
theorem groupEquiv_of (i : Fin 2) : groupEquiv (PresentedGroup.of i) = PresentedGroup.of i :=
  rfl

end Published2.Links.Lamplighter

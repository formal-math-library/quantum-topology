/-
The condition on the index in the proofs and the official index of the extended Haagerup subfactor.
-/
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeavesBelowFive
import Canon.Lemmas.SmallIndexSubfactors.IndexValues
import Canon.Published2.ExtendedHaagerup.Index

/-!
# The index of the extended Haagerup subfactor

## Main statements

* `Published2.Links.ExtendedHaagerup.isExtendedHaagerupIndex_iff`: the condition of the proofs holds
  for the official index and for no other number.
* `Published2.Links.ExtendedHaagerup.ehIndex_eq`: the index of the proofs is the official one.
-/

namespace Published2.Links.ExtendedHaagerup

/-- The condition of the proofs on an index, to be a root of `X³ - 8 X² + 17 X - 5` above four,
holds exactly for the official index of the extended Haagerup subfactor. -/
theorem isExtendedHaagerupIndex_iff (D : ℝ) :
    SmallIndexSubfactors.IsExtendedHaagerupIndex D ↔ D = Published2.ExtendedHaagerup.index := by
  have h : SmallIndexSubfactors.IsExtendedHaagerupIndex Published2.ExtendedHaagerup.index :=
    ⟨lt_trans (by norm_num) SmallIndexSubfactors.extendedHaagerup_index_bounds.1,
      SmallIndexSubfactors.extendedHaagerup_index_root⟩
  exact ⟨fun hD => hD.eq h, fun hD => hD ▸ h⟩

/-- The index which the proofs take as the root above four of `X³ - 8 X² + 17 X - 5` is the official
index of the extended Haagerup subfactor. -/
theorem ehIndex_eq : SmallIndexSubfactors.ehIndex = Published2.ExtendedHaagerup.index :=
  (isExtendedHaagerupIndex_iff _).1 SmallIndexSubfactors.isExtendedHaagerupIndex_ehIndex

end Published2.Links.ExtendedHaagerup

/-
Positive subinvariant vectors: the notion of the proofs and the official one.
-/
import Canon.Lemmas.PerronFrobenius.SubInvariant
import Canon.Published2.PerronFrobenius.SubInvariant

/-!
# Subinvariant vectors

The proofs about growth rates speak of the factors for which a matrix has a subinvariant vector with
positive entries.  For the matrix without entries this is every number, and there the official
notion has no vector, because a subinvariant vector is not zero.
-/

namespace Published2.Links.LinearAlgebra.SubInvariant

/-- A number is a factor in the sense of the proofs exactly when the matrix has an official
subinvariant vector with this factor and with positive entries, or has no entries at all. -/
theorem subInvariant_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) (r : ℝ) : M.SubInvariant r ↔
    IsEmpty n ∨ ∃ w, Published2.PerronFrobenius.IsSubinvariant M r w ∧ ∀ i, 0 < w i := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine (isEmpty_or_nonempty n).imp id fun ⟨i⟩ => ⟨w, ⟨fun i => (hw i).le, fun h0 => ?_, h⟩, hw⟩
    exact (hw i).ne' (congrFun h0 i)
  · rintro (_ | ⟨w, h, hw⟩)
    · exact ⟨0, isEmptyElim, isEmptyElim⟩
    · exact ⟨w, hw, h.mulVec_le⟩

end Published2.Links.LinearAlgebra.SubInvariant

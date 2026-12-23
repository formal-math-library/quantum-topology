import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Segal conditions on the 1-uple simplicial space of a simplicial space

For a simplicial space `X`, regarded as a 1-uple simplicial space, the 1-uple Segal condition
and the 1-fold Segal condition are both the Segal condition on `X`, and the complete 1-fold
Segal condition is the complete Segal condition on `X`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable (X : SimplicialObject SSet.{u})

/-- The 1-uple simplicial space of `X` is a 1-uple Segal space exactly when `X` is a Segal
space. -/
theorem isNUpleSegal_ofSimplicial_iff :
    IsNUpleSegal (ofSimplicial.obj X) ↔ IsSegalSpace X := by
  constructor
  · intro h
    have h0 := h 0 (zeroIndex 1)
    rwa [ofSimplicial_slice] at h0
  · intro h i k
    rwa [ofSimplicial_slice]

/-- The 1-uple simplicial space of `X` is a 1-fold Segal space exactly when `X` is a Segal
space: with one direction only, the globularity condition is empty. -/
theorem isNFoldSegal_ofSimplicial_iff :
    IsNFoldSegal (ofSimplicial.obj X) ↔ IsSegalSpace X := by
  rw [IsNFoldSegal, isNUpleSegal_ofSimplicial_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro i k l
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [ofSimplicial_freeze_map]
  exact isWeakEquivalence_id _

/-- The 1-uple simplicial space of `X` is a complete 1-fold Segal space exactly when `X` is a
complete Segal space. -/
theorem isCompleteNFoldSegal_ofSimplicial_iff :
    IsCompleteNFoldSegal (ofSimplicial.obj X) ↔ IsCompleteSegalSpace X := by
  rw [IsCompleteNFoldSegal, isNFoldSegal_ofSimplicial_iff]
  constructor
  · rintro ⟨-, -, h⟩
    have h0 := h 0 (zeroIndex 1)
    rwa [ofSimplicial_slice] at h0
  · intro h
    refine ⟨h.1, fun k => h.1.1 (k 0).len, fun i k => ?_⟩
    rwa [ofSimplicial_slice]

end NUpleSimplicialSpace

end HigherCat

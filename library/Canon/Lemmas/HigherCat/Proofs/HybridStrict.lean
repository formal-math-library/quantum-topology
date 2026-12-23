/-
The discreteness condition and strictly discrete models.
-/
import Canon.HigherCat.Hybrid.Witnesses.Strict
import Canon.Lemmas.HigherCat.HybridDiscrete

/-!
# The discreteness condition and strictly discrete models

Calaque and Scheimbauer ask in Definition 2.7 that the diagram behind a `0` be a discrete space
viewed as a constant diagram.  `HigherCat.SatisfiesSC` asks for this up to weak equivalence, and an
n-uple simplicial space with this property is levelwise weakly equivalent to one with the strict
property.

## Main result

* `HigherCat.satisfiesSC_iff_exists_iso_const`: the strict form of the condition.
-/

open CategoryTheory Opposite SSet

universe u

namespace HigherCat

variable {n : ℕ}

/-- **The strict discreteness condition.**  An n-uple simplicial space satisfies the discreteness
condition at a place exactly when it has a levelwise weak equivalence to one for which the diagrams
behind the `0` at this place are constant diagrams at sets. -/
theorem satisfiesSC_iff_exists_iso_const (X : NUpleSimplicialSpace.{u} n) (j : Fin n) :
    SatisfiesSC X j ↔ ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
        Nonempty ((freezeFunctor j k).op ⋙ Y ≅ NUpleSimplicialSpace.const n (discrete.obj S)) := by
  constructor
  · intro h
    obtain ⟨Y, φ, hφ, hY⟩ := exists_strict_of_satisfiesSC (s := {j}) (by simpa using h)
    exact ⟨Y, φ, hφ, hY j (by simp)⟩
  · rintro ⟨Y, φ, hφ, hY⟩
    exact (satisfiesSC_iff_of_isWeakEquivalence j φ hφ).2 (SatisfiesSC.of_iso hY)

end HigherCat

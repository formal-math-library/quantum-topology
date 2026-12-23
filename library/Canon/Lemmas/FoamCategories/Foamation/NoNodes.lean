/-
Foamations of gl_m without nodes.
-/
import Canon.Lemmas.FurtherTheory.Foamation.Graded

/-!
# Foamations of `gl_m` for `m ≤ 1`

* `FoamCat.respectsRelations_of_le_one`: without nodes there are no relations to respect.
* `FoamCat.exists_isFoamation_of_le_one`: the foams of diagrams give a foamation.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory KacMoody

noncomputable section

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ) {m : ℕ}

/-- Without nodes there are no relations to respect. -/
theorem respectsRelations_of_le_one (hm : m ≤ 1) : RespectsRelations k n m := by
  have : IsEmpty (Fin (m - 1)) := ⟨fun i => by have := i.isLt; omega⟩
  intro mu x y ρ _ _ h _
  simp [coreRel, extendedRel] at h

/-- Without nodes the foams of diagrams give a foamation. -/
theorem exists_isFoamation_of_le_one (hm : m ≤ 1) :
    ∃ Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n), IsFoamation n Φ :=
  ⟨_, (respectsRelations_of_le_one k n hm).isFoamation⟩

end FoamCat

end

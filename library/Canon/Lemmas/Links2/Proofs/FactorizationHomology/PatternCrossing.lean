import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Dictionary
import Canon.Lemmas.CoendAlgebra.PatternProduct
import Canon.Lemmas.Links2.Proofs.Category.CoendAlgebra
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.GluingPattern
import Canon.Published2.PatternCrossing

/-!
# The crossings of the handles of a gluing pattern

The proofs have their own forms of the braids of the linked and of the nested crossing, and of the
statement that a map is the crossing that a gluing pattern prescribes for two handles.

## Main results

* `Published2.Links.FactorizationHomology.linkedComponent_eq`,
  `Published2.Links.FactorizationHomology.nestedComponent_eq`: the braids are the official ones.
* `Published2.Links.FactorizationHomology.isCrossing_iff`: the crossing that the proofs prescribe
  for two handles is the official one.
-/

open CategoryTheory MonoidalCategory
open Published2.Links.Category (toCoendAlgebra)

universe v u

namespace Published2.Links.FactorizationHomology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The braid of the linked crossing** is the official one. -/
theorem linkedComponent_eq (V W : C) [HasRightDual V] [HasRightDual W] :
    Canon.linkedComponent V W = PatternCrossing.linkedBraid W V :=
  rfl

/-- **The braid of the nested crossing** is the official one. -/
theorem nestedComponent_eq (V W : C) [HasRightDual V] [HasRightDual W] :
    Canon.nestedComponent V W = PatternCrossing.nestedBraid W V :=
  rfl

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ}

/-- **The crossing of two handles.**  For handles in the order of their numbers the map that the
proofs call the crossing is the official one; in the opposite order it is the inverse of that
one. -/
theorem isCrossing_iff (P : Canon.GluingPattern n) (F : Canon.CoendAlgebra C) (i j : Fin n)
    (X : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt) :
    P.IsCrossing F i j X ↔
      (∃ h : i < j, X = PatternCrossing.crossing (patternEquiv P) (toCoendAlgebra F) h) ∨
        ∃ h : j < i,
          X ≫ PatternCrossing.crossing (patternEquiv P) (toCoendAlgebra F) h = 𝟙 (F.pt ⊗ F.pt) := by
  let c : Fin n → Fin n → (F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt) := fun i j => (patternEquiv P).crossing
    (toCoendAlgebra F).linkedCrossing (toCoendAlgebra F).nestedCrossing i j
  have hc : ∀ {i j : Fin n}, i ≠ j → P.IsCrossing F i j (c i j) := fun h => by
    have := FactorizationHomology.Bridge.isCrossing_crossing (toCoendAlgebra F) (patternEquiv P) h
    rwa [show FactorizationHomology.Bridge.ofPattern (patternEquiv P) = P from
      patternEquiv.symm_apply_apply P] at this
  have hinv : ∀ {i j : Fin n}, i ≠ j → c i j ≫ c j i = 𝟙 (F.pt ⊗ F.pt) := fun h =>
    GluingPattern.crossing_comp_crossing (toCoendAlgebra F) (patternEquiv P) h
  rcases lt_trichotomy i j with h | rfl | h
  · refine ⟨fun hX => .inl ⟨h, hX.unique (hc h.ne)⟩, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨h', _⟩)
    · exact hc h.ne
    · exact absurd h' h.not_gt
  · simp [Canon.GluingPattern.IsCrossing, Canon.GluingPattern.IsLinked,
      Canon.GluingPattern.IsNested, Canon.GluingPattern.IsUnlinked, (P.lt i).le]
  · refine ⟨fun hX => .inr ⟨h, hX.unique (hc h.ne') ▸ hinv h.ne'⟩, ?_⟩
    rintro (⟨h', _⟩ | ⟨_, hX⟩)
    · exact absurd h' h.not_gt
    · have hX' : X ≫ c j i = 𝟙 (F.pt ⊗ F.pt) := hX
      rw [← Category.comp_id X, ← hinv h.ne, ← Category.assoc, hX', Category.id_comp]
      exact hc h.ne'

end Published2.Links.FactorizationHomology

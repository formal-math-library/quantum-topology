import Canon.Lemmas.CharacterVariety.FreeGroupReduced
import Canon.Lemmas.CharacterVariety.QuadraticWord.Relator
import Canon.Lemmas.Links3.Proofs.CharacterVariety.PresentedRepRing
import Canon.Published3.Surface.HandlebodyMap
import Canon.Published3.Surface.QuadraticWord

/-!
# Quadratic words and surface groups

The quadratic words, their factors and their systems of generators are the official ones, and so is
the map from a surface group to the free group of a handlebody.  The equations of the `SL₂`
representations of the group of a quadratic word generate the official ideal.

## Main results

* `Published3.Links.QuadraticWords.surfaceGroupToFreeGroup_eq`
* `Published3.Links.QuadraticWords.factorEquiv`, `word_eq`, `quadraticWord_eq`,
  `isQuadraticSystem_iff`
* `Published3.Links.QuadraticWords.span_quadraticEquations`
-/

namespace Published3.Links.QuadraticWords

open _root_.CharacterVariety

/-- **The map to a handlebody.**  The map from the surface group of genus `n` to the free group of
rank `n` is the official one. -/
theorem surfaceGroupToFreeGroup_eq (n : ℕ) : surfaceGroupToFreeGroup n = surfaceToHandlebody n :=
  rfl

variable {α : Type*}

/-- A factor of a quadratic word, a commutator or a square, as an official one. -/
def factorEquiv : QuadraticFactor α ≃ (α × α) ⊕ α where
  toFun
    | .comm a b => .inl (a, b)
    | .sq c => .inr c
  invFun
    | .inl p => .comm p.1 p.2
    | .inr c => .sq c
  left_inv f := by cases f <;> rfl
  right_inv f := by rcases f with _ | _ <;> rfl

/-- **Quadratic words.**  The word of a list of factors is the official one. -/
theorem quadraticWord_eq (l : List (QuadraticFactor α)) :
    CharacterVariety.quadraticWord l = Published3.quadraticWord (l.map factorEquiv) := by
  rw [CharacterVariety.quadraticWord, Published3.quadraticWord, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun f _ => ?_)
  cases f with
  | comm a b => rfl
  | sq c => exact (sq _).symm

/-- **Factors of quadratic words.**  The word of a factor is the official word of the list of this
one factor. -/
theorem word_eq (f : QuadraticFactor α) : f.word = Published3.quadraticWord [factorEquiv f] := by
  rw [← List.map_singleton, ← quadraticWord_eq]
  exact (mul_one _).symm

/-- **Quadratic systems.**  A list of factors uses every generator exactly once exactly when the
official list does. -/
theorem isQuadraticSystem_iff (l : List (QuadraticFactor α)) :
    CharacterVariety.IsQuadraticSystem l ↔
      Published3.UsesEachGeneratorOnce (l.map factorEquiv) := by
  have hs : ∀ f : QuadraticFactor α,
      f.support = Sum.elim (fun p => [p.1, p.2]) (fun c => [c]) (factorEquiv f) := fun f => by
    cases f <;> rfl
  have hl : l.flatMap QuadraticFactor.support = (l.map factorEquiv).flatMap
      (Sum.elim (fun p => [p.1, p.2]) fun c => [c]) := by
    rw [List.flatMap_map]
    exact congrArg (l.flatMap ·) (funext hs)
  refine and_congr (hl ▸ Iff.rfl) (forall_congr' fun a => ?_)
  rw [hl, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x, y⟩ | c, h, ha⟩
    · obtain rfl | rfl : a = x ∨ a = y := by simpa using ha
      exacts [.inr ⟨y, .inl h⟩, .inr ⟨x, .inr h⟩]
    · obtain rfl : a = c := by simpa using ha
      exact .inl h
  · rintro (h | ⟨y, h | h⟩)
    exacts [⟨_, h, by simp⟩, ⟨_, h, by simp⟩, ⟨_, h, by simp⟩]

/-- **Equations of quadratic words.**  The determinants of the generators and three entries of the
matrix of a quadratic word generate the official ideal of the representation scheme of its group. -/
theorem span_quadraticEquations (k : Type*) [CommRing k] [DecidableEq α]
    (l : List (QuadraticFactor α)) :
    Ideal.span (Set.range (quadraticEquations k l)) =
      Published3.CharacterVariety.representationIdeal k 2
        {Published3.quadraticWord (l.map factorEquiv)} := by
  rw [← span_presentedRelations_quadraticWord, quadraticWord_eq,
    RepresentationEquations.span_presentedRelations]

end Published3.Links.QuadraticWords

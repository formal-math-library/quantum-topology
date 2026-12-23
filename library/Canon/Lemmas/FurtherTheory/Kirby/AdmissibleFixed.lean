/-
Classes fixed by the identity diagrams are admissible.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.FurtherTheory.Kirby.ArcLabels

/-!
# Morphisms of handlebodies are classes of admissible diagrams

The identity diagram of pairs is admissible and stacking with it closes every undotted arc at the
ends, so a diagram whose class the identity diagrams fix on both sides is admissible.
-/

open CategoryTheory

open Kirby KirbyDiagram

namespace FurtherTheory.KirbyArcs

open KirbyTangleCat

variable {α : Type*}

theorem arcLabels_idDiagramOne (x y : List α) :
    arcLabels idDiagramOne x y ↔ Paired 1 x ∧ Paired 1 y :=
  arcLabels_identityPair x y

/-- The arcs of the identity diagram join the ends of each pair in each row, and nothing more. -/
theorem arcLabels_idDiagram : ∀ (s : ℕ) (x y : List α),
    arcLabels (idDiagram s) x y ↔ Paired s x ∧ Paired s y
  | 0, x, y => ⟨fun ⟨e, h⟩ => ⟨List.eq_nil_of_length_eq_zero h,
      e.symm.trans (List.eq_nil_of_length_eq_zero h)⟩,
      fun ⟨hx, hy⟩ => ⟨hx.trans hy.symm, by simp [show x = [] from hx]⟩⟩
  | s + 1, x, y => by
    constructor
    · rintro ⟨x₁, x₂, y₁, y₂, rfl, rfl, h, h'⟩
      obtain ⟨hx, hy⟩ := (arcLabels_idDiagram s x₁ y₁).1 h
      obtain ⟨⟨x', c, rfl, hx'⟩, y', d, rfl, hy'⟩ := (arcLabels_idDiagramOne _ _).1 h'
      obtain rfl : x' = [] := hx'
      obtain rfl : y' = [] := hy'
      exact ⟨⟨x₁, c, rfl, hx⟩, y₁, d, rfl, hy⟩
    · rintro ⟨⟨x', c, rfl, hx⟩, y', d, rfl, hy⟩
      exact ⟨x', _, y', _, rfl, rfl, (arcLabels_idDiagram s x' y').2 ⟨hx, hy⟩,
        (arcLabels_idDiagramOne _ _).2 ⟨⟨[], c, rfl, rfl⟩, [], d, rfl, rfl⟩⟩

/-- The identity diagram is admissible. -/
theorem isAdmissible_idDiagram (s : ℕ) : IsAdmissible (idDiagram s) :=
  isAdmissible_iff_paired.2 (arcLabels_idDiagram s)

/-- Stacking identity diagrams on both sides of any diagram gives an admissible one. -/
theorem isAdmissible_closedOff {g h : ℕ} (T : KirbyDiagram (2 * g) (2 * h)) :
    IsAdmissible ((idDiagram g).comp (T.comp (idDiagram h))) := by
  refine isAdmissible_iff_paired.2 fun x y => ?_
  constructor
  · rintro ⟨z, h₁, w, -, h₂⟩
    exact ⟨((arcLabels_idDiagram g x z).1 h₁).1, ((arcLabels_idDiagram h w y).1 h₂).2⟩
  · rintro ⟨hx, hy⟩
    exact ⟨_, (arcLabels_idDiagram g x _).2 ⟨hx, paired_replicate 0 g⟩, _,
      arcLabels_replicate 0 T, (arcLabels_idDiagram h _ y).2 ⟨paired_replicate 0 h, hy⟩⟩

/-- A diagram whose class the identity diagrams fix on both sides is admissible. -/
theorem isAdmissible_of_fixed {g h : ℕ} {T : KirbyDiagram (2 * g) (2 * h)}
    (e : idClass g ≫ homMk T ≫ idClass h = homMk T) : IsAdmissible T := by
  have e' : homMk ((idDiagram g).comp (T.comp (idDiagram h))) = homMk T := by
    rw [homMk_comp, homMk_comp]
    exact e
  exact (isAdmissible_iff (Quotient.exact e')).1 (isAdmissible_closedOff T)

/-- Every diagram of the tangle of a morphism of handlebodies is admissible. -/
theorem isAdmissible_of_tangle {g h : ℕ} (f : (HandlebodyCat.mk g) ⟶ ⟨h⟩)
    {T : KirbyDiagram (2 * g) (2 * h)} (e : homMk T = HandlebodyCat.tangle f) :
    IsAdmissible T :=
  isAdmissible_of_fixed (by
    rw [e, HandlebodyCat.tangle_comp_idClass f, HandlebodyCat.idClass_comp_tangle f])

/-- The morphism of a diagram is the class of an admissible one. -/
theorem exists_isAdmissible_tangle {g h : ℕ} (f : (HandlebodyCat.mk g) ⟶ ⟨h⟩) :
    ∃ T : KirbyDiagram (2 * g) (2 * h), IsAdmissible T ∧ homMk T = HandlebodyCat.tangle f :=
  (homMk_surjective (HandlebodyCat.tangle f)).elim fun T e =>
    ⟨T, isAdmissible_of_tangle f e, e⟩

end FurtherTheory.KirbyArcs

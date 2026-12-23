/-
Functors that are linear in each variable, on the annular Bar-Natan category.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Annular
import Canon.Lemmas.StatementNotions.KirbyComplexColours.MatExtension
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Multilinear functors on the annular Bar-Natan category

The annular Bar-Natan category consists of the formal finite sums of shifted tensor powers of the
essential circle. So a functor of tuples of its objects, with bigraded modules as values, that is
linear in each variable is the same, up to isomorphism, as such a functor of tuples of these
powers.

## Main results

* `FoamCat.KirbyColour.MultilinearFunctor.exists_annularExtension`: the one extension.
* `FoamCat.KirbyColour.MultilinearFunctor.exists_eq_annularRestriction`: the restriction.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [CommRing k]

/-- Linearity in each variable, one degree at a time. -/
private theorem linear_iff {C : Type*} [Category C] [Preadditive C] [Linear k C] {β : Type}
    (F : (Fin n → C) ⥤ GradedObject β (ModuleCat.{0} k)) :
    (∀ (i : Fin n) (X : {j : Fin n // j ≠ i} → C) {A B : C} (c : k) (f g : A ⟶ B) (p : β),
      (Prod.sectR X C ⋙ colourInsert i ⋙ F).map (c • f + g) p =
        c • (Prod.sectR X C ⋙ colourInsert i ⋙ F).map f p +
          (Prod.sectR X C ⋙ colourInsert i ⋙ F).map g p) ↔
    ∀ (p : β) (i : Fin n) (X : {j : Fin n // j ≠ i} → C),
      (Prod.sectR X C ⋙ colourInsert i ⋙ F ⋙ GradedObject.eval p).Additive ∧
        (Prod.sectR X C ⋙ colourInsert i ⋙ F ⋙ GradedObject.eval p).Linear k := by
  refine ⟨fun h p i X => ?_, fun h i X A B c f g p => ?_⟩
  · have hadd : ∀ {A B : C} (f g : A ⟶ B),
        (Prod.sectR X C ⋙ colourInsert i ⋙ F).map (f + g) p =
          (Prod.sectR X C ⋙ colourInsert i ⋙ F).map f p +
            (Prod.sectR X C ⋙ colourInsert i ⋙ F).map g p := fun f g => by
      have := h i X (1 : k) f g p
      rwa [one_smul, one_smul] at this
    refine ⟨⟨fun {A B f g} => hadd f g⟩, ⟨fun {A B} f c => ?_⟩⟩
    have h0 : (Prod.sectR X C ⋙ colourInsert i ⋙ F).map (0 : A ⟶ B) p = 0 := by
      have := hadd (0 : A ⟶ B) 0
      rwa [add_zero, left_eq_add] at this
    have := h i X c f 0 p
    rwa [add_zero, h0, add_zero] at this
  · have := (h p i X).1
    have := (h p i X).2
    have e := (Prod.sectR X C ⋙ colourInsert i ⋙ F ⋙ GradedObject.eval p).map_add
      (f := c • f) (g := g)
    rwa [Functor.map_smul] at e

namespace MultilinearFunctor

/-- **A multilinear functor of tuples of shifted tensor powers of the essential circle extends to
tuples of objects of the annular Bar-Natan category**, the formal finite sums of these powers: there
is a functor `Ψ` that is linear in each variable, the others being fixed, and agrees with `Φ` on
sums with one term, and every such functor is isomorphic to `Ψ`. -/
theorem exists_annularExtension (Φ : MultilinearFunctor k n) :
    ∃ Ψ : (Fin n → AnnularBarNatan k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      (∀ p i X, (Prod.sectR X _ ⋙ colourInsert i ⋙ Ψ ⋙ GradedObject.eval p).Additive ∧
        (Prod.sectR X _ ⋙ colourInsert i ⋙ Ψ ⋙ GradedObject.eval p).Linear k) ∧
      Nonempty ((Functor.pi fun _ => Mat_.embedding (ShiftedDottedTL k)) ⋙ Ψ ≅ Φ.toFunctor) ∧
      ∀ Ψ' : (Fin n → AnnularBarNatan k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
        (∀ p i X, (Prod.sectR X _ ⋙ colourInsert i ⋙ Ψ' ⋙ GradedObject.eval p).Additive) →
        Nonempty ((Functor.pi fun _ => Mat_.embedding (ShiftedDottedTL k)) ⋙ Ψ' ≅ Φ.toFunctor) →
        Nonempty (Ψ' ≅ Ψ) := by
  have h := fun p => linear_iff_exists_matExtension.1 ((linear_iff Φ.toFunctor).1 Φ.map_smul_add p)
  choose G hG e using h
  refine ⟨Functor.pi' G, hG, ⟨NatIso.pi' fun p => (e p).some⟩, fun Ψ' hΨ' ⟨e'⟩ => ?_⟩
  have key : ∀ p, Nonempty (Ψ' ⋙ GradedObject.eval p ≅ G p) := fun p =>
    KirbyComplexes.nonempty_iso_of_mat (additiveInEach_of_lines (hΨ' p))
      (additiveInEach_of_lines fun i X => (hG p i X).1)
      (Functor.isoWhiskerRight e' (GradedObject.eval p) ≪≫ (e p).some.symm)
  exact ⟨NatIso.pi' fun p => (key p).some⟩

/-- **On tuples of shifted tensor powers of the essential circle a multilinear functor on the
annular Bar-Natan category is a multilinear functor.** -/
theorem exists_eq_annularRestriction
    (Ψ : (Fin n → AnnularBarNatan k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k))
    (hΨ : ∀ p i X, (Prod.sectR X _ ⋙ colourInsert i ⋙ Ψ ⋙ GradedObject.eval p).Additive ∧
      (Prod.sectR X _ ⋙ colourInsert i ⋙ Ψ ⋙ GradedObject.eval p).Linear k) :
    ∃ Φ : MultilinearFunctor k n,
      Φ.toFunctor = (Functor.pi fun _ => Mat_.embedding (ShiftedDottedTL k)) ⋙ Ψ :=
  ⟨⟨_, (linear_iff _).2 fun p => linear_iff_exists_matExtension.2
    ⟨Ψ ⋙ GradedObject.eval p, hΨ p, ⟨Iso.refl _⟩⟩⟩, rfl⟩

end MultilinearFunctor

end FoamCat.KirbyColour

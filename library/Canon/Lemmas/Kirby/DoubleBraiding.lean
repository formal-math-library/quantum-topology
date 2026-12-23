/-
The double braiding of relative cobordisms.
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor
import Canon.Lemmas.FurtherTheory.HandleSlide.Crossing
import Canon.Lemmas.FurtherTheory.HandleSlide.NotSymmetric
import Canon.Lemmas.Kirby.Handlebody.HandleAxioms
import Mathlib.CategoryTheory.Retract

/-!
# The double braiding of relative cobordisms

The braiding of relative cobordisms is as far from a symmetry as it can be: the identity cobordisms
of two surfaces that pass once round each other form an identity cobordism only if one of the
surfaces is a disc.  For two punctured tori this is seen on the fundamental group, and the punctured
torus is a retract of every other surface.

## Main results

* `Kirby.braiding_comp_braiding_eq_id_iff`
-/

open CategoryTheory MonoidalCategory

namespace Kirby

open HandlebodyCat

/-- The ball is a retract of every handlebody, and the handlebody of genus one is a retract of every
handlebody but the ball. -/
theorem HandlebodyCat.nonempty_retract (n : ℕ) :
    Nonempty (Retract (𝟙_ HandlebodyCat) (mk n)) ∧ Nonempty (Retract one (mk (n + 1))) := by
  have h : Nonempty (Retract (𝟙_ HandlebodyCat) (mk n)) := by
    induction n with
    | zero => exact ⟨.refl _⟩
    | succ n ih =>
      obtain ⟨r⟩ := ih
      exact ⟨⟨r.i ≫ (ρ_ (mk n)).inv ≫ mk n ◁ unitHandle,
        mk n ◁ counitHandle ≫ (ρ_ (mk n)).hom ≫ r.r, by
          simp [← whiskerLeft_comp_assoc, unitHandle_counit]⟩⟩
  obtain ⟨r⟩ := h
  exact ⟨⟨r⟩, ⟨⟨(λ_ one).inv ≫ r.i ▷ one, r.r ▷ one ≫ (λ_ one).hom, by
    simp [← comp_whiskerRight_assoc]⟩⟩⟩

/-- **The braiding of relative cobordisms is no symmetry**: two surfaces that pass once round each
other form an identity cobordism exactly when one of them is a disc. -/
theorem braiding_comp_braiding_eq_id_iff {X Y : CobordismCat} :
    (cobordismBraided.braiding X Y).hom ≫ (cobordismBraided.braiding Y X).hom = 𝟙 (X ⊗ Y) ↔
      X = 𝟙_ CobordismCat ∨ Y = 𝟙_ CobordismCat := by
  constructor
  · intro h
    by_contra! hXY
    have key : ∀ Z : CobordismCat, Z ≠ 𝟙_ CobordismCat →
        Nonempty (Retract (boundaryFunctor.obj one) Z) := fun Z hZ => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hZ
      exact (nonempty_retract n).2.map fun r => r.map boundaryFunctor.toFunctor
    obtain ⟨⟨r⟩, ⟨s⟩⟩ := And.intro (key X hXY.1) (key Y hXY.2)
    refine (FurtherTheory.isCobordismBraiding_iff.1
      (isCobordismBraiding_exchangeCobordism 1 1)).comp_self_ne ?_
    change (β_ (boundaryFunctor.obj one) (boundaryFunctor.obj one)).hom ≫
      (β_ (boundaryFunctor.obj one) (boundaryFunctor.obj one)).hom = 𝟙 _
    calc _ = (r.i ⊗ₘ s.i) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (r.r ⊗ₘ s.r) := by
          simp only [Category.assoc, BraidedCategory.braiding_naturality_assoc,
            tensorHom_comp_tensorHom, r.retract, s.retract, id_tensorHom_id, Category.comp_id]
      _ = 𝟙 _ := by
          rw [h, Category.id_comp, tensorHom_comp_tensorHom, r.retract, s.retract, id_tensorHom_id]
  · rintro (rfl | rfl) <;> simp

end Kirby

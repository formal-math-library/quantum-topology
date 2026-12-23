/-
Relative cobordisms form a braided monoidal category.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Naturality
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of relative cobordisms

The exchanges of handles are a braiding of the monoidal category of relative cobordisms.

## Main results

* `FurtherTheory.exists_braidedCategory`: the braided monoidal category.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions

noncomputable section

namespace FurtherTheory

open RelativeCobordismCat

variable {A B : RelativeCobordismCat}

/-- The exchange of two blocks of handles is invertible. -/
theorem IsExchange.isIso {n a s t : ℕ} {c : of n ⟶ of n} (hc : IsExchange n a s t c) : IsIso c := by
  obtain ⟨φ, h, rfl⟩ := hc
  have key : ∀ {φ : standardSurface n ≃ₜ standardSurface n} (hφ : FixesRim φ),
      CobordismClass.comp (CobordismClass.mk (Cobordism.mappingCylinder φ hφ))
        (CobordismClass.mk (Cobordism.mappingCylinder φ.symm hφ.symm)) =
          CobordismClass.mk (Cobordism.identity n) := fun {φ} hφ => by
    rw [CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder hφ hφ.symm)]
    have e : φ.trans φ.symm = Homeomorph.refl _ := φ.self_trans_symm
    simp only [e]
    exact Quot.sound Cobordism.equivalent_mappingCylinder_refl
  exact ⟨CobordismClass.mk (Cobordism.mappingCylinder φ h.fixesRim), key h.fixesRim,
    key h.fixesRim.symm⟩

/-- Exchanges of handles exist and are invertible. -/
theorem exists_isHandleExchange (A B : RelativeCobordismCat) :
    ∃ β : A ⊗ B ≅ B ⊗ A, IsHandleExchange A B β.hom := by
  have hn : ∀ x y : ℕ, 0 + x + y ≤ x + y := fun x y => by omega
  obtain ⟨c, hc⟩ : ∃ c : A ⊗ B ⟶ A ⊗ B, IsExchange (A ⊗ B : RelativeCobordismCat) 0 A B c :=
    exists_isExchange (hn A B)
  have : IsIso c := hc.isIso
  exact ⟨asIso c ≪≫ eqToIso (tensor_comm A B), c, hc, rfl⟩

/-- **Relative cobordisms form a braided monoidal category**, in which the braiding exchanges the
handles, the first factor passing in front. -/
theorem exists_braidedCategory : ∃ _ : BraidedCategory RelativeCobordismCat,
    ∀ A B : RelativeCobordismCat, IsHandleExchange A B (β_ A B).hom := by
  choose β hβ using exists_isHandleExchange
  refine ⟨{
    braiding := β
    braiding_naturality_right := fun X {Y Z} f => ?_
    braiding_naturality_left := fun {X Y} f Z => ?_
    hexagon_forward := fun X Y Z => ?_
    hexagon_reverse := fun X Y Z => ?_ }, hβ⟩
  · rw [← id_tensorHom, ← tensorHom_id]
    exact (hβ X Y).naturality (𝟙 X) f (hβ X Z)
  · rw [← id_tensorHom, ← tensorHom_id]
    exact (hβ X Z).naturality f (𝟙 Z) (hβ Y Z)
  · exact IsHandleExchange.hexagon_forward (hβ X Y) (hβ X Z) (hβ X (Y ⊗ Z))
  · exact IsHandleExchange.hexagon_reverse (hβ Y Z) (hβ X Z) (hβ (X ⊗ Y) Z)

end FurtherTheory

end

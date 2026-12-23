import Canon.FurtherTheory.MonoidalBimodule
import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.ProductBimodule

/-!
# Witt equivalences as monoidal bimodules

A Witt equivalence over `E` from `A` to `B` is a monoidal bimodule over `A` and `B`: all functors
out of a multifusion category are right exact.

## Main results

* `TensorCat.IsWittEquivalenceOver.exists_monoidalBimodule`: the bimodule.
-/

universe w v v₁ u u₁

namespace TensorCat.IsWittEquivalenceOver

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherTheory
  FurtherTheorems.SymmetricCentre

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] {C : LinearMonoidalCat.{w, v, u} k} {eA : E ⥤ A} [eA.Monoidal] {eB : E ⥤ B}
  [eB.Monoidal] {L : A ⥤ DrinfeldCenter C} [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal]
  {α : eB ⋙ R ≅ eA ⋙ L}

/-- A Witt equivalence from `A` to `B` is a monoidal bimodule over `A` and `B`. -/
theorem exists_monoidalBimodule (hA : IsMultifusion k A) (hB : IsMultifusion k B)
    (h : IsWittEquivalenceOver k eA eB L R α) :
    ∃ (S : MonoidalRightModule k A C) (T : MonoidalBimodule (braiding := ‹BraidedCategory B›) B S),
      S.functor = L ∧
        @MonoidalRightModule.functor k _ B _ _ _ _ (reverseBraiding B) C T.toMonoidalRightModule =
          R := by
  have := h.isMultifusion
  have : L.Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (h.linear_left.1.map_add (f := f) (g := g))⟩
  have : R.Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (h.linear_right.1.map_add (f := f) (g := g))⟩
  have hL : L.Linear k :=
    ⟨fun f r => DrinfeldCenter.hom_ext (h.linear_left.2.map_smul f r)⟩
  have hR : R.Linear k :=
    ⟨fun f r => DrinfeldCenter.hom_ext (h.linear_right.2.map_smul f r)⟩
  let S : MonoidalRightModule k A C :=
    { functor := L
      additive := inferInstance
      linear := hL
      preservesFiniteColimits := preservesFiniteColimits_center L
      braided := Functor.LaxBraided.braided }
  exact ⟨S,
    { functor := R
      additive := inferInstance
      linear := hR
      preservesFiniteColimits := preservesFiniteColimits_center R
      braided := h.braided_right
      centralize := fun b a => h.centralize a b }, rfl, rfl⟩

end TensorCat.IsWittEquivalenceOver

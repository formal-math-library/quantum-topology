import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Restriction
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Published2.CentralAlg.Restriction

/-!
# Restriction of central algebras along braided functors

A central algebra over the braided tensor categories `A₁` and `B` is restricted along a braided
functor from a category `A` to `A₁`. The proofs describe a central algebra by two functors to its
centre, one from `A₁` and one from `B`, and restrict the first one,
`BraidedDualizability.Objects.restrictSource`. Officially it has one functor on pairs.

## Main results

* `Published2.Links.CentralRestriction.algBack_restrictSource`: the restrictions agree.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open Canon.Bridge.PrTensorCells

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Published2.Links.CentralRestriction

section Monoidal

variable {W : Type u₁} [Category.{v₁} W] [MonoidalCategory W] {X : Type u₂} [Category.{v₂} X]
  [MonoidalCategory X] {Y : Type u₃} [Category.{v₃} Y] [MonoidalCategory Y] {Z : Type u₄}
  [Category.{v₄} Z] [MonoidalCategory Z] [BraidedCategory Z]

/-- The two ways to restrict a product of two monoidal functors in the first variable have the same
monoidal structure. -/
theorem monoidal_eq (F : W ⥤ X) [F.Monoidal] (L : X ⥤ Z) [L.Monoidal] (R : Y ⥤ Z) [R.Monoidal] :
    (inferInstance : ((F ⋙ L).prod R ⋙ tensor Z).Monoidal) =
      (inferInstance : (F.prod (𝟭 Y) ⋙ L.prod R ⋙ tensor Z).Monoidal) := by
  refine Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext ?_ ?_)
  · change ε ((F ⋙ L).prod R ⋙ tensor Z) = ε (F.prod (𝟭 Y) ⋙ L.prod R ⋙ tensor Z)
    suffices h : (ε L ≫ L.map (ε F)) ⊗ₘ ε R = (ε L ⊗ₘ ε R) ≫ L.map (ε F) ▷ R.obj (𝟙_ Y) by
      simpa [Functor.LaxMonoidal.comp_ε]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  · funext x y
    change μ ((F ⋙ L).prod R ⋙ tensor Z) x y = μ (F.prod (𝟭 Y) ⋙ L.prod R ⋙ tensor Z) x y
    suffices h : (μ L (F.obj x.1) (F.obj y.1) ≫ L.map (μ F x.1 y.1)) ⊗ₘ μ R x.2 y.2 =
        (μ L (F.obj x.1) (F.obj y.1) ⊗ₘ μ R x.2 y.2) ≫ L.map (μ F x.1 y.1) ▷ R.obj (x.2 ⊗ y.2) by
      simp [Functor.LaxMonoidal.comp_μ, h]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

end Monoidal

attribute [local instance] brBraided

variable {k : Type u} [Field k] {A A₁ B : PrTensor.BrTensCat k}

/-- Central algebras with the same functor and the same monoidal structure are equal. -/
theorem centralAlg_eq {T : PrTensor.TensCat k} {K : A.carrier × B.bop.carrier ⥤ Center T.carrier}
    {m m' : K.Monoidal} (h : m = m') (h₁) (h₁') (h₂) :
    @PrTensor.CentralAlg.mk k _ A B T K m h₁ h₂ =
      @PrTensor.CentralAlg.mk k _ A B T K m' h₁' h₂ := by
  subst h
  rfl

/-- **The restrictions agree** for every central algebra of the proofs and every cocontinuous linear
braided functor `F`: the official central algebra of the restricted one is the official
restriction. -/
theorem algBack_restrictSource (C : Canon.CentralAlgebra (br A₁) (br B))
    (F : A.carrier ⥤ A₁.carrier) [hb : F.Braided] (hF : PrTensor.IsCocontinuousLinear k F) :
    algBack (@BraidedDualizability.Objects.restrictSource k _ (br A) (br A₁) (br B) C F hb
        ⟨hF.1, hF.2.1, hF.2.2⟩) =
      Published2.CentralAlg.restrictLeft (algBack C) F hF :=
  letI L : A₁.carrier ⥤ Center (tensBack C.toTensorCat).carrier := C.central.left
  letI R : B.bop.carrier ⥤ Center (tensBack C.toTensorCat).carrier := C.central.right
  letI : L.Monoidal := C.central.leftBraided.toMonoidal
  letI : R.Monoidal := C.central.rightMonoidal
  centralAlg_eq (monoidal_eq F L R) _ _ _

end Published2.Links.CentralRestriction

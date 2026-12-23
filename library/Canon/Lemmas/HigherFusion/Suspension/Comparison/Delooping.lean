/-
The multiplication cells at the inclusion of a delooping.
-/
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Interchange
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Opposite

/-!
# The multiplication cells at the inclusion of a delooping

For a braided `C` the inclusion of its delooping sends `X` to the functor `c ↦ c ⊗ X`. The
product of the values at `X` and `Y` followed by the multiplication is the multiplication followed
by the value at `X ⊗ Y`; the laws of these cells are written here in `C`, where the composites
`f, f'` and `g, g'` are compared by the interchange of the forward braiding.

## Main definitions and results

* `HigherFusion.Suspension.inclusionNat`: the cell, with `inclusionNat_naturality`,
  `inclusionNat_id` and `inclusionNat_comp` its laws.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalOpposite
open TensorCat TensorCat.Suspension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive Cᴹᵒᵖ] [Linear k Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ]
  [MonoidalLinear k Cᴹᵒᵖ] [IsMultifusion k Cᴹᵒᵖ]
  (P : Products.{w, v, u} k Cᴹᵒᵖ) (a : MonoidalSingleObj C)

/-- The product of the values of the inclusion at two 1-morphisms, followed by the multiplication,
is the multiplication followed by the value at their tensor product. -/
def inclusionNat (X Y : C) :
    P.tensorHom ((inclusion k C).map (X := a) (Y := a) X)
        ((inclusion k C).map (X := a) (Y := a) Y) ≫ mulHom P ≅
      mulHom P ≫ (inclusion k C).map (X := a) (Y := a) (X ⊗ Y) :=
  mulNatIso P (mop X) (mop Y)

/-- The cells are natural in the 1-morphisms. -/
theorem inclusionNat_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    P.tensorHom₂ ((inclusion k C).map₂ (a := a) (b := a) f)
          ((inclusion k C).map₂ (a := a) (b := a) g) ▷ mulHom P ≫
        (inclusionNat P a X' Y').hom =
      (inclusionNat P a X Y).hom ≫
        mulHom P ◁ (inclusion k C).map₂ (a := a) (b := a) (f ⊗ₘ g) :=
  mulNatIso_naturality P f.mop g.mop

/-- The cell at the identities. -/
theorem inclusionNat_id :
    (inclusionNat P a (𝟙_ C) (𝟙_ C)).hom ≫
        mulHom P ◁ ((inclusion k C).map₂ (a := a) (b := a) (λ_ (𝟙_ C)).hom ≫
          ((inclusion k C).mapId a).hom) =
      (P.tensorHom₂ ((inclusion k C).mapId a).hom ((inclusion k C).mapId a).hom ≫
          (P.tensorId _ _).hom) ▷ mulHom P ≫
        (Bicategory.leftUnitor (mulHom P)).hom ≫ (Bicategory.rightUnitor (mulHom P)).inv := by
  refine Eq.trans ?_ (mulNatIso_id (A := Cᴹᵒᵖ) P)
  have h : ((λ_ (𝟙_ C)).hom.mop : mop (𝟙_ C ⊗ 𝟙_ C) ⟶ mop (𝟙_ C)) = (λ_ (𝟙_ Cᴹᵒᵖ)).hom := by
    apply Quiver.Hom.unmop_inj
    exact unitors_equal
  exact congrArg (fun t => (mulNatIso P (𝟙_ Cᴹᵒᵖ) (𝟙_ Cᴹᵒᵖ)).hom ≫
    mulHom P ◁ (mulLeftMap k t ≫ (mulLeftOne k).hom)) h

/-- The cell at composites. -/
theorem inclusionNat_comp (f f' g g' : C) :
    (inclusionNat P a (f ⊗ f') (g ⊗ g')).hom ≫
        mulHom P ◁ ((inclusion k C).map₂ (a := a) (b := a) (tensorμ f f' g g') ≫
          ((inclusion k C).mapComp (a := a) (b := a) (c := a) (f ⊗ g : C) (f' ⊗ g' : C)).hom) =
      (P.tensorHom₂ ((inclusion k C).mapComp (a := a) (b := a) (c := a) f f').hom
            ((inclusion k C).mapComp (a := a) (b := a) (c := a) g g').hom ≫
          (P.tensorComp _ _ _ _).hom) ▷ mulHom P ≫
        (Bicategory.associator _ _ _).hom ≫
          P.tensorHom ((inclusion k C).map (X := a) (Y := a) f)
              ((inclusion k C).map (X := a) (Y := a) g) ◁ (inclusionNat P a f' g').hom ≫
            (Bicategory.associator _ _ _).inv ≫
              (inclusionNat P a f g).hom ▷ (inclusion k C).map (X := a) (Y := a)
                  (f' ⊗ g' : C) ≫
                (Bicategory.associator _ _ _).hom :=
  (congrArg (fun t => (mulNatIso P (mop (f ⊗ f')) (mop (g ⊗ g'))).hom ≫
    mulHom P ◁ (mulLeftMap k t ≫ (mulLeftComp k (mop (f ⊗ g)) (mop (f' ⊗ g'))).hom))
      (mop_tensorμ f f' g g')).trans (mulNatIso_comp P (mop f) (mop f') (mop g) (mop g'))

end HigherFusion.Suspension

end

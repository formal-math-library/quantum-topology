/-
Morphisms and the values of terms.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Universal

/-!
# Morphisms and the values of terms

A morphism that commutes with the structure maps commutes with the values of all terms.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Word.map`: the tensor powers of a morphism.
* `FurtherTheorems.EtingofKazhdan.HopfMaps.IsHom`: morphisms that commute with the structure maps.

## Main results

* `FurtherTheorems.EtingofKazhdan.HopfMaps.IsHom.eval`: the values of terms under a morphism.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor powers of a morphism. -/
def Word.map {B B' : C} (f : B ⟶ B') : (a : Word) → (a.obj B ⟶ a.obj B')
  | .unit => 𝟙 (𝟙_ C)
  | .letter => f
  | .tensor a b => map f a ⊗ₘ map f b

/-- The morphism `f` commutes with the structure maps. -/
structure HopfMaps.IsHom {B B' : C} (K : HopfMaps B) (K' : HopfMaps B') (f : B ⟶ B') : Prop where
  mul : K.mul ≫ f = (f ⊗ₘ f) ≫ K'.mul
  one : K.one ≫ f = K'.one
  comul : K.comul ≫ (f ⊗ₘ f) = f ≫ K'.comul
  counit : K.counit = f ≫ K'.counit
  antipode : K.antipode ≫ f = f ≫ K'.antipode
  antipodeInv : K.antipodeInv ≫ f = f ≫ K'.antipodeInv
  cobracket : K.cobracket ≫ (f ⊗ₘ f) = f ≫ K'.cobracket

variable {R : Type} [CommRing R] {S : Type*} [CommRing S] [Preadditive C] [Linear S C]
  [BraidedCategory C]

/-- A morphism that commutes with the structure maps commutes with the values of all terms. -/
theorem HopfMaps.IsHom.eval {B B' : C} {K : HopfMaps B} {K' : HopfMaps B'} {f : B ⟶ B'}
    (hf : K.IsHom K' f) (ρ : R →+* S) : ∀ {a b : Word} (t : HopfTerm.{w} R a b),
    K.eval ρ t ≫ b.map f = a.map f ≫ K'.eval ρ t
  | _, _, .id a => (Category.id_comp _).trans (Category.comp_id _).symm
  | _, _, .comp s t => by
    simp only [HopfMaps.eval, Category.assoc, hf.eval ρ t, reassoc_of% (hf.eval ρ s)]
  | _, _, .whiskerLeft a t => by
    change a.obj B ◁ K.eval ρ t ≫ (a.map f ⊗ₘ _) = (a.map f ⊗ₘ _) ≫ a.obj B' ◁ K'.eval ρ t
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hf.eval ρ t, Category.id_comp, Category.comp_id]
  | _, _, .whiskerRight t a => by
    change K.eval ρ t ▷ a.obj B ≫ (_ ⊗ₘ a.map f) = (_ ⊗ₘ a.map f) ≫ K'.eval ρ t ▷ a.obj B'
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hf.eval ρ t, Category.id_comp, Category.comp_id]
  | _, _, .associator a b c => (associator_naturality _ _ _).symm
  | _, _, .associatorInv a b c => (associator_inv_naturality _ _ _).symm
  | _, _, .leftUnitor a => by
    change (λ_ (a.obj B)).hom ≫ a.map f = (𝟙 (𝟙_ C) ⊗ₘ a.map f) ≫ (λ_ (a.obj B')).hom
    rw [id_tensorHom, leftUnitor_naturality]
  | _, _, .leftUnitorInv a => by
    change (λ_ (a.obj B)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ a.map f) = a.map f ≫ (λ_ (a.obj B')).inv
    rw [id_tensorHom, leftUnitor_inv_naturality]
  | _, _, .rightUnitor a => by
    change (ρ_ (a.obj B)).hom ≫ a.map f = (a.map f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (a.obj B')).hom
    rw [tensorHom_id, rightUnitor_naturality]
  | _, _, .rightUnitorInv a => by
    change (ρ_ (a.obj B)).inv ≫ (a.map f ⊗ₘ 𝟙 (𝟙_ C)) = a.map f ≫ (ρ_ (a.obj B')).inv
    rw [tensorHom_id, rightUnitor_inv_naturality]
  | _, _, .braiding a b => (BraidedCategory.braiding_naturality _ _).symm
  | _, _, .zero a b => by simp only [HopfMaps.eval, Limits.zero_comp, Limits.comp_zero]
  | _, _, .add s t => by
    simp only [HopfMaps.eval, Preadditive.add_comp, Preadditive.comp_add, hf.eval ρ s, hf.eval ρ t]
  | _, _, .smul r t => by
    simp only [HopfMaps.eval, Linear.smul_comp, Linear.comp_smul, hf.eval ρ t]
  | _, _, .mul => hf.mul
  | _, _, .one => hf.one.trans (Category.id_comp _).symm
  | _, _, .comul => hf.comul
  | _, _, .counit => (Category.comp_id _).trans hf.counit
  | _, _, .antipode => hf.antipode
  | _, _, .antipodeInv => hf.antipodeInv
  | _, _, .cobracket => hf.cobracket

end FurtherTheorems.EtingofKazhdan

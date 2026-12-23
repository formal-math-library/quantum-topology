/-
Morphisms of structure maps that satisfy the laws of the universal category.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EvalHom
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Laws

/-!
# Morphisms of deformed Hopf monoids

A morphism of bimonoids between two deformed Hopf monoids commutes with their antipodes and with
the maps that measure the failure of cocommutativity.

## Main results

* `FurtherTheorems.EtingofKazhdan.HopfMaps.IsModel.isHom`: morphisms of bimonoids commute with all
  structure maps.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan.HopfMaps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B B' : C} {K : HopfMaps B}
  {K' : HopfMaps B'} {R : Type} [CommRing R] {S : Type*} [CommRing S] [Preadditive C] [Linear S C]
  [SymmetricCategory C] {ρ : R →+* S} {h : R}

/-- A morphism of bimonoids commutes with the antipodes. -/
theorem IsModel.antipode_comp (hK : IsModel.{w} K ρ h) (hK' : IsModel.{w} K' ρ h) {f : B ⟶ B'}
    (mul : K.mul ≫ f = (f ⊗ₘ f) ≫ K'.mul) (one : K.one ≫ f = K'.one)
    (comul : K.comul ≫ (f ⊗ₘ f) = f ≫ K'.comul) (counit : K.counit = f ≫ K'.counit) :
    K.antipode ≫ f = f ≫ K'.antipode :=
  letI := hK.hopfObj
  letI := hK'.hopfObj
  have : IsBimonHom f :=
    { one_hom := one
      mul_hom := mul
      hom_counit := counit.symm
      hom_comul := comul.symm }
  (HopfObj.hom_antipode f).symm

/-- A morphism that commutes with the antipodes commutes with their inverses. -/
theorem IsModel.antipodeInv_comp (hK : IsModel.{w} K ρ h) (hK' : IsModel.{w} K' ρ h) {f : B ⟶ B'}
    (hf : K.antipode ≫ f = f ≫ K'.antipode) : K.antipodeInv ≫ f = f ≫ K'.antipodeInv := by
  have h₁ : K.antipodeInv ≫ K.antipode = 𝟙 B := hK (.comp .antipodeInv .antipode) (.id .letter)
    (Universal.hom_ext fun M => IsIso.inv_hom_id 𝒮[M.B])
  have h₂ : K'.antipode ≫ K'.antipodeInv = 𝟙 B' := hK' (.comp .antipode .antipodeInv) (.id .letter)
    (Universal.hom_ext fun M => IsIso.hom_inv_id 𝒮[M.B])
  calc K.antipodeInv ≫ f = K.antipodeInv ≫ (f ≫ K'.antipode) ≫ K'.antipodeInv := by
        rw [Category.assoc, h₂, Category.comp_id]
    _ = f ≫ K'.antipodeInv := by rw [← hf, Category.assoc, reassoc_of% h₁]

/-- The structure maps measure the failure of cocommutativity. -/
theorem IsModel.smul_cobracket (hK : IsModel.{w} K ρ h) :
    ρ h • K.cobracket = K.comul ≫ (β_ B B).hom - K.comul := by
  have := hK (.smul h .cobracket) (.add (.comp .comul (.braiding .letter .letter))
    (.smul (-1) .comul)) <| Universal.hom_ext fun M => by
      change h • M.d = Δ[M.B] ≫ (β_ M.B M.B).hom + (-1 : R) • Δ[M.B]
      rw [M.smul_d, neg_one_smul, sub_eq_add_neg]
  refine this.trans ?_
  change K.comul ≫ (β_ B B).hom + ρ (-1) • K.comul = _
  rw [map_neg, _root_.map_one, neg_one_smul, sub_eq_add_neg]

/-- **A morphism of bimonoids between deformed Hopf monoids commutes with all structure maps.** -/
theorem IsModel.isHom (hK : IsModel.{w} K ρ h) (hK' : IsModel.{w} K' ρ h)
    (hreg : ∀ {X Y : C} {f : X ⟶ Y}, ρ h • f = 0 → f = 0) {f : B ⟶ B'}
    (mul : K.mul ≫ f = (f ⊗ₘ f) ≫ K'.mul) (one : K.one ≫ f = K'.one)
    (comul : K.comul ≫ (f ⊗ₘ f) = f ≫ K'.comul) (counit : K.counit = f ≫ K'.counit) :
    K.IsHom K' f where
  mul := mul
  one := one
  comul := comul
  counit := counit
  antipode := hK.antipode_comp hK' mul one comul counit
  antipodeInv := hK.antipodeInv_comp hK' (hK.antipode_comp hK' mul one comul counit)
  cobracket := by
    refine sub_eq_zero.1 (hreg ?_)
    rw [smul_sub, ← Linear.smul_comp, ← Linear.comp_smul, hK.smul_cobracket, hK'.smul_cobracket,
      Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      ← BraidedCategory.braiding_naturality, reassoc_of% comul, comul, sub_self]

end FurtherTheorems.EtingofKazhdan.HopfMaps

/-
Braided categories generated over a braided category by one morphism.
-/
import Canon.Lemmas.CategoryTheory.RetractFamily.Braided
import Mathlib.Algebra.Module.Prod

/-!
# Twisted morphisms

A braided functor `F : O ⥤ C` and a morphism `u : 𝟙_ C ⟶ F D` give, for every `g : D ⊗ A ⟶ B`, a
twisted morphism `F A ⟶ F B`. When the square of `u` comes from a morphism `κ : 𝟙_ O ⟶ D ⊗ D`, the
sums of untwisted and twisted morphisms are composed and tensored by rules that only involve `κ`. So
if all morphisms are such sums, in one way, then `κ` determines the braided category.

## Main definitions

* `TensorCat.twisted F u g`: the twisted morphism.

## Main results

* `TensorCat.exists_braided_equivalence_of_twisted`: two braided categories with the same `κ` are
  equivalent.
-/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

universe w v₀ u₀ v u v' u'

variable {k : Type w} [CommRing k]

section Monoidal

variable {O : Type u₀} [Category.{v₀} O] [MonoidalCategory O] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] (F : O ⥤ C) [F.Monoidal] {D A B X : O} (u : 𝟙_ C ⟶ F.obj D)

/-- The morphism `F A ⟶ F B` given by `g : D ⊗ A ⟶ B` and a morphism `u : 𝟙 ⟶ F D`. -/
def twisted (g : D ⊗ A ⟶ B) : F.obj A ⟶ F.obj B :=
  (λ_ (F.obj A)).inv ≫ u ▷ F.obj A ≫ μ F D A ≫ F.map g

/-- A twisted morphism followed by an untwisted one. -/
theorem twisted_comp_map (g : D ⊗ A ⟶ B) (f : B ⟶ X) :
    twisted F u g ≫ F.map f = twisted F u (g ≫ f) := by
  simp [twisted]

/-- An untwisted morphism followed by a twisted one. -/
theorem map_comp_twisted (f : A ⟶ B) (g : D ⊗ B ⟶ X) :
    F.map f ≫ twisted F u g = twisted F u (D ◁ f ≫ g) := by
  simp only [twisted, F.map_comp, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    μ_natural_right_assoc]

/-- The composite of two twisted morphisms is untwisted. -/
theorem twisted_comp_twisted {κ : 𝟙_ O ⟶ D ⊗ D}
    (hu : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F D D = ε F ≫ F.map κ) (g : D ⊗ A ⟶ B) (h : D ⊗ B ⟶ X) :
    twisted F u g ≫ twisted F u h =
      F.map ((λ_ A).inv ≫ κ ▷ A ≫ (α_ D D A).hom ≫ D ◁ g ≫ h) := by
  have h1 : (λ_ (F.obj A)).inv ≫ u ▷ F.obj A ≫ F.obj D ◁ (λ_ (F.obj A)).inv ≫
      F.obj D ◁ u ▷ F.obj A =
        (λ_ (F.obj A)).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u)) ▷ F.obj A ≫ (α_ _ _ _).hom := by
    rw [tensorHom_def]
    monoidal
  have h2 : twisted F u (𝟙 (D ⊗ A)) ≫ twisted F u (𝟙 (D ⊗ D ⊗ A)) =
      F.map ((λ_ A).inv ≫ κ ▷ A ≫ (α_ D D A).hom) := by
    simp only [twisted, F.map_id, Category.comp_id, leftUnitor_inv_naturality_assoc,
      whisker_exchange_assoc, whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h1, ← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc,
      Category.assoc, hu, comp_whiskerRight_assoc, μ_natural_left_assoc, left_unitality_inv_assoc]
    simp only [← F.map_comp]
  calc twisted F u g ≫ twisted F u h = (twisted F u (𝟙 _) ≫ F.map g) ≫ twisted F u h := by
        rw [twisted_comp_map, Category.id_comp]
    _ = twisted F u (𝟙 _) ≫ twisted F u (𝟙 _) ≫ F.map (D ◁ g ≫ h) := by
        rw [Category.assoc, map_comp_twisted, twisted_comp_map, Category.id_comp]
    _ = _ := by rw [reassoc_of% h2, ← F.map_comp]; simp

/-- The tensor product of a twisted morphism with an object. -/
theorem twisted_whiskerRight (g : D ⊗ A ⟶ B) (X : O) :
    δ F A X ≫ twisted F u g ▷ F.obj X ≫ μ F B X =
      twisted F u ((α_ D A X).inv ≫ g ▷ X) := by
  have h1 : μ F D A ▷ F.obj X ≫ μ F (D ⊗ A) X =
      (α_ _ _ _).hom ≫ F.obj D ◁ μ F A X ≫ μ F D (A ⊗ X) ≫ F.map (α_ D A X).inv := by
    rw [Functor.LaxMonoidal.associativity_inv, Iso.hom_inv_id_assoc]
  have h2 : (λ_ (F.obj A)).inv ▷ F.obj X ≫ u ▷ F.obj A ▷ F.obj X ≫ (α_ _ _ _).hom =
      (λ_ (F.obj A ⊗ F.obj X)).inv ≫ u ▷ (F.obj A ⊗ F.obj X) := by
    monoidal
  simp only [twisted, comp_whiskerRight, Category.assoc, F.map_comp, μ_natural_left,
    reassoc_of% h1, reassoc_of% h2, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    Functor.Monoidal.δ_μ_assoc]

/-- The objects in the image of a monoidal functor. -/
def imageFamily : MonoidalFamily C (fun A B : O => A ⊗ B) (𝟙_ O) where
  obj := F.obj
  μ := Functor.Monoidal.μIso F
  ε := Functor.Monoidal.εIso F

/-- The tensor product of two morphisms of the image. -/
theorem tensorHom_imageFamily {A A' B B' : O} (a : F.obj A ⟶ F.obj A') (b : F.obj B ⟶ F.obj B') :
    (imageFamily F).tensorHom a b = (δ F A B ≫ a ▷ F.obj B ≫ μ F A' B) ≫
      δ F A' B ≫ F.obj A' ◁ b ≫ μ F A' B' := by
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← tensorHom_def_assoc]
  rfl

/-- The associators of the image. -/
theorem assoc_imageFamily (A B X : O) :
    (imageFamily F).assoc A B X = F.map (α_ A B X).hom :=
  (Functor.Monoidal.map_associator F A B X).symm

/-- The left unitors of the image. -/
theorem leftUnit_imageFamily (A : O) : (imageFamily F).leftUnit A = F.map (λ_ A).hom :=
  (Functor.Monoidal.map_leftUnitor F A).symm

/-- The right unitors of the image. -/
theorem rightUnit_imageFamily (A : O) : (imageFamily F).rightUnit A = F.map (ρ_ A).hom :=
  (Functor.Monoidal.map_rightUnitor F A).symm

/-- The braidings of the image of a braided functor. -/
theorem braid_imageFamily {O : Type u₀} [Category.{v₀} O] [MonoidalCategory O] [BraidedCategory O]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (F : O ⥤ C) [F.Braided]
    (A B : O) : (imageFamily F).braid A B = F.map (β_ A B).hom :=
  (Functor.map_braiding F A B).symm

/-- The tensor product of an object with a morphism, by braiding. -/
theorem whiskerLeft_eq_map_braiding {O : Type u₀} [Category.{v₀} O] [MonoidalCategory O]
    [BraidedCategory O] {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (F : O ⥤ C) [F.Braided] {A B : O} (a : F.obj A ⟶ F.obj B) (X : O) :
    δ F X A ≫ F.obj X ◁ a ≫ μ F X B =
      F.map (β_ X A).hom ≫ (δ F A X ≫ a ▷ F.obj X ≫ μ F B X) ≫ F.map (β_ X B).inv := by
  have h : F.map (β_ X B).inv = δ F B X ≫ (β_ _ _).inv ≫ μ F X B := by
    rw [← cancel_epi (F.map (β_ X B).hom), Iso.map_hom_inv_id, Functor.map_braiding]
    simp
  rw [Functor.map_braiding, h]
  simp

/-- Twisted morphisms are additive. -/
theorem twisted_add [Preadditive O] [Preadditive C] [F.Additive] (g h : D ⊗ A ⟶ B) :
    twisted F u (g + h) = twisted F u g + twisted F u h := by
  simp only [twisted, F.map_add, Preadditive.comp_add]

end Monoidal

section Sum

variable {O : Type u₀} [Category.{v₀} O] [Preadditive O] [Linear k O] [MonoidalCategory O]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (F : O ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] {D A B X : O} (u : 𝟙_ C ⟶ F.obj D)

variable (k A B) in
/-- The sum of an untwisted and a twisted morphism. -/
def twistedSum : (A ⟶ B) × (D ⊗ A ⟶ B) →ₗ[k] (F.obj A ⟶ F.obj B) where
  toFun x := F.map x.1 + twisted F u x.2
  map_add' x y := by
    rw [Prod.fst_add, Prod.snd_add, F.map_add, twisted_add, add_add_add_comm]
  map_smul' c x := by
    simp [twisted, F.map_smul]

/-- Sums of untwisted and twisted morphisms are composed by a rule. -/
theorem twistedSum_comp {κ : 𝟙_ O ⟶ D ⊗ D}
    (hu : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F D D = ε F ≫ F.map κ)
    (x : (A ⟶ B) × (D ⊗ A ⟶ B)) (y : (B ⟶ X) × (D ⊗ B ⟶ X)) :
    twistedSum k F A B u x ≫ twistedSum k F B X u y = twistedSum k F A X u
      (x.1 ≫ y.1 + (λ_ A).inv ≫ κ ▷ A ≫ (α_ D D A).hom ≫ D ◁ x.2 ≫ y.2,
        D ◁ x.1 ≫ y.2 + x.2 ≫ y.1) := by
  simp only [twistedSum, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.add_comp,
    Preadditive.comp_add, twisted_comp_map, map_comp_twisted, twisted_comp_twisted F u hu,
    F.map_comp, F.map_add, twisted_add]
  abel

/-- Sums of untwisted and twisted morphisms are tensored with an object by a rule. -/
theorem twistedSum_whiskerRight [MonoidalPreadditive C] (x : (A ⟶ B) × (D ⊗ A ⟶ B)) (X : O) :
    δ F A X ≫ twistedSum k F A B u x ▷ F.obj X ≫ μ F B X =
      twistedSum k F (A ⊗ X) (B ⊗ X) u (x.1 ▷ X, (α_ D A X).inv ≫ x.2 ▷ X) := by
  simp only [twistedSum, LinearMap.coe_mk, AddHom.coe_mk, ← twisted_whiskerRight,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp,
    μ_natural_left, Functor.Monoidal.δ_μ_assoc]

/-- Without a twisted part the sum is the image of a morphism. -/
theorem twistedSum_zero (f : A ⟶ B) : twistedSum k F A B u (f, 0) = F.map f := by
  simp [twistedSum, twisted]

end Sum

variable {O : Type u₀} [Category.{v₀} O] [Preadditive O] [Linear k O] [MonoidalCategory O]
  [BraidedCategory O]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [BraidedCategory C']

/-- Let every morphism between objects of the images of two braided functors be the sum of an
untwisted and a twisted morphism, in one way, and let the squares of the twists come from the same
`κ`. If the images generate, the categories are equivalent as braided linear categories. -/
theorem exists_braided_equivalence_of_twisted [HasFiniteBiproducts C] [IsIdempotentComplete C]
    [HasFiniteBiproducts C'] [IsIdempotentComplete C']
    (F : O ⥤ C) [F.Braided] [F.Additive] [F.Linear k]
    (F' : O ⥤ C') [F'.Braided] [F'.Additive] [F'.Linear k] {D : O} {κ : 𝟙_ O ⟶ D ⊗ D}
    (u : 𝟙_ C ⟶ F.obj D) (u' : 𝟙_ C' ⟶ F'.obj D)
    (hu : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F D D = ε F ≫ F.map κ)
    (hu' : (λ_ (𝟙_ C')).inv ≫ (u' ⊗ₘ u') ≫ μ F' D D = ε F' ≫ F'.map κ)
    (hF : ∀ A B : O, Function.Bijective fun x : (A ⟶ B) × (D ⊗ A ⟶ B) =>
      F.map x.1 + twisted F u x.2)
    (hF' : ∀ A B : O, Function.Bijective fun x : (A ⟶ B) × (D ⊗ A ⟶ B) =>
      F'.map x.1 + twisted F' u' x.2)
    (g : RetractPres.Generates F.obj) (g' : RetractPres.Generates F'.obj) :
    ∃ (G : C ⥤ C') (_ : G.Braided) (_ : G.Additive), G.Linear k ∧ G.IsEquivalence ∧
      ∀ A, Nonempty (G.obj (F.obj A) ≅ F'.obj A) := by
  let e (A B : O) := LinearEquiv.ofBijective (twistedSum k F A B u) (hF A B)
  let e' (A B : O) := LinearEquiv.ofBijective (twistedSum k F' A B u') (hF' A B)
  let h (A B : O) : (F.obj A ⟶ F.obj B) ≃ₗ[k] (F'.obj A ⟶ F'.obj B) := (e A B).symm.trans (e' A B)
  have hh {A B : O} (x) : h A B (twistedSum k F A B u x) = twistedSum k F' A B u' x :=
    congrArg (e' A B) ((e A B).symm_apply_apply x)
  have hs {A B : O} (f : F.obj A ⟶ F.obj B) : ∃ x, twistedSum k F A B u x = f := (hF A B).2 f
  have hm {A B : O} (f : A ⟶ B) : h A B (F.map f) = F'.map f := by
    rw [← twistedSum_zero (k := k) F u, hh, twistedSum_zero]
  have hc {A B X : O} (a : F.obj A ⟶ F.obj B) (b : F.obj B ⟶ F.obj X) :
      h A X (a ≫ b) = h A B a ≫ h B X b := by
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    rw [twistedSum_comp F u hu, hh, hh, hh, twistedSum_comp F' u' hu']
  have hr {A B : O} (a : F.obj A ⟶ F.obj B) (X : O) :
      h (A ⊗ X) (B ⊗ X) (δ F A X ≫ a ▷ F.obj X ≫ μ F B X) =
        δ F' A X ≫ h A B a ▷ F'.obj X ≫ μ F' B X := by
    obtain ⟨x, rfl⟩ := hs a
    rw [twistedSum_whiskerRight, hh, hh, twistedSum_whiskerRight]
  have hl {A B : O} (a : F.obj A ⟶ F.obj B) (X : O) :
      h (X ⊗ A) (X ⊗ B) (δ F X A ≫ F.obj X ◁ a ≫ μ F X B) =
        δ F' X A ≫ F'.obj X ◁ h A B a ≫ μ F' X B := by
    rw [whiskerLeft_eq_map_braiding, hc, hc, hm, hm, hr, whiskerLeft_eq_map_braiding]
  let Φ : MonoidalFamilyHom k (imageFamily F) (imageFamily F') :=
    { hom := fun A B => (h A B).toLinearMap
      map_id := fun A => (congrArg (h A A) (F.map_id A).symm).trans ((hm _).trans (F'.map_id A))
      map_comp := hc
      map_tensorHom := fun {A A' B B'} a b =>
        (congrArg (h _ _) (tensorHom_imageFamily F a b)).trans
          (((hc _ _).trans (congrArg₂ (· ≫ ·) (hr a B) (hl b A'))).trans
            (tensorHom_imageFamily F' _ _).symm)
      map_assoc := fun A B X => (congrArg (h _ _) (assoc_imageFamily F A B X)).trans
        ((hm _).trans (assoc_imageFamily F' A B X).symm)
      map_leftUnit := fun A => (congrArg (h _ _) (leftUnit_imageFamily F A)).trans
        ((hm _).trans (leftUnit_imageFamily F' A).symm)
      map_rightUnit := fun A => (congrArg (h _ _) (rightUnit_imageFamily F A)).trans
        ((hm _).trans (rightUnit_imageFamily F' A).symm) }
  exact Φ.exists_braided_equivalence g g' (fun A B => (h A B).bijective) fun A B =>
    (congrArg (h _ _) (braid_imageFamily F A B)).trans
      ((hm _).trans (braid_imageFamily F' A B).symm)

end TensorCat

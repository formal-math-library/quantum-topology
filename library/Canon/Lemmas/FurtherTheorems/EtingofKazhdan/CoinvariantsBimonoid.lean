/-
A Hopf monoid is the bimonoid of coinvariants of its regular module.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Coinvariants

/-!
# The Hopf monoid of coinvariants

Let `B` be a Hopf monoid with invertible antipode in a symmetric monoidal category.  The
coinvariants of `B`-modules satisfy the hypotheses of Ševera's construction of a bimonoid out of
the cocommutative comonoid `B` in the centre, and the bimonoid is `B`: the isomorphism sends `b` to
the class of `1 ⊗ b`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.CentreWord.toCoinvariants`: the isomorphism.

## Main results

* `FurtherTheorems.EtingofKazhdan.CentreWord.isBimonHom_toCoinvariants`: the isomorphism is one of
  bimonoids.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory Quantization
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section

variable {B : C} [BimonObj B] {U : C} {M N : Mod C B}

/-- An isomorphic module is free on the image of the generators. -/
theorem IsFreeOn.comp_iso {j : U ⟶ M.X} (hj : IsFreeOn j) (e : M ≅ N) :
    IsFreeOn (j ≫ e.hom.hom) := by
  have : IsIso (B ◁ j ≫ act B M.X) := hj
  have : IsIso e.hom.hom := (Mod.forget B).map_isIso e.hom
  have h : IsIso ((B ◁ j ≫ act B M.X) ≫ e.hom.hom) := inferInstance
  rwa [Category.assoc, act_hom, ← whiskerLeft_comp_assoc] at h

/-- Coinvariants are unique. -/
theorem Coinvariants.isIso_ι_π (K L : Coinvariants M) : IsIso (L.ι ≫ K.π) := by
  refine ⟨K.ι ≫ L.π, ?_, ?_⟩
  · rw [Category.assoc, K.π_ι _ L.act_π, L.ι_π]
  · rw [Category.assoc, L.π_ι _ K.act_π, K.ι_π]

end

namespace CentreWord

variable {B : C} [HopfObj B] [IsIso 𝒮[B]]

/-- The class map on the generators of a free module is invertible. -/
theorem isIso_cls {a : CentreWord B} {U : C} {j : U ⟶ a.mod.X} (hj : IsFreeOn j) :
    IsIso (j ≫ a.cls) :=
  a.coinv.isIso_ι_π (.ofIsFreeOn hj)

variable (a b : CentreWord B)

/-- The map `y ↦ 1 ⊗ y` for a word. -/
def wordLeft : a.mod.X ⟶ (letter B ⊗ a).mod.X :=
  inLeft a.mod

/-- The map `x ↦ x ⊗ 1` for a word. -/
def wordRight : a.mod.X ⟶ (a ⊗ letter B).mod.X :=
  inRight a.mod

/-- The map `x ⊗ y ↦ x ⊗ 1 ⊗ y` for two words. -/
def wordMiddle : a.mod.X ⊗ b.mod.X ⟶ ((a ⊗ letter B) ⊗ b).mod.X :=
  inRight a.mod ▷ b.mod.X

/-- The class of `1 ⊗ y` determines `y`. -/
instance : IsIso (wordLeft a ≫ (letter B ⊗ a).cls) :=
  isIso_cls (isFreeOn_inLeft a.mod)

/-- The class of `x ⊗ 1` determines `x`. -/
instance : IsIso (wordRight a ≫ (a ⊗ letter B).cls) :=
  isIso_cls (isFreeOn_inRight a.mod)

/-- The class of `x ⊗ 1 ⊗ y` determines `x ⊗ y`. -/
instance : IsIso (wordMiddle a b ≫ ((a ⊗ letter B) ⊗ b).cls) := by
  refine isIso_cls ?_
  have h := ((isFreeOn_inLeft (a.mod ⊗ b.mod)).comp_iso (α_ _ _ _).symm).comp_iso
    (whiskerRightIso (halfBraid a.mod) b.mod)
  have e : (inLeft (a.mod ⊗ b.mod) ≫ (α_ (Mod.regular B).X a.mod.X b.mod.X).inv) ≫
      (halfBraid a.mod).hom.hom ▷ b.mod.X = inRight a.mod ▷ b.mod.X := by
    rw [inLeft_associator, ← comp_whiskerRight, inLeft_halfBraid]
  exact cast (congrArg IsFreeOn e) h

omit [IsIso 𝒮[B]] in
/-- Doubling the unit in the middle of `x ⊗ 1 ⊗ y` gives `(x ⊗ 1) ⊗ (1 ⊗ y)`. -/
theorem inRight_whiskerRight_comul (M N : Mod C B) :
    inRight M ▷ N.X ≫ (M.X ◁ Δ[B]) ▷ N.X ≫ (α_ M.X B B).inv ▷ N.X ≫ (α_ (M.X ⊗ B) B N.X).hom =
      (inRight M ⊗ₘ inLeft N) := by
  change ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ▷ N.X ≫ (M.X ◁ Δ[B]) ▷ N.X ≫ (α_ M.X B B).inv ▷ N.X ≫
    (α_ (M.X ⊗ B) B N.X).hom = (((ρ_ M.X).inv ≫ M.X ◁ η[B]) ⊗ₘ ((λ_ N.X).inv ≫ η[B] ▷ N.X))
  rw [← comp_whiskerRight_assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, one_comul',
    MonoidalCategory.tensorHom_def]
  monoidal

/-- Doubling the unit in the middle of `x ⊗ 1 ⊗ y` gives `(x ⊗ 1) ⊗ (1 ⊗ y)`. -/
theorem wordMiddle_comul : wordMiddle a b ≫
    (Hom.map ((a ◁ Δ[letter B]) ▷ b ≫ (α_ a (letter B) (letter B)).inv ▷ b ≫
      (α_ (a ⊗ letter B) (letter B) b).hom)).hom =
      (wordRight a ⊗ₘ wordLeft b : _ ⟶ (a ⊗ letter B).mod.X ⊗ (letter B ⊗ b).mod.X) := by
  have e : (Hom.map (α_ a (letter B) (letter B)).inv).hom = (α_ a.mod.X B B).inv :=
    congrArg Mod.Hom.hom
      (Center.associator_inv_f (toCentre B a.word) (centreObj B) (centreObj B))
  refine Eq.trans ?_ (inRight_whiskerRight_comul a.mod b.mod)
  rw [← e]
  rfl

/-- The class of `x ⊗ 1 ⊗ y` splits into those of `x ⊗ 1` and `1 ⊗ y`. -/
theorem cls_split : (wordMiddle a b ≫ ((a ⊗ letter B) ⊗ b).cls) ≫
    split (coinvariants B) (letter B) a b =
    (wordRight a ≫ (a ⊗ letter B).cls ⊗ₘ wordLeft b ≫ (letter B ⊗ b).cls) := by
  rw [Category.assoc, split, cls_map_assoc, reassoc_of% wordMiddle_comul,
    ← tensorHom_comp_tensorHom]
  exact congrArg ((wordRight a ⊗ₘ wordLeft b) ≫ ·) (tensorCls_coinvδ _ _)

/-- The map that splits the middle factor is invertible. -/
instance : IsIso (split (coinvariants B) (letter B) a b) := by
  have : IsIso ((wordMiddle a b ≫ ((a ⊗ letter B) ⊗ b).cls) ≫
      split (coinvariants B) (letter B) a b) := by
    rw [cls_split]
    infer_instance
  exact IsIso.of_isIso_comp_left (wordMiddle a b ≫ ((a ⊗ letter B) ⊗ b).cls) _

attribute [local instance] Functor.obj.instComonObj

variable (B) in
/-- The unit of `B`, for the word `B`. -/
def wordOne : 𝟙_ C ⟶ (letter B).mod.X :=
  inOne B

/-- The class of the unit determines the scalar. -/
instance : IsIso (wordOne B ≫ (letter B).cls) :=
  isIso_cls (isFreeOn_one B)

variable (B) in
/-- The counit of the class of the unit. -/
theorem cls_counit :
    (wordOne B ≫ (letter B).cls) ≫ ε[(coinvariants B).obj (letter B)] = 𝟙 (𝟙_ C) := by
  have h : wordOne B ≫ (Hom.map ε[letter B]).hom = 𝟙 (𝟙_ C) := BimonObj.one_counit B
  rw [Category.assoc, Functor.obj.ε_def, cls_map_assoc, reassoc_of% h]
  exact (Category.id_comp _).trans unitCls_coinvη

/-- The coinvariants of `B` are the unit object. -/
instance : IsIso ε[(coinvariants B).obj (letter B)] := by
  have : IsIso ((wordOne B ≫ (letter B).cls) ≫ ε[(coinvariants B).obj (letter B)]) := by
    rw [cls_counit]
    infer_instance
  exact IsIso.of_isIso_comp_left (wordOne B ≫ (letter B).cls) _

omit [SymmetricCategory C] [HopfObj B] [IsIso 𝒮[B]] in
/-- A comultiplication with `1 ↦ 1 ⊗ 1` on `1 ⊗ b`. -/
theorem inLeft_comul_exchange {e : 𝟙_ C ⟶ B} {D : B ⟶ B ⊗ B} {c : B ⊗ B ⟶ B ⊗ B}
    (he : e ≫ D = e ≫ (ρ_ B).inv ≫ B ◁ e)
    (hc : ((λ_ B).inv ≫ e ▷ B) ≫ c = (ρ_ B).inv ≫ B ◁ e) :
    ((λ_ B).inv ≫ e ▷ B) ≫ (D ⊗ₘ D) ≫ (α_ B B (B ⊗ B)).hom ≫ B ◁ (α_ B B B).inv ≫
      B ◁ c ▷ B ≫ B ◁ (α_ B B B).hom ≫ (α_ B B (B ⊗ B)).inv =
        D ≫ (((λ_ B).inv ≫ e ▷ B) ⊗ₘ ((λ_ B).inv ≫ e ▷ B)) := by
  calc
    _ = (λ_ B).inv ≫ (e ≫ D) ▷ B ≫ (B ⊗ B) ◁ D ≫ (α_ B B (B ⊗ B)).hom ≫ B ◁ (α_ B B B).inv ≫
      B ◁ c ▷ B ≫ B ◁ (α_ B B B).hom ≫ (α_ B B (B ⊗ B)).inv := by
        rw [MonoidalCategory.tensorHom_def]
        simp
    _ = (λ_ B).inv ≫ 𝟙_ C ◁ D ≫ (e ≫ (ρ_ B).inv ≫ B ◁ e) ▷ (B ⊗ B) ≫ (α_ B B (B ⊗ B)).hom ≫
      B ◁ (α_ B B B).inv ≫ B ◁ c ▷ B ≫ B ◁ (α_ B B B).hom ≫ (α_ B B (B ⊗ B)).inv := by
        rw [he, whisker_exchange_assoc]
    _ = D ≫ (λ_ (B ⊗ B)).inv ≫ e ▷ (B ⊗ B) ≫ B ◁ (((λ_ B).inv ≫ e ▷ B) ≫ c) ▷ B ≫
        B ◁ (α_ B B B).hom ≫ (α_ B B (B ⊗ B)).inv := by
        monoidal
    _ = _ := by
        rw [hc, MonoidalCategory.tensorHom_def]
        monoidal

/-- The inverse associator of words is that of the underlying objects. -/
theorem map_associator_inv (a b c : CentreWord B) :
    (Hom.map (α_ a b c).inv).hom = (α_ a.mod.X b.mod.X c.mod.X).inv :=
  congrArg Mod.Hom.hom
    (Center.associator_inv_f (toCentre B a.word) (toCentre B b.word) (toCentre B c.word))

variable (B) in
/-- The comultiplication of `B ⊗ B` on `1 ⊗ b`. -/
theorem wordLeft_comul : wordLeft (letter B) ≫ (Hom.map Δ[letter B ⊗ letter B]).hom =
    (comulHom B).hom ≫ (wordLeft (letter B) ⊗ₘ wordLeft (letter B)) := by
  refine Eq.trans ?_ (inLeft_comul_exchange (B := B) one_comul'
    (inLeft_halfBraid (Mod.regular B)))
  have h₁ : (Hom.map (α_ (letter B) (letter B) (letter B)).inv).hom = (α_ B B B).inv :=
    map_associator_inv _ _ _
  have h₂ : (Hom.map (α_ (letter B) (letter B) (letter B ⊗ letter B)).inv).hom =
    (α_ B B (B ⊗ B)).inv := map_associator_inv _ _ _
  rw [Comon.tensorObj_comul, tensorμ, ← h₁, ← h₂]
  rfl

variable (B) in
/-- The counit of `B ⊗ B` on `1 ⊗ b`. -/
theorem wordLeft_counit : wordLeft (letter B) ≫ (Hom.map ε[letter B ⊗ letter B]).hom =
    (counitHom B).hom := by
  rw [Comon.tensorObj_counit]
  change ((λ_ B).inv ≫ η[B] ▷ B) ≫ (ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom = ε[B]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc,
    BimonObj.one_counit]
  simp

omit [IsIso 𝒮[B]] in
/-- The shear `b ⊗ y ↦ b₁ ⊗ b₂ · y` followed by the action along the antipode. -/
theorem shear_antipode_act (Y : C) [ModObj B Y] :
    shear Δ[B] (𝟙 B) Y ≫ 𝒮[B] ▷ Y ≫ act B Y = trivialAct Y := by
  rw [shear_act, tensorHom_id, HopfObj.antipode_left, comp_whiskerRight, Category.assoc,
    ModObj.one_smul_self, trivialAct]

/-- The class of `x ⊗ y` is that of `1 ⊗ S(x) · y`. -/
theorem antipode_act_cls :
    𝒮[B] ▷ a.mod.X ≫ act B a.mod.X ≫ wordLeft a ≫ (letter B ⊗ a).cls = (letter B ⊗ a).cls := by
  have := isIso_shear (B := B) a.mod.X
  have h : B ◁ wordLeft a ≫ act B (letter B ⊗ a).mod.X ≫ (letter B ⊗ a).cls =
      trivialAct a.mod.X ≫ wordLeft a ≫ (letter B ⊗ a).cls := by
    rw [act_cls, whiskerLeft_trivialAct_assoc]
  refine (cancel_epi (shear Δ[B] (𝟙 B) a.mod.X)).1 ?_
  rw [reassoc_of% shear_antipode_act, ← h, ← whiskerLeft_inLeft_act]
  exact (Category.assoc _ _ _).symm

variable (B) in
/-- The map `b ↦ [1 ⊗ b]` from `B` to the coinvariants of `B ⊗ B`. -/
def toCoinvariants : B ⟶ (coinvariants B).obj (letter B ⊗ letter B) :=
  wordLeft (letter B) ≫ (letter B ⊗ letter B).cls

/-- Coinvariants of `B ⊗ B` are elements of `B`. -/
instance : IsIso (toCoinvariants B) :=
  inferInstanceAs (IsIso (wordLeft (letter B) ≫ (letter B ⊗ letter B).cls))

variable (B) in
/-- The class of `x ⊗ y` is that of `1 ⊗ S(x) y`. -/
theorem antipode_mul_toCoinvariants :
    𝒮[B] ▷ B ≫ μ[B] ≫ toCoinvariants B = (letter B ⊗ letter B).cls :=
  antipode_act_cls (letter B)

variable (B) in
/-- The class of `x ⊗ 1` is that of `1 ⊗ S(x)`. -/
theorem antipode_toCoinvariants :
    𝒮[B] ≫ toCoinvariants B = wordRight (letter B) ≫ (letter B ⊗ letter B).cls := by
  rw [← antipode_mul_toCoinvariants]
  change _ = ((ρ_ B).inv ≫ B ◁ η[B]) ≫ 𝒮[B] ▷ B ≫ μ[B] ≫ toCoinvariants B
  rw [Category.assoc, whisker_exchange_assoc, MonObj.mul_one_assoc, rightUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

variable (B) in
/-- Forgetting the middle factor of `x ⊗ 1 ⊗ y` gives `x ⊗ y`. -/
theorem wordMiddle_forgetMiddle :
    wordMiddle (letter B) (letter B) ≫ (Hom.map (forgetMiddle (letter B))).hom = 𝟙 (B ⊗ B) := by
  change ((ρ_ B).inv ≫ B ◁ η[B]) ▷ B ≫ (B ◁ ε[B] ≫ (ρ_ B).hom) ▷ B = _
  rw [← comp_whiskerRight, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    BimonObj.one_counit]
  simp

variable (B) in
/-- The map from `B` to the coinvariants of `B ⊗ B` is multiplicative. -/
theorem mul_toCoinvariants : μ[B] ≫ toCoinvariants B =
    (toCoinvariants B ⊗ₘ toCoinvariants B) ≫ mul (coinvariants B) (letter B) := by
  have h₁ : wordMiddle (letter B) (letter B) ≫ ((letter B ⊗ letter B) ⊗ letter B).cls ≫
      (coinvariants B).map (forgetMiddle (letter B)) = (letter B ⊗ letter B).cls := by
    rw [cls_map, reassoc_of% wordMiddle_forgetMiddle]
    exact Category.id_comp _
  have h₂ : (𝒮[B] ≫ toCoinvariants B ⊗ₘ toCoinvariants B) ≫ mul (coinvariants B) (letter B) =
      (letter B ⊗ letter B).cls := by
    refine Eq.trans ?_ h₁
    rw [antipode_toCoinvariants, ← split_mul]
    refine (congrArg (· ≫ mul (coinvariants B) (letter B)) (cls_split _ _).symm).trans ?_
    simp only [Category.assoc]
  refine (cancel_epi (𝒮[B] ▷ B)).1 ?_
  rw [antipode_mul_toCoinvariants, ← h₂, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

variable (B) in
/-- The map from `B` to the coinvariants of `B ⊗ B` preserves the unit. -/
theorem one_toCoinvariants : η[B] ≫ toCoinvariants B = one (coinvariants B) (letter B) := by
  rw [one, IsIso.inv_eq_of_inv_hom_id (cls_counit B), Category.assoc, cls_map]
  exact ((reassoc_of% inOne_comul (B := B)) (letter B ⊗ letter B).cls).symm

variable (B) in
/-- The map from `B` to the coinvariants of `B ⊗ B` is comultiplicative. -/
theorem toCoinvariants_comul : toCoinvariants B ≫ Δ[(coinvariants B).obj (letter B ⊗ letter B)] =
    Δ[B] ≫ (toCoinvariants B ⊗ₘ toCoinvariants B) := by
  have h₁ : (wordLeft (letter B) ⊗ₘ wordLeft (letter B)) ≫
      tensorCls (letter B ⊗ letter B) (letter B ⊗ letter B) ≫ coinvδ _ _ =
        (toCoinvariants B ⊗ₘ toCoinvariants B) := by
    rw [tensorCls_coinvδ, tensorHom_comp_tensorHom]
    rfl
  refine (Category.assoc _ _ _).trans ?_
  rw [Functor.obj.Δ_def, cls_map_assoc]
  exact ((reassoc_of% wordLeft_comul B) _).trans
    ((Category.assoc _ _ _).trans (congrArg (Δ[B] ≫ ·) h₁))

variable (B) in
/-- The map from `B` to the coinvariants of `B ⊗ B` preserves the counit. -/
theorem toCoinvariants_counit :
    toCoinvariants B ≫ ε[(coinvariants B).obj (letter B ⊗ letter B)] = ε[B] := by
  have h : wordLeft (letter B) ≫ (letter B ⊗ letter B).cls ≫
      ε[(coinvariants B).obj (letter B ⊗ letter B)] = (counitHom B).hom := by
    rw [Functor.obj.ε_def, cls_map_assoc, reassoc_of% wordLeft_counit]
    exact (congrArg ((counitHom B).hom ≫ ·) unitCls_coinvη).trans (Category.comp_id _)
  exact (Category.assoc _ _ _).trans h

variable (B) in
/-- The map from `B` to the coinvariants of `B ⊗ B` is a morphism of bimonoids. -/
theorem isBimonHom_toCoinvariants :
    letI := coinvariantBimon (coinvariants B) (letter B) isBraidedOplax_coinvariants
    IsBimonHom (toCoinvariants B) :=
  letI := coinvariantBimon (coinvariants B) (letter B) isBraidedOplax_coinvariants
  { one_hom := one_toCoinvariants B
    mul_hom := mul_toCoinvariants B
    hom_counit := toCoinvariants_counit B
    hom_comul := toCoinvariants_comul B }

end CentreWord

end FurtherTheorems.EtingofKazhdan

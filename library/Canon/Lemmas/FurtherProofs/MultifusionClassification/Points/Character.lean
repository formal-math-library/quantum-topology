/-
Universal characters of commutative algebras along monoidal functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centred
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Universal characters

Let `J : E ⥤ D` be a monoidal functor and `A` an algebra of `E`.  A character of `A` along `J` is a
morphism of algebras from `J A` to the unit.  It is universal if all morphisms from values of `J` to
the unit factor through it uniquely.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion

open scoped MonObj

namespace FurtherProofs.MultifusionClassification

section

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {D : Type u₁} [Category.{v₁} D]
  [MonoidalCategory D] {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D']

/-- A monoidal transformation respects the comparisons of the units. -/
theorem isMonoidal_comp_η {G G' : E ⥤ D} [G.Monoidal] [G'.Monoidal] (δ : G ⟶ G')
    (hδ : NatTrans.IsMonoidal δ) :
    δ.app (𝟙_ E) ≫ Functor.OplaxMonoidal.η G' = Functor.OplaxMonoidal.η G := by
  rw [← cancel_epi (Functor.LaxMonoidal.ε G), reassoc_of% hδ.unit, Functor.Monoidal.ε_η,
    Functor.Monoidal.ε_η]

/-- A *universal character* of an algebra `A` along a monoidal functor `J`. -/
@[ext]
structure UniversalCharacter (J : E ⥤ D) [J.Monoidal] (A : E) [MonObj A] where
  /-- The morphism to the unit. -/
  hom : J.obj A ⟶ 𝟙_ D
  /-- It is unital. -/
  one : Functor.LaxMonoidal.ε J ≫ J.map η[A] ≫ hom = 𝟙 (𝟙_ D)
  /-- It is multiplicative. -/
  mul : Functor.LaxMonoidal.μ J A A ≫ J.map μ[A] ≫ hom = (hom ⊗ₘ hom) ≫ (λ_ (𝟙_ D)).hom
  /-- It is universal. -/
  bijective (X : E) : Function.Bijective fun g : X ⟶ A => J.map g ≫ hom

omit [MonoidalCategory E] in
/-- The image of a morphism to the unit. -/
def push {J : E ⥤ D} {J' : E ⥤ D'} (Ψ : D ⥤ D') [Ψ.Monoidal] (κ : J ⋙ Ψ ≅ J') {X : E}
    (f : J.obj X ⟶ 𝟙_ D) : J'.obj X ⟶ 𝟙_ D' :=
  κ.inv.app X ≫ Ψ.map f ≫ Functor.OplaxMonoidal.η Ψ

section

variable {J : E ⥤ D} {J' : E ⥤ D'} (Ψ : D ⥤ D') [Ψ.Monoidal] (κ : J ⋙ Ψ ≅ J')

omit [MonoidalCategory E] in
theorem hom_comp_push {X : E} (f : J.obj X ⟶ 𝟙_ D) :
    κ.hom.app X ≫ push Ψ κ f = Ψ.map f ≫ Functor.OplaxMonoidal.η Ψ :=
  κ.hom_inv_id_app_assoc X _

omit [MonoidalCategory E] in
theorem map_comp_push {X Y : E} (g : X ⟶ Y) (f : J.obj Y ⟶ 𝟙_ D) :
    J'.map g ≫ push Ψ κ f = push Ψ κ (J.map g ≫ f) := by
  rw [push, push, κ.inv.naturality_assoc, Functor.comp_map, Ψ.map_comp_assoc]

variable [J.Monoidal] [J'.Monoidal]

theorem one_comp_push {A : E} [MonObj A] (f : J.obj A ⟶ 𝟙_ D) (hκ : NatTrans.IsMonoidal κ.hom) :
    Functor.LaxMonoidal.ε J' ≫ J'.map η[A] ≫ push Ψ κ f = Functor.LaxMonoidal.ε Ψ ≫
      Ψ.map (Functor.LaxMonoidal.ε J ≫ J.map η[A] ≫ f) ≫ Functor.OplaxMonoidal.η Ψ := by
  have h1 := hκ.unit
  rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at h1
  rw [map_comp_push, ← h1, Category.assoc, Category.assoc, hom_comp_push, ← Ψ.map_comp_assoc]

theorem mul_comp_push {A : E} [MonObj A] (f : J.obj A ⟶ 𝟙_ D) (hκ : NatTrans.IsMonoidal κ.hom) :
    (κ.hom.app A ⊗ₘ κ.hom.app A) ≫ Functor.LaxMonoidal.μ J' A A ≫ J'.map μ[A] ≫ push Ψ κ f =
      Functor.LaxMonoidal.μ Ψ _ _ ≫ Ψ.map (Functor.LaxMonoidal.μ J A A ≫ J.map μ[A] ≫ f) ≫
        Functor.OplaxMonoidal.η Ψ := by
  have h1 := hκ.tensor A A
  rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at h1
  rw [map_comp_push, ← reassoc_of% h1, hom_comp_push, ← Ψ.map_comp_assoc]

omit [MonoidalCategory E] [J.Monoidal] [J'.Monoidal] in
theorem tensorHom_push {X Y : E} (f : J.obj X ⟶ 𝟙_ D) (g : J.obj Y ⟶ 𝟙_ D) :
    (κ.hom.app X ⊗ₘ κ.hom.app Y) ≫ (push Ψ κ f ⊗ₘ push Ψ κ g) ≫ (λ_ (𝟙_ D')).hom =
      Functor.LaxMonoidal.μ Ψ _ _ ≫ Ψ.map ((f ⊗ₘ g) ≫ (λ_ (𝟙_ D)).hom) ≫
        Functor.OplaxMonoidal.η Ψ := by
  rw [Ψ.map_comp, Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
    Functor.Monoidal.map_leftUnitor, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom_assoc, hom_comp_push, hom_comp_push,
    ← tensorHom_comp_tensorHom_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]

/-- The image of a unital morphism is unital. -/
theorem push_one {A : E} [MonObj A] {f : J.obj A ⟶ 𝟙_ D} (hκ : NatTrans.IsMonoidal κ.hom)
    (h : Functor.LaxMonoidal.ε J ≫ J.map η[A] ≫ f = 𝟙 (𝟙_ D)) :
    Functor.LaxMonoidal.ε J' ≫ J'.map η[A] ≫ push Ψ κ f = 𝟙 (𝟙_ D') := by
  rw [one_comp_push Ψ κ f hκ, h, Ψ.map_id, Category.id_comp, Functor.Monoidal.ε_η]

/-- The image of a multiplicative morphism is multiplicative. -/
theorem push_mul {A : E} [MonObj A] {f : J.obj A ⟶ 𝟙_ D} (hκ : NatTrans.IsMonoidal κ.hom)
    (h : Functor.LaxMonoidal.μ J A A ≫ J.map μ[A] ≫ f = (f ⊗ₘ f) ≫ (λ_ (𝟙_ D)).hom) :
    Functor.LaxMonoidal.μ J' A A ≫ J'.map μ[A] ≫ push Ψ κ f =
      (push Ψ κ f ⊗ₘ push Ψ κ f) ≫ (λ_ (𝟙_ D')).hom := by
  rw [← cancel_epi (κ.hom.app A ⊗ₘ κ.hom.app A), mul_comp_push Ψ κ f hκ, h, tensorHom_push]

omit [MonoidalCategory E] [J.Monoidal] [J'.Monoidal] in
/-- The image of a morphism to the unit under a fully faithful functor is universal if the morphism
is universal. -/
theorem push_bijective_iff [Ψ.Full] [Ψ.Faithful] {A : E} (f : J.obj A ⟶ 𝟙_ D) (X : E) :
    Function.Bijective (fun g : X ⟶ A => J'.map g ≫ push Ψ κ f) ↔
      Function.Bijective fun g : X ⟶ A => J.map g ≫ f := by
  have h : (fun g : X ⟶ A => J'.map g ≫ push Ψ κ f) =
      (Iso.homCongr (κ.app X) (Functor.Monoidal.εIso Ψ).symm ∘
        (Functor.FullyFaithful.ofFullyFaithful Ψ).homEquiv) ∘ fun g : X ⟶ A => J.map g ≫ f :=
    funext fun g => map_comp_push Ψ κ g f
  rw [h]
  exact Function.Bijective.of_comp_iff' ((Equiv.bijective _).comp (Equiv.bijective _)) _

/-- The image of a universal character under a fully faithful functor. -/
def UniversalCharacter.map [Ψ.Full] [Ψ.Faithful] (hκ : NatTrans.IsMonoidal κ.hom) {A : E} [MonObj A]
    (χ : UniversalCharacter J A) : UniversalCharacter J' A where
  hom := push Ψ κ χ.hom
  one := push_one Ψ κ hκ χ.one
  mul := push_mul Ψ κ hκ χ.mul
  bijective X := (push_bijective_iff Ψ κ χ.hom X).2 (χ.bijective X)

/-- Universal characters are transported bijectively along fully faithful functors. -/
theorem UniversalCharacter.map_bijective [Ψ.Full] [Ψ.Faithful] (hκ : NatTrans.IsMonoidal κ.hom)
    {A : E} [MonObj A] :
    Function.Bijective (UniversalCharacter.map Ψ κ hκ : UniversalCharacter J A → _) := by
  have hi {X : D} {f g : X ⟶ 𝟙_ D} (h : Ψ.map f ≫ Functor.OplaxMonoidal.η Ψ =
      Ψ.map g ≫ Functor.OplaxMonoidal.η Ψ) : f = g :=
    Ψ.map_injective ((cancel_mono _).1 h)
  refine ⟨fun χ χ' h => UniversalCharacter.ext (hi ?_), fun χ' => ?_⟩
  · rw [← hom_comp_push Ψ κ, ← hom_comp_push Ψ κ]
    exact congrArg (fun t => _ ≫ UniversalCharacter.hom t) h
  · obtain ⟨f, hf⟩ := Ψ.map_surjective (κ.hom.app A ≫ χ'.hom ≫ Functor.LaxMonoidal.ε Ψ)
    have h : push Ψ κ f = χ'.hom := by
      rw [← cancel_epi (κ.hom.app A), hom_comp_push, hf]
      simp
    refine ⟨⟨f, hi ?_, hi ?_, fun X => ?_⟩, UniversalCharacter.ext h⟩
    · rw [← cancel_epi (Functor.LaxMonoidal.ε Ψ), ← one_comp_push Ψ κ f hκ, h, χ'.one]
      simp
    · rw [← cancel_epi (Functor.LaxMonoidal.μ Ψ _ _), ← mul_comp_push Ψ κ f hκ, h, χ'.mul,
        ← tensorHom_push Ψ κ, h]
    · rw [← push_bijective_iff Ψ κ, h]
      exact χ'.bijective X

end

end

/-! ### Central functors of linear Gray monoids -/

section

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {X Y Z : CentralCat.{w, u} k (Fin 1) E} {a : E}

/-- The image of a morphism from a value of the central functor to the unit. -/
abbrev pushCentral (Φ : X ⟶ Y) (f : (X.central.fn 0).obj a ⟶ 𝟙_ (X.toGrayCat.EndUnit 0)) :
    (Y.central.fn 0).obj a ⟶ 𝟙_ (Y.toGrayCat.EndUnit 0) :=
  push (Φ.functor.endMap 0) (Φ.compat.iso 0) f

theorem pushCentral_id (f : (X.central.fn 0).obj a ⟶ 𝟙_ (X.toGrayCat.EndUnit 0)) :
    pushCentral (𝟙 X) f = f :=
  (Category.id_comp _).trans (Category.comp_id _)

theorem pushCentral_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z)
    (f : (X.central.fn 0).obj a ⟶ 𝟙_ (X.toGrayCat.EndUnit 0)) :
    pushCentral (Φ ≫ Ψ) f = pushCentral Ψ (pushCentral Φ f) := by
  rw [← cancel_epi (((Φ ≫ Ψ).compat.iso 0).hom.app a)]
  refine (hom_comp_push _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (CentralCat.comp_app Φ Ψ 0 a)).symm
  have h {X Y : CentralCat.{w, u} k (Fin 1) E} (Φ : X ⟶ Y) :
    Functor.OplaxMonoidal.η (Φ.functor.endMap 0) = eqToHom (Φ.functor.endMap_id 0) := rfl
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (hom_comp_push (Ψ.functor.endMap 0) (Ψ.compat.iso 0) (pushCentral Φ f)))))).symm
  rw [← Functor.map_comp_assoc, hom_comp_push]
  refine (congrArg (· ≫ _) (CentralCat.endMap_comp_map Φ Ψ f)).trans ?_
  rw [h, h, h]
  simp only [Category.assoc, eqToHom_trans, Functor.map_comp, eqToHom_map]

end

/-! ### Universal characters of multifusion 2-categories -/

section

variable {k : Type w} [Field k] {E : Type u₁} [Category.{w} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

/-- The functor on the endomorphisms of the unit given by a weak equivalence is an equivalence. -/
instance {C C' : Centred k E} (Φ : C ⟶ C') : (Φ.1.functor.endMap 0).IsEquivalence := by
  have := Φ.2.isEquivalence 0 0 (C.toCentralCat.toGrayCat.unit 0) (C.toCentralCat.toGrayCat.unit 0)
  have : (LinearTwoCat.castEnd (Φ.1.functor.obj_unit 0)).IsEquivalence := by
    generalize Φ.1.functor.obj_unit 0 = h
    revert h
    generalize C'.toCentralCat.toGrayCat.unit 0 = b
    rintro rfl
    exact inferInstanceAs (𝟭 _).IsEquivalence
  exact inferInstanceAs (_ ⋙ LinearTwoCat.castEnd _).IsEquivalence

variable (k) in
/-- The universal characters of an algebra along the central functors of multifusion
2-categories. -/
def characters (A : E) [MonObj A] : Centred k E ⥤ Type w where
  obj C := UniversalCharacter (C.toCentralCat.central.fn 0) A
  map Φ := ↾UniversalCharacter.map (Φ.1.functor.endMap 0) (Φ.1.compat.iso 0)
    (Φ.1.compat.isMonoidal 0)
  map_id C := by
    ext χ
    exact pushCentral_id χ.hom
  map_comp Φ Φ' := by
    ext χ
    exact pushCentral_comp Φ.1 Φ'.1 χ.hom

/-- Weak equivalences carry universal characters bijectively. -/
theorem isIso_characters_map (A : E) [MonObj A] {C C' : Centred k E} (Φ : C ⟶ C') :
    IsIso ((characters k A).map Φ) :=
  (isIso_iff_bijective _).2 (UniversalCharacter.map_bijective _ _ (Φ.1.compat.isMonoidal 0))

end

end FurtherProofs.MultifusionClassification

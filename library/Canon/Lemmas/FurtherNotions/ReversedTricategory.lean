/-
Reversed 3-morphisms.
-/
import Canon.CategoryTheory.Tricategory.Algebraic

/-!
# Reversed 3-morphisms

A bicategory has a dual with the same objects and 1-morphisms, and with the 2-morphisms in the other
direction. Pseudofunctors and their adjoint equivalences have duals as well, and a tricategory stays
one when all of its 3-morphisms are reversed. Here are the parts of the reversed tricategory.

## Main definitions

* `FurtherNotions.ReversedTricategory.Reversed`: a bicategory with reversed 2-morphisms.
* `FurtherNotions.ReversedTricategory.revFunctor`: a pseudofunctor, on reversed 2-morphisms.
* `FurtherNotions.ReversedTricategory.revEquivalence`: an adjoint equivalence of pseudofunctors, on
  reversed 2-morphisms.

## Main results

* `FurtherNotions.ReversedTricategory.rev_associahedron`: the axiom on composites of five.
* `FurtherNotions.ReversedTricategory.rev_unitPrisms`: the two unit axioms.
-/

universe w v u u₀ w₁ v₁ u₁

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans

namespace FurtherNotions.ReversedTricategory

/-! ### Bicategories -/

/-- The objects of a bicategory, for the bicategory with reversed 2-morphisms. -/
def Reversed (B : Type u) : Type u := B

section

variable {B : Type u} [Bicategory.{w, v} B]

/-- The 1-morphisms between two objects, for the category with reversed 2-morphisms. -/
def RevHom (a b : B) : Type v := a ⟶ b

instance revCategory (a b : B) : Category.{w} (RevHom a b) where
  Hom f g := @Quiver.Hom (a ⟶ b) _ g f
  id f := @CategoryStruct.id (a ⟶ b) _ f
  comp p q := @CategoryStruct.comp (a ⟶ b) _ _ _ _ q p
  id_comp p := @Category.comp_id (a ⟶ b) _ _ _ p
  comp_id p := @Category.id_comp (a ⟶ b) _ _ _ p
  assoc p q r := (@Category.assoc (a ⟶ b) _ _ _ _ _ r q p).symm

/-- An invertible 2-morphism, between the same 1-morphisms when 2-morphisms are reversed. -/
def rev {a b : B} {f g : a ⟶ b} (e : f ≅ g) : @Iso (RevHom a b) _ f g :=
  ⟨e.inv, e.hom, e.hom_inv_id, e.inv_hom_id⟩

instance : Bicategory.{w, v} (Reversed B) where
  Hom a b := @RevHom B _ a b
  homCategory a b := @revCategory B _ a b
  id a := @CategoryStruct.id B _ a
  comp f g := @CategoryStruct.comp B _ _ _ _ f g
  whiskerLeft f _ _ η := @Bicategory.whiskerLeft B _ _ _ _ f _ _ η
  whiskerRight η h := @Bicategory.whiskerRight B _ _ _ _ _ _ η h
  associator f g h := rev (@Bicategory.associator B _ _ _ _ _ f g h)
  leftUnitor f := rev (@Bicategory.leftUnitor B _ _ _ f)
  rightUnitor f := rev (@Bicategory.rightUnitor B _ _ _ f)
  whiskerLeft_id f g := @Bicategory.whiskerLeft_id B _ _ _ _ f g
  whiskerLeft_comp f _ _ _ η θ := @Bicategory.whiskerLeft_comp B _ _ _ _ f _ _ _ θ η
  id_whiskerLeft η := (by simp : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
    𝟙 a ◁ η = ((λ_ f).hom ≫ η) ≫ (λ_ g).inv) η
  comp_whiskerLeft f g _ _ η := (by simp : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d}
    (η : h ⟶ h'), (f ≫ g) ◁ η = ((α_ f g h).hom ≫ f ◁ g ◁ η) ≫ (α_ f g h').inv) f g η
  id_whiskerRight f g := @Bicategory.id_whiskerRight B _ _ _ _ f g
  comp_whiskerRight η θ i := @Bicategory.comp_whiskerRight B _ _ _ _ _ _ _ θ η i
  whiskerRight_id η := (by simp : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
    η ▷ 𝟙 b = ((ρ_ f).hom ≫ η) ≫ (ρ_ g).inv) η
  whiskerRight_comp η g h := (by simp : ∀ {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c)
    (h : c ⟶ d), η ▷ (g ≫ h) = ((α_ f g h).inv ≫ η ▷ g ▷ h) ≫ (α_ f' g h).hom) η g h
  whisker_assoc f _ _ η h := (by simp : ∀ {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g')
    (h : c ⟶ d), (f ◁ η) ▷ h = ((α_ f g h).hom ≫ f ◁ η ▷ h) ≫ (α_ f g' h).inv) f η h
  whisker_exchange η θ := (@Bicategory.whisker_exchange B _ _ _ _ _ _ _ _ η θ).symm
  pentagon f g h i := (by simp : ∀ {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e), (f ◁ (α_ g h i).inv ≫ (α_ f (g ≫ h) i).inv) ≫ (α_ f g h).inv ▷ i =
      (α_ f g (h ≫ i)).inv ≫ (α_ (f ≫ g) h i).inv) f g h i
  triangle f g := @Bicategory.triangle_assoc_comp_left_inv B _ _ _ _ f g

/-! ### Pseudofunctors -/

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- A pseudofunctor, on reversed 2-morphisms. -/
def revFunctor (F : B ⥤ᵖ C) : Reversed B ⥤ᵖ Reversed C where
  obj a := F.obj a
  map f := F.map f
  map₂ η := F.map₂ η
  map₂_id f := F.map₂_id f
  map₂_comp η θ := F.map₂_comp θ η
  mapId a := rev (F.mapId a)
  mapComp f g := rev (F.mapComp f g)
  map₂_whisker_left f _ _ η := (by simp : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    F.map₂ (f ◁ η) = ((F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η) ≫ (F.mapComp f h).inv) f η
  map₂_whisker_right η h := (by simp : ∀ {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
    F.map₂ (η ▷ h) = ((F.mapComp f h).hom ≫ F.map₂ η ▷ F.map h) ≫ (F.mapComp g h).inv) η h
  map₂_associator {a b c d} f g h := congrArg Iso.inv
    (a₁ := F.map₂Iso (@associator B _ a b c d f g h))
    (a₂ := F.mapComp _ _ ≪≫ whiskerRightIso (F.mapComp _ _) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (F.mapComp _ _).symm ≪≫ (F.mapComp _ _).symm)
    (Iso.ext (F.map₂_associator f g h))
  map₂_left_unitor {a b} f := congrArg Iso.inv (a₁ := F.map₂Iso (@leftUnitor B _ a b f))
    (a₂ := F.mapComp _ _ ≪≫ whiskerRightIso (F.mapId _) _ ≪≫ λ_ _) (Iso.ext (F.map₂_left_unitor f))
  map₂_right_unitor {a b} f := congrArg Iso.inv (a₁ := F.map₂Iso (@rightUnitor B _ a b f))
    (a₂ := F.mapComp _ _ ≪≫ whiskerLeftIso _ (F.mapId _) ≪≫ ρ_ _) (Iso.ext (F.map₂_right_unitor f))

variable {F G : B ⥤ᵖ C}

/-- A transformation, on reversed 2-morphisms. -/
def revTrans (θ : F ⟶ G) : revFunctor F ⟶ revFunctor G where
  app a := θ.app a
  naturality f := rev (θ.naturality f)
  naturality_naturality η := (fun {a b : B} {f g : a ⟶ b} (η : f ⟶ g) =>
    (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (θ.naturality_naturality η)).trans
      (Category.assoc _ _ _)) : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      (θ.naturality f).inv ≫ F.map₂ η ▷ θ.app b = θ.app a ◁ G.map₂ η ≫ (θ.naturality g).inv) η
  naturality_id a := congrArg Iso.inv (a₁ := θ.naturality _ ≪≫ whiskerLeftIso _ (G.mapId _))
    (a₂ := whiskerRightIso (F.mapId _) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm) (Iso.ext (θ.naturality_id a))
  naturality_comp f g := congrArg Iso.inv
    (a₁ := θ.naturality _ ≪≫ whiskerLeftIso _ (G.mapComp _ _))
    (a₂ := whiskerRightIso (F.mapComp _ _) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (θ.naturality _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (θ.naturality _) _ ≪≫ α_ _ _ _)
    (Iso.ext (θ.naturality_comp f g))

/-- A modification, on reversed 2-morphisms. -/
def revModification {θ ι : F ⟶ G} (Γ : ι ⟶ θ) : revTrans θ ⟶ revTrans ι where
  as.app a := Γ.as.app a
  as.naturality f := (fun {a b : B} (f : a ⟶ b) =>
    (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (Γ.as.naturality f)).trans
      (Category.assoc _ _ _)) :
    ∀ {a b : B} (f : a ⟶ b), (ι.naturality f).inv ≫ F.map f ◁ Γ.as.app b =
      Γ.as.app a ▷ G.map f ≫ (θ.naturality f).inv) f

/-- An invertible modification, on reversed 2-morphisms. -/
def revIso {θ ι : F ⟶ G} (Γ : θ ≅ ι) : revTrans θ ≅ revTrans ι where
  hom := revModification Γ.inv
  inv := revModification Γ.hom
  hom_inv_id := congrArg revModification Γ.hom_inv_id
  inv_hom_id := congrArg revModification Γ.inv_hom_id

/-- An adjoint equivalence of pseudofunctors, on reversed 2-morphisms. -/
def revEquivalence (e : F ≌ G) : revFunctor F ≌ revFunctor G where
  hom := revTrans e.hom
  inv := revTrans e.inv
  unit := revIso e.unit
  counit := revIso e.counit
  left_triangle := congrArg revIso e.left_triangle

end

/-- A 2-morphism of a locally discrete bicategory, in the other direction. -/
def symm {A : Type u₁} [Category.{v₁} A] {a b : LocallyDiscrete A} {f g : a ⟶ b} (η : f ⟶ g) :
    g ⟶ f :=
  ⟨⟨η.down.down.symm⟩⟩

/-- A pseudofunctor on a locally discrete bicategory, with reversed 2-morphisms in its target. -/
def revDiscrete {A : Type u₁} [Category.{v₁} A] {B : Type u} [Bicategory.{w, v} B]
    (F : LocallyDiscrete A ⥤ᵖ B) : LocallyDiscrete A ⥤ᵖ Reversed B where
  obj x := F.obj x
  map f := F.map f
  map₂ η := F.map₂ (symm η)
  map₂_id f := F.map₂_id f
  map₂_comp η θ := F.map₂_comp (symm θ) (symm η)
  mapId x := rev (F.mapId x)
  mapComp f g := rev (F.mapComp f g)
  map₂_whisker_left f _ _ η := (revFunctor F).map₂_whisker_left f (symm η)
  map₂_whisker_right η f := (revFunctor F).map₂_whisker_right (symm η) f
  map₂_associator f g h := (revFunctor F).map₂_associator f g h
  map₂_left_unitor f := (revFunctor F).map₂_left_unitor f
  map₂_right_unitor f := (revFunctor F).map₂_right_unitor f

/-! ### Tricategories -/

/-- The law of a modification, with reversed 2-morphisms. -/
theorem rev_commutes {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'}
    {x y : a ⟶ a'} {x' y' : b ⟶ b'} {n : f ≫ x' ≅ x ≫ g} {m : f ≫ y' ≅ y ≫ g} {k : x ≅ y}
    {k' : x' ≅ y'} (h : f ◁ k'.hom ≫ m.hom = n.hom ≫ k.hom ▷ g) :
    m.inv ≫ f ◁ k'.inv = k.inv ▷ g ≫ n.inv :=
  congrArg Iso.inv (a₁ := whiskerLeftIso f k' ≪≫ m) (a₂ := n ≪≫ whiskerRightIso k g) (Iso.ext h)

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c)
  (id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a)
  (associator : ∀ a b c d : Obj, assocSource comp a b c d ≌ assocTarget comp a b c d)
  (leftUnitor : ∀ a b : Obj, idComp comp id a b ≌ Pseudofunctor.id (Hom a b))
  (rightUnitor : ∀ a b : Obj, compId comp id a b ≌ Pseudofunctor.id (Hom a b))
  {π : ∀ {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e),
    compHom comp (assocApp associator A B C) (𝟙 D) ≫ assocApp associator A (compObj comp B C) D ≫
        compHom comp (𝟙 A) (assocApp associator B C D) ≅
      assocApp associator (compObj comp A B) C D ≫ assocApp associator A B (compObj comp C D)}
  {μ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B) ≅
      compHom comp (rApp rightUnitor A) (𝟙 B)}
  {ℓ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B) ≅
      compHom comp (lApp leftUnitor A) (𝟙 B)}
  {ρ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator A B (idObj id c) ≫ compHom comp (𝟙 A) (rApp rightUnitor B) ≅
      rApp rightUnitor (compObj comp A B)}

/-- The axiom on composites of five, with reversed 3-morphisms. -/
theorem rev_associahedron (hπ : Associahedron (comp := comp) (associator := associator) π) :
    Associahedron (Hom := fun a b => Reversed (Hom a b))
      (comp := fun a b c => revFunctor (comp a b c))
      (associator := fun a b c d => revEquivalence (associator a b c d))
      fun A B C D => rev (π A B C D) := by
  intro a b c d e o (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e) (E : Hom e o)
  have h := congrArg Iso.inv
    (a₁ := whiskerRightIso
        (compIso3 comp (π A B C D) (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E))))
        (assocApp associator A (compObj comp B (compObj comp C D)) E ≫
          compHom comp (𝟙 A) (assocApp associator B (compObj comp C D) E) ≫
          compHom comp (𝟙 A) (compHom comp (𝟙 B) (assocApp associator C D E))) ≪⊗≫
      whiskerLeftIso (compHom comp (assocApp associator (compObj comp A B) C D) (𝟙 E))
        (whiskerRightIso (π A B (compObj comp C D) E)
          (compHom comp (𝟙 A) (compHom comp (𝟙 B) (assocApp associator C D E)))) ≪⊗≫
      whiskerLeftIso (compHom comp (assocApp associator (compObj comp A B) C D) (𝟙 E))
        (whiskerLeftIso (assocApp associator (compObj comp A B) (compObj comp C D) E)
          ((assocNat associator (𝟙 A) (𝟙 B) (assocApp associator C D E)).symm ≪≫
            whiskerRightIso (compHomIso comp (compIdIso comp A B)
                (Iso.refl (assocApp associator C D E)))
              (assocApp associator A B (compObj comp C (compObj comp D E))))) ≪⊗≫
      whiskerRightIso (π (compObj comp A B) C D E)
        (assocApp associator A B (compObj comp C (compObj comp D E))))
    (a₂ := Iso.refl _ ≪⊗≫
      whiskerLeftIso (compHom comp (compHom comp (assocApp associator A B C) (𝟙 D)) (𝟙 E) ≫
          compHom comp (assocApp associator A (compObj comp B C) D) (𝟙 E))
        (whiskerRightIso (assocNat associator (𝟙 A) (assocApp associator B C D) (𝟙 E))
          (compHom comp (𝟙 A) (assocApp associator B (compObj comp C D) E) ≫
            compHom comp (𝟙 A) (compHom comp (𝟙 B) (assocApp associator C D E)))) ≪⊗≫
      whiskerLeftIso (compHom comp (compHom comp (assocApp associator A B C) (𝟙 D)) (𝟙 E) ≫
          compHom comp (assocApp associator A (compObj comp B C) D) (𝟙 E) ≫
          assocApp associator A (compObj comp (compObj comp B C) D) E)
        (compIso3 comp (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π B C D E)) ≪⊗≫
      whiskerLeftIso (compHom comp (compHom comp (assocApp associator A B C) (𝟙 D)) (𝟙 E))
        (whiskerRightIso (π A (compObj comp B C) D E)
          (compHom comp (𝟙 A) (assocApp associator B C (compObj comp D E)))) ≪⊗≫
      whiskerRightIso (assocNat associator (assocApp associator A B C) (𝟙 D) (𝟙 E) ≪≫
          whiskerLeftIso (assocApp associator (compObj comp (compObj comp A B) C) D E)
            (compHomIso comp (Iso.refl (assocApp associator A B C)) (compIdIso comp D E)))
        (assocApp associator A (compObj comp B C) (compObj comp D E) ≫
          compHom comp (𝟙 A) (assocApp associator B C (compObj comp D E))) ≪⊗≫
      whiskerLeftIso (assocApp associator (compObj comp (compObj comp A B) C) D E)
        (π A B C (compObj comp D E)) ≪⊗≫ Iso.refl _)
    (Iso.ext (hπ A B C D E))
  exact h

set_option maxHeartbeats 400000 in
/-- The two unit axioms, with reversed 3-morphisms. -/
theorem rev_unitPrisms (hπ : UnitPrisms (comp := comp) (id := id) (associator := associator)
      (leftUnitor := leftUnitor) (rightUnitor := rightUnitor) π μ ℓ ρ) :
    UnitPrisms (Hom := fun a b => Reversed (Hom a b))
      (comp := fun a b c => revFunctor (comp a b c)) (id := fun a => revDiscrete (id a))
      (associator := fun a b c d => revEquivalence (associator a b c d))
      (leftUnitor := fun a b => revEquivalence (leftUnitor a b))
      (rightUnitor := fun a b => revEquivalence (rightUnitor a b))
      (fun A B C D => rev (π A B C D)) (fun A B => rev (μ A B)) (fun A B => rev (ℓ A B))
      fun A B => rev (ρ A B) := by
  refine ⟨fun {a b c d} (A : Hom a b) (C : Hom b c) (D : Hom c d) => ?_,
    fun {a b c d} (A : Hom a b) (A' : Hom b c) (D : Hom c d) => ?_⟩
  · have h := congrArg Iso.inv
      (a₁ := whiskerLeftIso (compHom comp (assocApp associator A (idObj id _) C) (𝟙 D) ≫
            assocApp associator A (compObj comp (idObj id _) C) D)
          (compTensorator comp (𝟙 A) (𝟙 A) (assocApp associator (idObj id _) C D)
              (lApp leftUnitor (compObj comp C D)) ≪≫
            compHomIso comp (λ_ (𝟙 A)) (ℓ C D)).symm ≪⊗≫
        whiskerRightIso (π A (idObj id _) C D)
          (compHom comp (𝟙 A) (lApp leftUnitor (compObj comp C D))) ≪⊗≫
        whiskerLeftIso (assocApp associator (compObj comp A (idObj id _)) C D)
          (μ A (compObj comp C D)))
      (a₂ := Iso.refl _ ≪⊗≫
        whiskerLeftIso (compHom comp (assocApp associator A (idObj id _) C) (𝟙 D))
          (assocNat associator (𝟙 A) (lApp leftUnitor C) (𝟙 D)).symm ≪⊗≫
        whiskerRightIso (compTensorator comp (assocApp associator A (idObj id _) C)
              (compHom comp (𝟙 A) (lApp leftUnitor C)) (𝟙 D) (𝟙 D) ≪≫
            compHomIso comp (μ A C) (λ_ (𝟙 D))) (assocApp associator A C D) ≪⊗≫
        assocNat associator (rApp rightUnitor A) (𝟙 C) (𝟙 D) ≪⊗≫
        whiskerLeftIso (assocApp associator (compObj comp A (idObj id _)) C D)
          (compHomIso comp (Iso.refl (rApp rightUnitor A)) (compIdIso comp C D)) ≪⊗≫
        Iso.refl _)
      (Iso.ext (hπ.1 A C D))
    exact h
  · have h := congrArg Iso.inv
      (a₁ := whiskerLeftIso (compHom comp (assocApp associator A A' (idObj id _)) (𝟙 D) ≫
            assocApp associator A (compObj comp A' (idObj id _)) D)
          (compTensorator comp (𝟙 A) (𝟙 A) (assocApp associator A' (idObj id _) D)
              (compHom comp (𝟙 A') (lApp leftUnitor D)) ≪≫
            compHomIso comp (λ_ (𝟙 A)) (μ A' D)).symm ≪⊗≫
        whiskerRightIso (π A A' (idObj id _) D)
          (compHom comp (𝟙 A) (compHom comp (𝟙 A') (lApp leftUnitor D))))
      (a₂ := Iso.refl _ ≪⊗≫
        whiskerLeftIso (compHom comp (assocApp associator A A' (idObj id _)) (𝟙 D))
          (assocNat associator (𝟙 A) (rApp rightUnitor A') (𝟙 D)).symm ≪⊗≫
        whiskerRightIso (compTensorator comp (assocApp associator A A' (idObj id _))
              (compHom comp (𝟙 A) (rApp rightUnitor A')) (𝟙 D) (𝟙 D) ≪≫
            compHomIso comp (ρ A A') (λ_ (𝟙 D))) (assocApp associator A A' D) ≪⊗≫
        whiskerRightIso (μ (compObj comp A A') D).symm
          (assocApp associator A A' D) ≪⊗≫
        whiskerLeftIso (assocApp associator (compObj comp A A') (idObj id _) D)
          (whiskerRightIso (compHomIso comp (compIdIso comp A A').symm
              (Iso.refl (lApp leftUnitor D))) (assocApp associator A A' D) ≪≫
            assocNat associator (𝟙 A) (𝟙 A') (lApp leftUnitor D)) ≪⊗≫ Iso.refl _)
      (Iso.ext (hπ.2 A A' D))
    exact h

end FurtherNotions.ReversedTricategory

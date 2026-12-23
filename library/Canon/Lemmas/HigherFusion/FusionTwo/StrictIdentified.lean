import Canon.HigherFusion.FusionTwo.Classification.Multifusion

/-!
# Strict equivalences of identified multifusion 2-categories

The strict monoidal 2-functors among the compatible monoidal equivalences of identified multifusion
2-categories form a category with the same objects.

## Main definitions

* `HigherFusion.StrictIdentified π`: the category of identified multifusion 2-categories and strict
  compatible equivalences.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory TensorCat

namespace HigherFusion

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F]

/-- Identified multifusion 2-categories, with strict equivalences. -/
def StrictIdentified (π : E ⥤ F) [π.Braided] := IdentifiedMultifusion.{w, u} (k := k) π

namespace StrictIdentified

variable {π : E ⥤ F} [π.Braided]

/-- A *strict compatible equivalence* between identified multifusion 2-categories: a strict monoidal
2-functor whose underlying 2-functor is an equivalence, with monoidal isomorphisms between the
functors from `E` to the central endomorphisms and between those from `F` to the Müger centres,
which agree along `π`. -/
structure Hom (X Y : StrictIdentified.{w, u} (k := k) π) where
  /-- The monoidal 2-functor with its compatibility on central endomorphisms. -/
  toHom : X.toCentralCat ⟶ Y.toCentralCat
  /-- The underlying 2-functor is an equivalence. -/
  isEquivalence : (toHom.functor.fn 0 0).IsEquivalence
  /-- The compatibility on Müger centres. -/
  centreIso : X.identification.centre ⋙ toHom.functor.endMap 0 ≅ Y.identification.centre
  /-- It is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal centreIso.hom
  /-- The two compatibilities agree along `π`. -/
  square (e : E) : (toHom.functor.endMap 0).map (X.identification.square.hom.app e) ≫
      centreIso.hom.app (π.obj e) =
    (toHom.compat.iso 0).hom.app e ≫ Y.identification.square.hom.app e

/-- Equivalences with the same 2-functor and the same compatibilities are equal. -/
theorem Hom.ext' {X Y : StrictIdentified.{w, u} (k := k) π} {f g : Hom X Y}
    (h : f.toHom = g.toHom) (h' : ∀ z, HEq (f.centreIso.hom.app z) (g.centreIso.hom.app z)) :
    f = g := by
  obtain ⟨F, hF, i, hi, hs⟩ := f
  obtain ⟨G, hG, j, hj, ht⟩ := g
  dsimp only at h h'
  subst h
  obtain rfl : i = j := Iso.ext (NatTrans.ext (funext fun z => eq_of_heq (h' z)))
  rfl

/-- The identity is an equivalence. -/
theorem isEquivalence_id (X : StrictIdentified.{w, u} (k := k) π) :
    (LinearGrayCat.Functor.fn (𝟙 X.toCentralCat : X.toCentralCat ⟶ _).functor 0 0).IsEquivalence :=
  LinearTwoFun.isEquivalence_id _

/-- The compatibility of the identity on Müger centres is monoidal. -/
theorem isMonoidal_id (X : StrictIdentified.{w, u} (k := k) π) :
    NatTrans.IsMonoidal (F₁ := X.identification.centre ⋙
        (𝟙 X.toCentralCat : X.toCentralCat ⟶ _).functor.endMap 0)
      (F₂ := X.identification.centre)
      (CategoryTheory.Functor.rightUnitor X.identification.centre).hom :=
  ⟨by
    rw [CategoryTheory.Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε]
    exact (Category.comp_id _).trans (Category.id_comp _), fun a b => by
    rw [CategoryTheory.Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ]
    refine ((Category.comp_id _).trans (Category.id_comp _)).trans ?_
    exact ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm⟩

/-- The compatibilities of the identity agree along `π`. -/
theorem square_id (X : StrictIdentified.{w, u} (k := k) π) (e : E) :
    ((𝟙 X.toCentralCat : X.toCentralCat ⟶ _).functor.endMap 0).map
        (X.identification.square.hom.app e) ≫
        (CategoryTheory.Functor.rightUnitor X.identification.centre).hom.app (π.obj e) =
      ((𝟙 X.toCentralCat : X.toCentralCat ⟶ _).compat.iso 0).hom.app e ≫
        X.identification.square.hom.app e :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identity. -/
protected def Hom.id (X : StrictIdentified.{w, u} (k := k) π) : Hom X X where
  toHom := 𝟙 X.toCentralCat
  isEquivalence := isEquivalence_id X
  centreIso := CategoryTheory.Functor.rightUnitor _
  isMonoidal := isMonoidal_id X
  square := square_id X

variable {X Y Z : StrictIdentified.{w, u} (k := k) π}

/-- The compatibility of a composite on Müger centres. -/
def compIso (f : Hom X Y) (g : Hom Y Z) :
    X.identification.centre ⋙ (f.toHom ≫ g.toHom).functor.endMap 0 ≅ Z.identification.centre :=
  CategoryTheory.Functor.isoWhiskerLeft X.identification.centre
      (CentralCat.endMapCompIso f.toHom g.toHom 0) ≪≫
    (CategoryTheory.Functor.associator X.identification.centre (f.toHom.functor.endMap 0)
      (g.toHom.functor.endMap 0)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight f.centreIso (g.toHom.functor.endMap 0) ≪≫ g.centreIso

/-- A component of the compatibility of a composite. -/
theorem compIso_app (f : Hom X Y) (g : Hom Y Z) (z : F) : (compIso f g).hom.app z =
    eqToHom (Functor.congr_obj (CentralCat.endMap_comp_eq f.toHom g.toHom 0) _) ≫
      (g.toHom.functor.endMap 0).map (f.centreIso.hom.app z) ≫ g.centreIso.hom.app z := by
  simp [compIso, CentralCat.endMapCompIso]

/-- The compatibility of a composite is monoidal. -/
theorem isMonoidal_compIso (f : Hom X Y) (g : Hom Y Z) :
    NatTrans.IsMonoidal (compIso f g).hom := by
  have := f.isMonoidal
  have := g.isMonoidal
  dsimp only [compIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.isoWhiskerLeft_hom,
    CategoryTheory.Functor.isoWhiskerRight_hom]
  infer_instance

/-- The composite is an equivalence. -/
theorem isEquivalence_comp (f : Hom X Y) (g : Hom Y Z) :
    ((f.toHom ≫ g.toHom).functor.fn 0 0).IsEquivalence :=
  f.isEquivalence.comp g.isEquivalence

/-- The compatibilities of a composite agree along `π`. -/
theorem square_comp (f : Hom X Y) (g : Hom Y Z) (e : E) :
    ((f.toHom ≫ g.toHom).functor.endMap 0).map (X.identification.square.hom.app e) ≫
        (compIso f g).hom.app (π.obj e) =
      ((f.toHom ≫ g.toHom).compat.iso 0).hom.app e ≫ Z.identification.square.hom.app e := by
  have hf := congrArg (g.toHom.functor.endMap 0).map (f.square e)
  rw [Functor.map_comp, Functor.map_comp] at hf
  rw [compIso_app, CentralCat.endMap_comp_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine Eq.trans (congrArg (eqToHom _ ≫ ·) ?_) (((congrArg (· ≫ _)
    (CentralCat.comp_app f.toHom g.toHom 0 e)).trans (Category.assoc _ _ _)).trans
      (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _))).symm
  rw [← g.square e, reassoc_of% hf]

/-- The composite of two compatible monoidal equivalences. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  toHom := f.toHom ≫ g.toHom
  isEquivalence := isEquivalence_comp f g
  centreIso := compIso f g
  isMonoidal := isMonoidal_compIso f g
  square := square_comp f g

private theorem eqToHom_shift {C : Type*} [Category C] {a a' a'' b m m' n : C} (h₁ : a = a')
    (h₂ : a' = a'') (h₃ : a = b) (h₄ : b = a'') (f : a'' ⟶ m) (h₅ : m = m') (h₆ : m' = m)
    (g : m ⟶ n) : eqToHom h₁ ≫ eqToHom h₂ ≫ f ≫ g =
      eqToHom h₃ ≫ (eqToHom h₄ ≫ f ≫ eqToHom h₅) ≫ eqToHom h₆ ≫ g := by
  subst h₁; subst h₂; subst h₃; subst h₅; simp

/-- Identified multifusion 2-categories and compatible monoidal equivalences form a category. -/
instance category : Category (StrictIdentified.{w, u} (k := k) π) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext' (Category.id_comp _) fun z => heq_of_eq <|
    (compIso_app _ _ _).trans <| (Category.id_comp _).trans <|
      (congrArg (· ≫ _) ((f.toHom.functor.endMap 0).map_id _)).trans (Category.id_comp _)
  comp_id f := Hom.ext' (Category.comp_id _) fun z => heq_of_eq <|
    (compIso_app _ _ _).trans <| (Category.id_comp _).trans (Category.comp_id _)
  assoc f g h := Hom.ext' (Category.assoc _ _ _) fun z => by
    refine heq_of_eq ((compIso_app (f.comp g) h z).trans
      (Eq.trans ?_ (compIso_app f (g.comp h) z).symm))
    have h₁ := (congrArg (h.toHom.functor.endMap 0).map (compIso_app f g z)).trans
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map _ _)
        (Functor.map_comp _ _ _)))
    refine (congrArg (fun t => eqToHom _ ≫ t ≫ h.centreIso.hom.app z) h₁).trans ?_
    refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (congrArg₂ (· ≫ ·)
      (CentralCat.endMap_comp_map g.toHom h.toHom _).symm (compIso_app g h z).symm))
    exact (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (eqToHom _ ≫ eqToHom _ ≫ ·) (Category.assoc _ _ _)).trans (eqToHom_shift ..))

end StrictIdentified

end HigherFusion

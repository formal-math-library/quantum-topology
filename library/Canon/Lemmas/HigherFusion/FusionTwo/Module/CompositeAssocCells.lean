import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeUnit

/-!
# The cells of the associativity equation of a composite of module 2-functors

The cells of an action over an identity of `C` are those of the pseudofunctor `z ↦ 𝟙 a ▷ z`, and
the squares of `χ` and of the associativity are natural at merged cells.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

namespace ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (D : ActionData MC M) (a : C)

/-- The pseudofunctor `z ↦ 𝟙 a ▷ z`. -/
abbrev actLeft : M ⥤ᵖ M := (Prod.sectR a M).toPseudofunctor.comp D.act

/-- The inverse comparison of `actLeft` at a composite. -/
theorem actLeft_mapComp_inv {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    ((D.actLeft a).mapComp f g).inv = (D.actComp (𝟙 a) (𝟙 a) f g).hom ≫
      (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (f ≫ g))).hom := by
  change (D.act.mapComp (𝟙 a ×ₘ f) (𝟙 a ×ₘ g)).inv ≫
    D.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ (f ≫ g)) (g := 𝟙 a ×ₘ (f ≫ g))
      ((ρ_ (𝟙 a)).hom ×ₘ 𝟙 (f ≫ g)) = _
  rw [← unitors_equal]
  rfl

/-- The comparison of `actLeft` at a composite. -/
theorem actLeft_mapComp_hom {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    ((D.actLeft a).mapComp f g).hom = (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (f ≫ g))).inv ≫
      (D.actComp (𝟙 a) (𝟙 a) f g).inv := by
  change D.act.map₂ (g := (𝟙 a ≫ 𝟙 a) ×ₘ (f ≫ g)) (f := 𝟙 a ×ₘ (f ≫ g))
      ((ρ_ (𝟙 a)).inv ×ₘ 𝟙 (f ≫ g)) ≫ (D.act.mapComp (𝟙 a ×ₘ f) (𝟙 a ×ₘ g)).hom = _
  rw [← unitors_inv_equal]
  rfl

/-- The value of `actLeft` on a 2-cell. -/
theorem actLeft_map₂ {x y : M} {f g : x ⟶ y} (η : f ⟶ g) :
    (D.actLeft a).map₂ η = D.act.map₂ (f := 𝟙 a ×ₘ f) (g := 𝟙 a ×ₘ g) (𝟙 (𝟙 a) ×ₘ η) :=
  rfl

/-- The merging of two 1-cells over an identity is the comparison of `actLeft`. -/
theorem actLeft_merge {x y z : M} (f : x ⟶ y) (g : y ⟶ z) {h : x ⟶ z} (e : f ≫ g ≅ h) :
    (D.actComp (𝟙 a) (𝟙 a) f g ≪≫ D.actHomIso (λ_ (𝟙 a)) e).hom =
      ((D.actLeft a).mapComp f g).inv ≫ (D.actLeft a).map₂ e.hom := by
  rw [actLeft_mapComp_inv, actLeft_map₂]
  refine (Eq.trans ?_ (Category.assoc _ _ _).symm :
    (D.actComp (𝟙 a) (𝟙 a) f g).hom ≫ (D.actHomIso (λ_ (𝟙 a)) e).hom =
      ((D.actComp (𝟙 a) (𝟙 a) f g).hom ≫ (D.actHomIso (λ_ (𝟙 a)) (Iso.refl _)).hom) ≫
        D.act.map₂ (f := 𝟙 a ×ₘ (f ≫ g)) (g := 𝟙 a ×ₘ h) (𝟙 (𝟙 a) ×ₘ e.hom))
  congr 1
  refine Eq.trans (congrArg D.act.map₂ ?_) (D.act.map₂_comp _ _)
  exact Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm

/-- The cell that splits the image of a composite of three 1-cells over an identity. -/
abbrev mergeThree {x y z u v : M} {f : x ⟶ y} {g : y ⟶ z} {h₁ : x ⟶ u} {h₂ : u ⟶ v}
    {h₃ : v ⟶ z} (e : f ≫ g ≅ h₁ ≫ h₂ ≫ h₃) :
    D.actHom (𝟙 a) f ≫ D.actHom (𝟙 a) g ≅
      D.actHom (𝟙 a) h₁ ≫ D.actHom (𝟙 a) h₂ ≫ D.actHom (𝟙 a) h₃ :=
  D.actComp (𝟙 a) (𝟙 a) f g ≪≫ D.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) e ≪≫
    (D.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) h₁ (h₂ ≫ h₃)).symm ≪≫
      whiskerLeftIso _ (D.actComp (𝟙 a) (𝟙 a) h₂ h₃).symm

/-- The cell that splits the image of a composite of three 1-cells over an identity is the
comparison of `actLeft`. -/
theorem actLeft_merge₃ {x y z u v : M} (f : x ⟶ y) (g : y ⟶ z) (h₁ : x ⟶ u) (h₂ : u ⟶ v)
    (h₃ : v ⟶ z) (e : f ≫ g ≅ h₁ ≫ h₂ ≫ h₃) :
    (D.mergeThree a e).hom =
      ((D.actLeft a).mapComp f g).inv ≫ (D.actLeft a).map₂ e.hom ≫
        ((D.actLeft a).mapComp₃ h₁ h₂ h₃).hom := by
  simp only [Pseudofunctor.mapComp₃, Iso.trans_hom, whiskerLeftIso_hom]
  rw [actLeft_mapComp_inv, actLeft_mapComp_hom, actLeft_mapComp_hom, actLeft_map₂]
  have key : (D.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) e).hom ≫
        (D.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) h₁ (h₂ ≫ h₃)).inv =
      (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (f ≫ g))).hom ≫
        D.act.map₂ (f := 𝟙 a ×ₘ (f ≫ g)) (g := 𝟙 a ×ₘ (h₁ ≫ h₂ ≫ h₃)) (𝟙 (𝟙 a) ×ₘ e.hom) ≫
          (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (h₁ ≫ h₂ ≫ h₃))).inv ≫
            (D.actComp (𝟙 a) (𝟙 a) h₁ (h₂ ≫ h₃)).inv ≫
              D.actHom (𝟙 a) h₁ ◁ (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (h₂ ≫ h₃))).inv := by
    have nat := Pseudofunctor.map₂_whisker_left D.act (𝟙 a ×ₘ h₁)
      (g := 𝟙 a ×ₘ (h₂ ≫ h₃)) (h := (𝟙 a ≫ 𝟙 a) ×ₘ (h₂ ≫ h₃))
      ((λ_ (𝟙 a)).inv ×ₘ 𝟙 (h₂ ≫ h₃))
    have nat' : D.actHom (𝟙 a) h₁ ◁ (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (h₂ ≫ h₃))).inv =
        (D.act.mapComp (𝟙 a ×ₘ h₁) (𝟙 a ×ₘ (h₂ ≫ h₃))).inv ≫
          D.act.map₂ ((𝟙 a ×ₘ h₁) ◁ ((λ_ (𝟙 a)).inv ×ₘ 𝟙 (h₂ ≫ h₃))) ≫
            (D.act.mapComp (𝟙 a ×ₘ h₁) ((𝟙 a ≫ 𝟙 a) ×ₘ (h₂ ≫ h₃))).hom := by
      rw [nat]
      simp [actHomIso]
    rw [nat']
    simp only [actComp, actHomIso, Iso.symm_inv, Iso.hom_inv_id_assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ (D.act.mapComp (𝟙 a ×ₘ h₁) ((𝟙 a ≫ 𝟙 a) ×ₘ (h₂ ≫ h₃))).hom) ?_
    simp only [Category.assoc]
    refine Eq.trans (congrArg D.act.map₂ ?_)
      ((D.act.map₂_comp _ _).trans (congrArg (D.act.map₂ _ ≫ ·) ((D.act.map₂_comp _ _).trans
        (congrArg (D.act.map₂ _ ≫ ·) (D.act.map₂_comp _ _)))))
    exact Prod.ext (by simp [unitors_equal]) (by simp)
  calc _ = (D.actComp (𝟙 a) (𝟙 a) f g).hom ≫
        ((D.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) e).hom ≫
          (D.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) h₁ (h₂ ≫ h₃)).inv) ≫
        D.actHom (𝟙 a) h₁ ◁ (D.actComp (𝟙 a) (𝟙 a) h₂ h₃).inv := by simp
    _ = ((D.actComp (𝟙 a) (𝟙 a) f g).hom ≫
          (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (f ≫ g))).hom) ≫
        D.act.map₂ (f := 𝟙 a ×ₘ (f ≫ g)) (g := 𝟙 a ×ₘ (h₁ ≫ h₂ ≫ h₃)) (𝟙 (𝟙 a) ×ₘ e.hom) ≫
        ((D.actHomIso (λ_ (𝟙 a)) (Iso.refl (h₁ ≫ h₂ ≫ h₃))).inv ≫
          (D.actComp (𝟙 a) (𝟙 a) h₁ (h₂ ≫ h₃)).inv) ≫
        D.actHom (𝟙 a) h₁ ◁ ((D.actHomIso (λ_ (𝟙 a)) (Iso.refl (h₂ ≫ h₃))).inv ≫
          (D.actComp (𝟙 a) (𝟙 a) h₂ h₃).inv) := by
        rw [key]
        simp [whiskerLeft_comp]
    _ = _ := rfl

/-- The action at an identity square and a square is the square of `actLeft`. -/
theorem actLeft_actNat_inv {x y x' y' : M} {q : x ⟶ x'} {q' : y ⟶ y'} {g : x ⟶ y}
    {g' : x' ⟶ y'} (τ : q ≫ g' ≅ g ≫ q') :
    (D.actNat (idNat (𝟙 a)) τ).inv =
      ((D.actLeft a).mapComp g q').inv ≫ (D.actLeft a).map₂ τ.inv ≫
        ((D.actLeft a).mapComp q g').hom := by
  rw [actLeft_mapComp_inv, actLeft_mapComp_hom, actLeft_map₂]
  have key : (D.actHomIso (idNat (𝟙 a)) τ).inv =
      (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (g ≫ q'))).hom ≫
        D.act.map₂ (f := 𝟙 a ×ₘ (g ≫ q')) (g := 𝟙 a ×ₘ (q ≫ g')) (𝟙 (𝟙 a) ×ₘ τ.inv) ≫
          (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (q ≫ g'))).inv :=
    Eq.trans (congrArg D.act.map₂ (Prod.ext (by simp [idNat, unitors_equal]) (by simp)))
      ((D.act.map₂_comp _ _).trans (congrArg (D.act.map₂ _ ≫ ·) (D.act.map₂_comp _ _)))
  calc _ = (D.actComp (𝟙 a) (𝟙 a) g q').hom ≫ (D.actHomIso (idNat (𝟙 a)) τ).inv ≫
        (D.actComp (𝟙 a) (𝟙 a) q g').inv := by simp [actNat]
    _ = ((D.actComp (𝟙 a) (𝟙 a) g q').hom ≫
          (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (g ≫ q'))).hom) ≫
        D.act.map₂ (f := 𝟙 a ×ₘ (g ≫ q')) (g := 𝟙 a ×ₘ (q ≫ g')) (𝟙 (𝟙 a) ×ₘ τ.inv) ≫
        (D.actHomIso (λ_ (𝟙 a)) (Iso.refl (q ≫ g'))).inv ≫
        (D.actComp (𝟙 a) (𝟙 a) q g').inv := by
        rw [key]
        simp
    _ = _ := rfl

/-- A strong transformation carries the merging of two 1-cells past its naturality cells,
forwards. -/
theorem naturality_hom_merge {B E : Type*} [Bicategory B] [Bicategory E] {P Q : B ⥤ᵖ E}
    (θ : P ⟶ Q) {i j l : B} {f : i ⟶ j} {g : j ⟶ l} {h : i ⟶ l} (e : f ≫ g ⟶ h) :
    𝟙 (P.map f ≫ P.map g ≫ θ.app l) ⊗≫ ((P.mapComp f g).inv ≫ P.map₂ e) ▷ θ.app l ⊗≫
        (θ.naturality h).hom =
      𝟙 _ ⊗≫ P.map f ◁ (θ.naturality g).hom ⊗≫ (θ.naturality f).hom ▷ Q.map g ⊗≫
        θ.app i ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) := by
  calc _ = 𝟙 _ ⊗≫ (P.mapComp f g).inv ▷ θ.app l ⊗≫
          (P.map₂ e ▷ θ.app l ≫ (θ.naturality h).hom) := by bicategory
    _ = 𝟙 _ ⊗≫ ((P.mapComp f g).inv ≫ (P.mapComp f g).hom) ▷ θ.app l ⊗≫
          P.map f ◁ (θ.naturality g).hom ⊗≫ (θ.naturality f).hom ▷ Q.map g ⊗≫
          θ.app i ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) := by
        have hQ : θ.app i ◁ Q.map₂ e = θ.app i ◁ (Q.mapComp f g).hom ≫
            θ.app i ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e) := by simp
        rw [θ.naturality_naturality e, hQ, reassoc_of% θ.naturality_comp]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- The comparison of the tensor at a pair of identities respects merging. -/
theorem tensorIdIso_merge (b : C) :
    (λ_ (𝟙 (MC.tensorObj a b))).hom ≫ (MC.tensorIdIso a b).inv =
      ((MC.tensorIdIso a b).inv ▷ 𝟙 (MC.tensorObj a b) ≫
          MC.tensorHom (𝟙 a) (𝟙 b) ◁ (MC.tensorIdIso a b).inv) ≫
        (MC.tensor.mapComp (𝟙 (a, b)) (𝟙 (a, b))).inv ≫
          MC.tensor.map₂ (λ_ (𝟙 (a, b))).hom := by
  rw [Pseudofunctor.map₂_left_unitor, Iso.inv_hom_id_assoc, Category.assoc]
  have hu : (MC.tensorIdIso a b).hom = (MC.tensor.mapId (a, b)).hom := rfl
  calc _ = 𝟙 _ ⊗≫ 𝟙 (MC.tensorObj a b) ◁ (MC.tensorIdIso a b).inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((MC.tensorIdIso a b).inv ≫ (MC.tensorIdIso a b).hom) ▷ 𝟙 (MC.tensorObj a b) ⊗≫
          𝟙 (MC.tensorObj a b) ◁ (MC.tensorIdIso a b).inv ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id (MC.tensorIdIso a b)]
        bicategory
    _ = 𝟙 _ ⊗≫ (MC.tensorIdIso a b).inv ▷ 𝟙 (MC.tensorObj a b) ⊗≫
          (MC.tensorHom (𝟙 a) (𝟙 b) ◁ (MC.tensorIdIso a b).inv ≫
            (MC.tensorIdIso a b).hom ▷ MC.tensorHom (𝟙 a) (𝟙 b)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = _ := by
        rw [← hu]
        bicategory

/-- The squares of the associativity at identities of `C` respect merging. -/
theorem assocNat_merge (b : C) {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    𝟙 (D.actHom (𝟙 (MC.tensorObj a b)) f ≫ D.actHom (𝟙 (MC.tensorObj a b)) g ≫
        D.assocApp a b z) ⊗≫
      (D.actComp (𝟙 _) (𝟙 _) f g ≪≫ D.actHomIso (λ_ _) (Iso.refl _)).hom ▷ D.assocApp a b z ⊗≫
      ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (f ≫ g))).hom ▷ D.assocApp a b z ≫
        (D.assocNat (𝟙 a) (𝟙 b) (f ≫ g)).hom) =
    𝟙 _ ⊗≫ D.actHom (𝟙 (MC.tensorObj a b)) f ◁
        ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl g)).hom ▷ D.assocApp a b z ≫
          (D.assocNat (𝟙 a) (𝟙 b) g).hom) ⊗≫
      ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl f)).hom ▷ D.assocApp a b y ≫
          (D.assocNat (𝟙 a) (𝟙 b) f).hom) ▷ D.actHom (𝟙 a) (D.actHom (𝟙 b) g) ⊗≫
      D.assocApp a b x ◁
        (D.actComp (𝟙 a) (𝟙 a) (D.actHom (𝟙 b) f) (D.actHom (𝟙 b) g) ≪≫
          D.actHomIso (λ_ (𝟙 a))
            (D.actComp (𝟙 b) (𝟙 b) f g ≪≫ D.actHomIso (λ_ _) (Iso.refl _))).hom := by
  have hθ := naturality_hom_merge D.assoc.hom (i := ((a, b), x)) (j := ((a, b), y))
    (l := ((a, b), z)) (f := (𝟙 a ×ₘ 𝟙 b) ×ₘ f) (g := (𝟙 a ×ₘ 𝟙 b) ×ₘ g)
    (h := (𝟙 a ×ₘ 𝟙 b) ×ₘ (f ≫ g)) (((λ_ (𝟙 a)).hom ×ₘ (λ_ (𝟙 b)).hom) ×ₘ 𝟙 (f ≫ g))
  have eP : ((((MC.tensor.prod (Pseudofunctor.id M)).comp D.act)).mapComp
          ((𝟙 a ×ₘ 𝟙 b) ×ₘ f) ((𝟙 a ×ₘ 𝟙 b) ×ₘ g)).inv ≫
        (((MC.tensor.prod (Pseudofunctor.id M)).comp D.act)).map₂
          (g := (𝟙 a ×ₘ 𝟙 b) ×ₘ (f ≫ g))
          (((λ_ (𝟙 a)).hom ×ₘ (λ_ (𝟙 b)).hom) ×ₘ 𝟙 (f ≫ g)) =
      (D.act.mapComp (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ f) (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ g)).inv ≫
        D.act.map₂ (((MC.tensor.mapComp (𝟙 (a, b)) (𝟙 (a, b))).inv ≫
          MC.tensor.map₂ (λ_ (𝟙 (a, b))).hom) ×ₘ 𝟙 (f ≫ g)) := by
    refine (Category.assoc _ _ _).trans ?_
    congr 1
    refine (D.act.map₂_comp _ _).symm.trans (congrArg D.act.map₂ ?_)
    exact Prod.ext rfl (Category.id_comp _)
  have eQ : ((((Prod.reassoc C C M).toPseudofunctor.comp
          (((Pseudofunctor.id C).prod D.act).comp D.act))).mapComp
          ((𝟙 a ×ₘ 𝟙 b) ×ₘ f) ((𝟙 a ×ₘ 𝟙 b) ×ₘ g)).inv ≫
        ((Prod.reassoc C C M).toPseudofunctor.comp
          (((Pseudofunctor.id C).prod D.act).comp D.act)).map₂
          (g := (𝟙 a ×ₘ 𝟙 b) ×ₘ (f ≫ g))
          (((λ_ (𝟙 a)).hom ×ₘ (λ_ (𝟙 b)).hom) ×ₘ 𝟙 (f ≫ g)) =
      (D.actComp (𝟙 a) (𝟙 a) (D.actHom (𝟙 b) f) (D.actHom (𝟙 b) g) ≪≫
          D.actHomIso (λ_ (𝟙 a))
            (D.actComp (𝟙 b) (𝟙 b) f g ≪≫ D.actHomIso (λ_ _) (Iso.refl _))).hom := by
    refine ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg ((D.act.mapComp (𝟙 a ×ₘ D.actHom (𝟙 b) f)
      (𝟙 a ×ₘ D.actHom (𝟙 b) g)).inv ≫ ·) ?_)
    refine ((congrArg (· ≫ _) (D.act.map₂_comp _ _).symm).trans
      (D.act.map₂_comp _ _).symm).trans (congrArg D.act.map₂ (Prod.ext ?_ ?_))
    · change (𝟙 (𝟙 a ≫ 𝟙 a) ≫ 𝟙 (𝟙 a ≫ 𝟙 a)) ≫ (λ_ (𝟙 a)).hom = (λ_ (𝟙 a)).hom
      simp
    · change ((D.act.mapComp (𝟙 b ×ₘ f) (𝟙 b ×ₘ g)).inv ≫ D.act.map₂ (𝟙 _)) ≫
        D.act.map₂ (f := (𝟙 b ≫ 𝟙 b) ×ₘ (f ≫ g)) (g := 𝟙 b ×ₘ (f ≫ g))
          ((λ_ (𝟙 b)).hom ×ₘ 𝟙 (f ≫ g)) = _
      rw [PrelaxFunctor.map₂_id, Category.comp_id]
      rfl
  rw [eP, eQ] at hθ
  have hA : (D.actComp (𝟙 (MC.tensorObj a b)) (𝟙 (MC.tensorObj a b)) f g ≪≫
          D.actHomIso (λ_ _) (Iso.refl _)).hom ≫
        (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (f ≫ g))).hom =
      ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl f)).hom ▷
          D.actHom (𝟙 (MC.tensorObj a b)) g ≫
        D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) f ◁
          (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl g)).hom) ≫
      (D.act.mapComp (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ f) (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ g)).inv ≫
        D.act.map₂ (((MC.tensor.mapComp (𝟙 (a, b)) (𝟙 (a, b))).inv ≫
          MC.tensor.map₂ (λ_ (𝟙 (a, b))).hom) ×ₘ 𝟙 (f ≫ g)) := by
    have hl : (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl f)).hom ▷
          D.actHom (𝟙 (MC.tensorObj a b)) g =
        (D.act.mapComp _ _).inv ≫ D.act.map₂ (((MC.tensorIdIso a b).inv ×ₘ 𝟙 f) ▷
            (𝟙 (MC.tensorObj a b) ×ₘ g)) ≫ (D.act.mapComp _ _).hom := by
      rw [D.act.map₂_whisker_right]
      simp [actHomIso]
    have hr : D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) f ◁
          (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl g)).hom =
        (D.act.mapComp _ _).inv ≫ D.act.map₂ ((MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ f) ◁
            ((MC.tensorIdIso a b).inv ×ₘ 𝟙 g)) ≫ (D.act.mapComp _ _).hom := by
      rw [D.act.map₂_whisker_left]
      simp [actHomIso]
    rw [hl, hr]
    simp only [actComp, actHomIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc]
    refine congrArg ((D.act.mapComp _ _).inv ≫ ·) ?_
    refine Eq.trans ?_ (((congrArg (D.act.map₂ _ ≫ ·) (D.act.map₂_comp _ _).symm)).trans
      (D.act.map₂_comp _ _).symm).symm
    refine (D.act.map₂_comp _ _).symm.trans (congrArg D.act.map₂ (Prod.ext ?_ ?_))
    · exact (tensorIdIso_merge a b).trans (Category.assoc _ _ _)
    · simp
  calc _ = 𝟙 _ ⊗≫ ((D.actComp (𝟙 (MC.tensorObj a b)) (𝟙 (MC.tensorObj a b)) f g ≪≫
            D.actHomIso (λ_ _) (Iso.refl _)).hom ≫
          (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (f ≫ g))).hom) ▷ D.assocApp a b z ⊗≫
          (D.assocNat (𝟙 a) (𝟙 b) (f ≫ g)).hom := by simp [bicategoricalComp]
    _ = 𝟙 _ ⊗≫ (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl f)).hom ▷
            (D.actHom (𝟙 (MC.tensorObj a b)) g ≫ D.assocApp a b z) ⊗≫
          D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) f ◁
            (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl g)).hom ▷ D.assocApp a b z ⊗≫
          (𝟙 (D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) f ≫ D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) g ≫
              D.assocApp a b z) ⊗≫
            ((D.act.mapComp (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ f)
                (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ g)).inv ≫
              D.act.map₂ (((MC.tensor.mapComp (𝟙 (a, b)) (𝟙 (a, b))).inv ≫
                MC.tensor.map₂ (λ_ (𝟙 (a, b))).hom) ×ₘ 𝟙 (f ≫ g))) ▷ D.assocApp a b z ⊗≫
            (D.assocNat (𝟙 a) (𝟙 b) (f ≫ g)).hom) := by
        rw [hA]
        bicategory
    _ = 𝟙 _ ⊗≫ (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl f)).hom ▷
            (D.actHom (𝟙 (MC.tensorObj a b)) g ≫ D.assocApp a b z) ⊗≫
          D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) f ◁
            (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl g)).hom ▷ D.assocApp a b z ⊗≫
          (𝟙 (D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) f ≫ D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) g ≫
              D.assocApp a b z) ⊗≫
            D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) f ◁ (D.assocNat (𝟙 a) (𝟙 b) g).hom ⊗≫
            (D.assocNat (𝟙 a) (𝟙 b) f).hom ▷ D.actHom (𝟙 a) (D.actHom (𝟙 b) g) ⊗≫
            D.assocApp a b x ◁
              (D.actComp (𝟙 a) (𝟙 a) (D.actHom (𝟙 b) f) (D.actHom (𝟙 b) g) ≪≫
                D.actHomIso (λ_ (𝟙 a))
                  (D.actComp (𝟙 b) (𝟙 b) f g ≪≫ D.actHomIso (λ_ _) (Iso.refl _))).hom) :=
        congrArg (fun t => 𝟙 _ ⊗≫ _ ⊗≫ _ ⊗≫ t) hθ
    _ = 𝟙 _ ⊗≫ ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl f)).hom ▷
            (D.actHom (𝟙 (MC.tensorObj a b)) g ≫ D.assocApp a b z) ≫
          D.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) f ◁
            ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl g)).hom ▷ D.assocApp a b z ≫
              (D.assocNat (𝟙 a) (𝟙 b) g).hom)) ⊗≫
          (D.assocNat (𝟙 a) (𝟙 b) f).hom ▷ D.actHom (𝟙 a) (D.actHom (𝟙 b) g) ⊗≫
          D.assocApp a b x ◁
            (D.actComp (𝟙 a) (𝟙 a) (D.actHom (𝟙 b) f) (D.actHom (𝟙 b) g) ≪≫
              D.actHomIso (λ_ (𝟙 a))
                (D.actComp (𝟙 b) (𝟙 b) f g ≪≫ D.actHomIso (λ_ _) (Iso.refl _))).hom := by
        simp [bicategoricalComp]
    _ = _ := by
        rw [← whisker_exchange]
        simp [bicategoricalComp]

end ActionData

namespace CompositeAssoc

variable {B C : Type*} [Bicategory B] [Bicategory C]

/-- A strong transformation carries a cell from two 1-cells to three 1-cells past its naturality
cells. -/
theorem naturality_inv_merge₃ {P Q : B ⥤ᵖ C} (θ : P ⟶ Q) {a b c d₁ d₂ : B} {f : a ⟶ b}
    {g : b ⟶ c} {h₁ : a ⟶ d₁} {h₂ : d₁ ⟶ d₂} {h₃ : d₂ ⟶ c} (e : f ≫ g ⟶ h₁ ≫ h₂ ≫ h₃) :
    𝟙 (θ.app a ≫ Q.map f ≫ Q.map g) ⊗≫ (θ.naturality f).inv ▷ Q.map g ⊗≫
        P.map f ◁ (θ.naturality g).inv ⊗≫
        ((P.mapComp f g).inv ≫ P.map₂ e ≫ (P.mapComp₃ h₁ h₂ h₃).hom) ▷ θ.app c ⊗≫
        𝟙 (P.map h₁ ≫ P.map h₂ ≫ P.map h₃ ≫ θ.app c) =
      𝟙 _ ⊗≫ θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e ≫ (Q.mapComp₃ h₁ h₂ h₃).hom) ⊗≫
        (θ.naturality h₁).inv ▷ (Q.map h₂ ≫ Q.map h₃) ⊗≫
        P.map h₁ ◁ (θ.naturality h₂).inv ▷ Q.map h₃ ⊗≫
        (P.map h₁ ≫ P.map h₂) ◁ (θ.naturality h₃).inv ⊗≫ 𝟙 _ := by
  have m := ModuleTwoFunctor.naturality_inv_merge θ e
  have m₁ := ModuleTwoFunctor.naturality_inv_merge θ (𝟙 (h₁ ≫ h₂ ≫ h₃))
  have m₂ := ModuleTwoFunctor.naturality_inv_merge θ (𝟙 (h₂ ≫ h₃))
  calc _ = 𝟙 _ ⊗≫ (𝟙 ((θ.app a ≫ Q.map f) ≫ Q.map g) ⊗≫ (θ.naturality f).inv ▷ Q.map g ⊗≫
          P.map f ◁ (θ.naturality g).inv ⊗≫ ((P.mapComp f g).inv ≫ P.map₂ e) ▷ θ.app c ⊗≫
          𝟙 (P.map (h₁ ≫ h₂ ≫ h₃) ≫ θ.app c)) ⊗≫
          (P.mapComp₃ h₁ h₂ h₃).hom ▷ θ.app c ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e ≫
            (Q.mapComp h₁ (h₂ ≫ h₃)).hom) ⊗≫
          θ.app a ◁ ((Q.mapComp h₁ (h₂ ≫ h₃)).inv ≫ Q.map₂ (𝟙 (h₁ ≫ h₂ ≫ h₃))) ⊗≫
          (θ.naturality (h₁ ≫ h₂ ≫ h₃)).inv ⊗≫
          (P.mapComp₃ h₁ h₂ h₃).hom ▷ θ.app c ⊗≫ 𝟙 _ := by
        rw [m]
        simp [bicategoricalComp]
    _ = 𝟙 _ ⊗≫ θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e ≫
            (Q.mapComp h₁ (h₂ ≫ h₃)).hom) ⊗≫
          (𝟙 ((θ.app a ≫ Q.map h₁) ≫ Q.map (h₂ ≫ h₃)) ⊗≫ (θ.naturality h₁).inv ▷ Q.map (h₂ ≫ h₃) ⊗≫
            P.map h₁ ◁ (θ.naturality (h₂ ≫ h₃)).inv ⊗≫
            ((P.mapComp h₁ (h₂ ≫ h₃)).inv ≫ P.map₂ (𝟙 (h₁ ≫ h₂ ≫ h₃))) ▷ θ.app c ⊗≫
            𝟙 (P.map (h₁ ≫ h₂ ≫ h₃) ≫ θ.app c)) ⊗≫
          (P.mapComp₃ h₁ h₂ h₃).hom ▷ θ.app c ⊗≫ 𝟙 _ := by
        rw [m₁]
        bicategory
    _ = 𝟙 _ ⊗≫ θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e ≫
            (Q.mapComp₃ h₁ h₂ h₃).hom) ⊗≫
          ((θ.app a ≫ Q.map h₁) ◁ ((Q.mapComp h₂ h₃).inv ≫ Q.map₂ (𝟙 (h₂ ≫ h₃))) ≫
            (θ.naturality h₁).inv ▷ Q.map (h₂ ≫ h₃)) ⊗≫
          P.map h₁ ◁ (θ.naturality (h₂ ≫ h₃)).inv ⊗≫
          P.map h₁ ◁ (P.mapComp h₂ h₃).hom ▷ θ.app c ⊗≫ 𝟙 _ := by
        simp [bicategoricalComp, Pseudofunctor.mapComp₃]
    _ = 𝟙 _ ⊗≫ θ.app a ◁ ((Q.mapComp f g).inv ≫ Q.map₂ e ≫
            (Q.mapComp₃ h₁ h₂ h₃).hom) ⊗≫
          (θ.naturality h₁).inv ▷ (Q.map h₂ ≫ Q.map h₃) ⊗≫
          P.map h₁ ◁ (𝟙 ((θ.app d₁ ≫ Q.map h₂) ≫ Q.map h₃) ⊗≫
            (θ.naturality h₂).inv ▷ Q.map h₃ ⊗≫
            P.map h₂ ◁ (θ.naturality h₃).inv ⊗≫
            ((P.mapComp h₂ h₃).inv ≫ P.map₂ (𝟙 (h₂ ≫ h₃))) ▷ θ.app c ⊗≫
            𝟙 (P.map (h₂ ≫ h₃) ≫ θ.app c)) ⊗≫
          P.map h₁ ◁ (P.mapComp h₂ h₃).hom ▷ θ.app c ⊗≫ 𝟙 _ := by
        rw [m₂, whisker_exchange]
        bicategory
    _ = _ := by
        simp [bicategoricalComp]

/-- A composite pseudofunctor splits a cell in two steps. -/
theorem comp_merge₃ {E : Type*} [Bicategory E] (H : B ⥤ᵖ C) (T : C ⥤ᵖ E) {a b c d₁ d₂ : B}
    {f : a ⟶ b} {g : b ⟶ c} {h₁ : a ⟶ d₁} {h₂ : d₁ ⟶ d₂} {h₃ : d₂ ⟶ c}
    (e : f ≫ g ⟶ h₁ ≫ h₂ ≫ h₃) :
    ((H.comp T).mapComp f g).inv ≫ (H.comp T).map₂ e ≫ ((H.comp T).mapComp₃ h₁ h₂ h₃).hom =
      (T.mapComp (H.map f) (H.map g)).inv ≫
        T.map₂ ((H.mapComp f g).inv ≫ H.map₂ e ≫ (H.mapComp₃ h₁ h₂ h₃).hom) ≫
          (T.mapComp₃ (H.map h₁) (H.map h₂) (H.map h₃)).hom := by
  change ((T.mapComp (H.map f) (H.map g)).inv ≫ T.map₂ (H.mapComp f g).inv) ≫
      T.map₂ (H.map₂ e) ≫
        ((T.map₂ (H.mapComp h₁ (h₂ ≫ h₃)).hom ≫ (T.mapComp (H.map h₁) (H.map (h₂ ≫ h₃))).hom) ≫
          T.map (H.map h₁) ◁ (T.map₂ (H.mapComp h₂ h₃).hom ≫
            (T.mapComp (H.map h₂) (H.map h₃)).hom)) = _
  simp [Pseudofunctor.mapComp₃]

/-- The cells of a merged composite, under a pseudofunctor. -/
theorem map_compω (K : B ⥤ᵖ C) {o₀ o₁ o₂ o₃ o₄ o₅ o₇ o₈ o₉ : B} {x : o₀ ⟶ o₁} {k : o₁ ⟶ o₂}
    {k' : o₂ ⟶ o₃} {al : o₀ ⟶ o₄} {v : o₄ ⟶ o₅} {xb : o₅ ⟶ o₇} {h : o₁ ⟶ o₇} {w : o₇ ⟶ o₈}
    {s : o₈ ⟶ o₃} {S : o₅ ⟶ o₉} {xb' : o₉ ⟶ o₈} {t : o₄ ⟶ o₉}
    (μ : k ≫ k' ⟶ h ≫ w ≫ s) (g : x ≫ h ⟶ al ≫ v ≫ xb) (ny : xb ≫ w ⟶ S ≫ xb')
    (M : v ≫ S ⟶ t) (E : (x ≫ k) ≫ k' ⟶ al ≫ t ≫ xb' ≫ s)
    (hE : E = 𝟙 _ ⊗≫ x ◁ μ ⊗≫ g ▷ (w ≫ s) ⊗≫ (al ≫ v) ◁ ny ▷ s ⊗≫ al ◁ M ▷ (xb' ≫ s) ⊗≫
      𝟙 _) :
    𝟙 (K.map x ≫ K.map k ≫ K.map k') ⊗≫
        ((K.mapComp x k).inv ≫ K.map₂ (𝟙 (x ≫ k))) ▷ K.map k' ⊗≫
        ((K.mapComp (x ≫ k) k').inv ≫ K.map₂ E ≫ (K.mapComp₃ al t (xb' ≫ s)).hom) =
      𝟙 _ ⊗≫ K.map x ◁ ((K.mapComp k k').inv ≫ K.map₂ μ ≫ (K.mapComp₃ h w s).hom) ⊗≫
        ((K.mapComp x h).inv ≫ K.map₂ g ≫ (K.mapComp₃ al v xb).hom) ▷ (K.map w ≫ K.map s) ⊗≫
        (K.map al ≫ K.map v) ◁
          ((K.mapComp xb w).inv ≫ K.map₂ ny ≫ (K.mapComp S xb').hom) ▷ K.map s ⊗≫
        K.map al ◁ ((K.mapComp v S).inv ≫ K.map₂ M) ▷ (K.map xb' ≫ K.map s) ⊗≫
        (K.map al ≫ K.map t) ◁ ((K.mapComp xb' s).inv ≫ K.map₂ (𝟙 (xb' ≫ s))) ⊗≫ 𝟙 _ := by
  subst hE
  simp [bicategoricalComp, Pseudofunctor.mapComp₃, core_map₂_associator_inv]
  calc _ = 𝟙 _ ⊗≫ K.map x ◁ ((K.mapComp k k').inv ≫ K.map₂ μ ≫ (K.mapComp h (w ≫ s)).hom) ⊗≫
          ((K.mapComp x h).inv ▷ K.map (w ≫ s) ≫ K.map (x ≫ h) ◁ (K.mapComp w s).hom) ⊗≫
          (K.map₂ g ▷ (K.map w ≫ K.map s) ≫ K.map (al ≫ v ≫ xb) ◁ (K.mapComp w s).inv) ⊗≫
          ((K.mapComp al (v ≫ xb)).hom ≫ K.map al ◁ (K.mapComp v xb).hom) ▷ K.map (w ≫ s) ⊗≫
          (K.map al ≫ K.map v ≫ K.map xb) ◁ (K.mapComp w s).hom ⊗≫
          (K.map al ≫ K.map v) ◁ (((K.mapComp xb w).inv ≫ K.map₂ ny ≫
            (K.mapComp S xb').hom) ▷ K.map s) ⊗≫
          (K.map al ≫ K.map v ≫ K.map S) ◁ (K.mapComp xb' s).inv ⊗≫
          K.map al ◁ ((K.mapComp v S).inv ▷ K.map (xb' ≫ s) ≫
            K.map (v ≫ S) ◁ (K.mapComp xb' s).hom) ⊗≫
          K.map al ◁ K.map₂ M ▷ (K.map xb' ≫ K.map s) ⊗≫
          K.map al ◁ K.map t ◁ (K.mapComp xb' s).inv := by simp [bicategoricalComp]
    _ = 𝟙 _ ⊗≫ K.map x ◁ ((K.mapComp k k').inv ≫ K.map₂ μ ≫ (K.mapComp h (w ≫ s)).hom) ⊗≫
          (K.map x ≫ K.map h) ◁ (K.mapComp w s).hom ⊗≫
          (K.mapComp x h).inv ▷ (K.map w ≫ K.map s) ⊗≫ K.map₂ g ▷ (K.map w ≫ K.map s) ⊗≫
          (K.map (al ≫ v ≫ xb) ◁ (K.mapComp w s).inv ≫
            ((K.mapComp al (v ≫ xb)).hom ≫ K.map al ◁ (K.mapComp v xb).hom) ▷ K.map (w ≫ s)) ⊗≫
          (K.map al ≫ K.map v ≫ K.map xb) ◁ (K.mapComp w s).hom ⊗≫
          (K.map al ≫ K.map v) ◁ (((K.mapComp xb w).inv ≫ K.map₂ ny ≫
            (K.mapComp S xb').hom) ▷ K.map s) ⊗≫
          (K.map al ≫ K.map v ≫ K.map S) ◁ ((K.mapComp xb' s).inv ≫ (K.mapComp xb' s).hom) ⊗≫
          K.map al ◁ (K.mapComp v S).inv ▷ (K.map xb' ≫ K.map s) ⊗≫
          K.map al ◁ K.map₂ M ▷ (K.map xb' ≫ K.map s) ⊗≫
          K.map al ◁ K.map t ◁ (K.mapComp xb' s).inv := by
        rw [← whisker_exchange (K.mapComp x h).inv, ← whisker_exchange (K.mapComp v S).inv]
        bicategory
    _ = 𝟙 _ ⊗≫ K.map x ◁ ((K.mapComp k k').inv ≫ K.map₂ μ ≫ (K.mapComp h (w ≫ s)).hom) ⊗≫
          (K.map x ≫ K.map h) ◁ (K.mapComp w s).hom ⊗≫
          (K.mapComp x h).inv ▷ (K.map w ≫ K.map s) ⊗≫ K.map₂ g ▷ (K.map w ≫ K.map s) ⊗≫
          ((K.mapComp al (v ≫ xb)).hom ≫ K.map al ◁ (K.mapComp v xb).hom) ▷
            (K.map w ≫ K.map s) ⊗≫
          (K.map al ≫ K.map v ≫ K.map xb) ◁ ((K.mapComp w s).inv ≫ (K.mapComp w s).hom) ⊗≫
          (K.map al ≫ K.map v) ◁ (((K.mapComp xb w).inv ≫ K.map₂ ny ≫
            (K.mapComp S xb').hom) ▷ K.map s) ⊗≫
          K.map al ◁ (K.mapComp v S).inv ▷ (K.map xb' ≫ K.map s) ⊗≫
          K.map al ◁ K.map₂ M ▷ (K.map xb' ≫ K.map s) ⊗≫
          K.map al ◁ K.map t ◁ (K.mapComp xb' s).inv := by
        rw [whisker_exchange, Iso.inv_hom_id (K.mapComp xb' s)]
        bicategory
    _ = _ := by simp [bicategoricalComp]

/-- The naturality of a modification between pasted squares, solved for the second square. -/
theorem core_omega {d₈ d₉ e₁ e₂ d₆ d₄ n₇ n₈ n₆ n₅ : C} {U T : d₈ ⟶ d₉} {x₄ : d₈ ⟶ n₇}
    {x₅ : d₉ ⟶ n₈} {u₁ u₁' : n₇ ⟶ n₈} {b₂ : n₇ ⟶ n₅} {b₂' : n₈ ⟶ n₆} {s₅ : n₅ ⟶ n₆}
    {c : d₈ ⟶ d₆} {c' : d₉ ⟶ e₁} {D₆ : d₆ ⟶ d₄} {x₃ : d₄ ⟶ n₅} {V₆ : e₁ ⟶ e₂}
    {x₆ : e₂ ⟶ n₆} {S₅ : d₆ ⟶ e₁} {W₅ : d₄ ⟶ e₂}
    (n₁ : T ≫ c' ≅ c ≫ S₅) (an : S₅ ≫ V₆ ≅ D₆ ≫ W₅) (n₅' : W₅ ≫ x₆ ≅ x₃ ≫ s₅)
    (nT : T ≫ x₅ ≅ x₄ ≫ u₁') (sq : u₁' ≫ b₂' ≅ b₂ ≫ s₅)
    (g : x₄ ≫ b₂ ⟶ c ≫ D₆ ≫ x₃) (g' : x₅ ≫ b₂' ⟶ c' ≫ V₆ ≫ x₆)
    (τ : U ⟶ T) (τB : u₁ ⟶ u₁') (ny₁ : x₄ ≫ u₁ ⟶ U ≫ x₅)
    (hT : x₄ ◁ τB ≫ nT.inv = ny₁ ≫ τ ▷ x₅)
    (h : T ◁ g' ≫ (pasteNat n₁ (pasteNat an n₅')).hom = (pasteNat nT sq).hom ≫ g ▷ s₅) :
    𝟙 (x₄ ≫ u₁ ≫ b₂') ⊗≫ ny₁ ▷ b₂' ⊗≫ U ◁ g' ⊗≫ (τ ▷ c' ≫ n₁.hom) ▷ (V₆ ≫ x₆) ⊗≫
        𝟙 (c ≫ S₅ ≫ V₆ ≫ x₆) =
      𝟙 _ ⊗≫ x₄ ◁ (τB ▷ b₂' ≫ sq.hom) ⊗≫ g ▷ s₅ ⊗≫ (c ≫ D₆) ◁ n₅'.inv ⊗≫
        c ◁ an.inv ▷ x₆ ⊗≫ 𝟙 _ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h
  calc _ = 𝟙 _ ⊗≫ ny₁ ▷ b₂' ⊗≫ (U ◁ g' ≫ τ ▷ (c' ≫ V₆ ≫ x₆)) ⊗≫
          n₁.hom ▷ (V₆ ≫ x₆) ⊗≫ c ◁ (an.hom ≫ an.inv) ▷ x₆ ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (ny₁ ≫ τ ▷ x₅) ▷ b₂' ⊗≫ T ◁ g' ⊗≫ n₁.hom ▷ (V₆ ≫ x₆) ⊗≫
          c ◁ an.hom ▷ x₆ ⊗≫ (c ≫ D₆) ◁ (n₅'.hom ≫ n₅'.inv) ⊗≫ c ◁ an.inv ▷ x₆ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, Iso.hom_inv_id n₅']
        bicategory
    _ = 𝟙 _ ⊗≫ (ny₁ ≫ τ ▷ x₅) ▷ b₂' ⊗≫
          (T ◁ g' ≫ (α_ T c' (V₆ ≫ x₆)).inv ≫ n₁.hom ▷ (V₆ ≫ x₆) ≫ (α_ c S₅ (V₆ ≫ x₆)).hom ≫
            c ◁ ((α_ S₅ V₆ x₆).inv ≫ an.hom ▷ x₆ ≫ (α_ D₆ W₅ x₆).hom ≫ D₆ ◁ n₅'.hom ≫
              (α_ D₆ x₃ s₅).inv) ≫ (α_ c (D₆ ≫ x₃) s₅).inv) ⊗≫
          (c ≫ D₆) ◁ n₅'.inv ⊗≫ c ◁ an.inv ▷ x₆ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (x₄ ◁ τB ≫ nT.inv ≫ nT.hom) ▷ b₂' ⊗≫ x₄ ◁ sq.hom ⊗≫ g ▷ s₅ ⊗≫
          (c ≫ D₆) ◁ n₅'.inv ⊗≫ c ◁ an.inv ▷ x₆ ⊗≫ 𝟙 _ := by
        rw [h, ← hT]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

end CompositeAssoc

end HigherFusion

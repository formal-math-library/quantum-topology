import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationCoherence
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The identity of a module 2-category

The identity pseudofunctor commutes with the action by identity 1-morphisms; with the cells `ω`
and `γ` below it satisfies the laws of a module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The identity transformation `c ▷ m → c ▷ m` between the two composites with the identity. -/
def idχ : ((Pseudofunctor.id C).prod (Pseudofunctor.id M)).comp A.act ⟶
    A.act.comp (Pseudofunctor.id M) where
  app p := 𝟙 (A.act.obj p)
  naturality f := ρ_ (A.act.map f) ≪≫ (λ_ (A.act.map f)).symm
  naturality_naturality η := by
    change A.act.map₂ η ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ A.act.map₂ η
    simp
  naturality_id p := by
    change ((ρ_ (A.act.map (𝟙 p))).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ ((A.act.mapId p).hom ≫ 𝟙 _) =
      (A.act.map₂ (𝟙 (𝟙 p)) ≫ (A.act.mapId p).hom) ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [PrelaxFunctor.map₂_id]
    bicategory
  naturality_comp f g := by
    change ((ρ_ (A.act.map (f ≫ g))).hom ≫ (λ_ _).inv) ≫
        𝟙 _ ◁ ((A.act.mapComp f g).hom ≫ 𝟙 _) =
      (A.act.map₂ (𝟙 (f ≫ g)) ≫ (A.act.mapComp f g).hom) ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((ρ_ (A.act.map g)).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
          ((ρ_ (A.act.map f)).hom ≫ (λ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom
    rw [PrelaxFunctor.map₂_id]
    bicategory

/-- The components of `idχ` are equivalences. -/
theorem idχ_isEquivalence : Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (idχ A) :=
  fun p => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := 𝟙 (A.act.obj p))
    (g := 𝟙 (A.act.obj p)) (λ_ _).symm (λ_ _), rfl⟩

/-- The identity without `ω` and `γ`. -/
def idModuleData : ModuleTwoFunctorData A A where
  toPseudofunctor := Pseudofunctor.id M
  χ := idχ A
  χ_isEquivalence := idχ_isEquivalence A

/-- The cell `ω` of the identity. -/
def idω (a b : C) (m : M) : (idModuleData A).AssocCell a b m :=
  λ_ (A.assocApp a b m) ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ ((A.actIdIso a (A.actObj b m)).symm ≪≫ (ρ_ _).symm)

/-- The cell `γ` of the identity. -/
def idγ (m : M) : (idModuleData A).UnitCell m := (λ_ (A.unitApp m)).symm

/-- A square mapped by the identity pseudofunctor is that square. -/
theorem id_mapSquare {a b c d : M} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    (n : p ≫ x' ≅ x ≫ q) : (Pseudofunctor.id M).mapSquare n = n := by
  ext
  change 𝟙 _ ≫ n.hom ≫ 𝟙 _ = n.hom
  simp

/-- `ω` of the identity is a modification. -/
theorem idω_naturality {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    A.actHom (MC.tensorHom f g) x ◁ (idω A a' b' m').hom ≫
        (pasteNat (A.assocNat f g x) (pasteNat (A.actNat (idNat f) ((idModuleData A).χNat g x))
          ((idModuleData A).χNat f (A.actHom g x)))).hom =
      (pasteNat ((idModuleData A).χNat (MC.tensorHom f g) x)
          ((idModuleData A).toPseudofunctor.mapSquare (A.assocNat f g x))).hom ≫
        (idω A a b m).hom ▷ A.actHom f (A.actHom g x) := by
  let n := A.assocNat f g x
  let p : ((a, A.actObj b m) : C × M) ⟶ (a', A.actObj b' m') := f ×ₘ A.actHom g x
  have h := (SquareComm.leftUnitor_hom n).comp <|
      (SquareComm.inv _ _ (SquareComm.rightUnitor_hom n)).comp <|
    ((SquareComm.inv _ _ (SquareComm.mapId_hom A.act p)).comp
      (SquareComm.inv _ _ (SquareComm.rightUnitor_hom _))).whiskerLeft n
  unfold SquareComm at h
  rw [show (idModuleData A).toPseudofunctor.mapSquare (A.assocNat f g x) = n from id_mapSquare _]
  exact h

/-- `γ` of the identity is a modification. -/
theorem idγ_naturality {m m' : M} (x : m ⟶ m') :
    A.actHom (𝟙 MC.tensorUnit.unit) x ◁ (idγ A m').hom ≫
        (pasteNat ((idModuleData A).χNat (𝟙 MC.tensorUnit.unit) x)
          ((idModuleData A).toPseudofunctor.mapSquare (A.unitNat x))).hom =
      (A.unitNat x).hom ≫ (idγ A m).hom ▷ x := by
  have h := SquareComm.leftUnitor_inv (A.unitNat x)
  unfold SquareComm at h
  rw [show (idModuleData A).toPseudofunctor.mapSquare (A.unitNat x) = A.unitNat x from
    id_mapSquare _]
  exact h

/-- The pasting behind the unit axiom of the identity, over plain cells. -/
theorem core_id_unit {B : Type*} [Bicategory B] {p q r : B} {α : p ⟶ q} {I₀ : q ⟶ q} {U : q ⟶ r}
    {R : p ⟶ r} (ε : I₀ ≅ 𝟙 q) (μ : α ≫ U ⟶ R) :
    ((λ_ α).hom ≫ (ρ_ α).inv ≫ α ◁ (ε.inv ≫ (ρ_ I₀).inv)) ▷ U ⊗≫
        (α ≫ I₀) ◁ ((λ_ U).hom ≫ (ρ_ U).inv) ⊗≫
        α ◁ (ε.hom ▷ U ≫ (λ_ U).hom) ▷ 𝟙 r ⊗≫ μ ▷ 𝟙 r =
      𝟙 ((𝟙 p ≫ α) ≫ U) ⊗≫ 𝟙 p ◁ μ ⊗≫ ((λ_ R).hom ≫ (ρ_ R).inv) := by
  calc
    _ = 𝟙 _ ⊗≫ α ◁ (ε.inv ≫ ε.hom) ▷ U ⊗≫ μ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The cell `(1 ▷ 𝟙) ≫ (1 ▷ u) ≅ 1 ▷ u` of the unit axiom of the identity. -/
theorem id_unit_merge (a : C) {m m' : M} (u : m ⟶ m') :
    (A.actComp (𝟙 a) (𝟙 a) (𝟙 m) u ≪≫ A.actHomIso (λ_ (𝟙 a)) (λ_ u)).hom =
      (A.actIdIso a m).hom ▷ A.actHom (𝟙 a) u ≫ (λ_ (A.actHom (𝟙 a) u)).hom := by
  rw [← A.mergeRight_id_left, hom_inv_whiskerRight_assoc]
  simp only [ActionData.mergeRight, ActionData.actHomIso, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc, ← PrelaxFunctor.map₂_comp]
  refine congrArg (fun t => (A.actComp (𝟙 a) (𝟙 a) (𝟙 m) u).hom ≫ A.act.map₂ t) ?_
  exact Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm

/-- The unit axiom of the identity. -/
theorem id_unit_axiom : (idModuleData A).UnitAxiom (idω A) (idγ A) := by
  intro a m
  dsimp only [idω, idγ, ModuleTwoFunctorData.χNat, ModuleTwoFunctorData.χApp, idModuleData]
  simp only [idχ]
  have e : (A.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) ((Pseudofunctor.id M).mapId m)).hom =
      𝟙 _ := A.act.map₂_id _
  have e' : (((Pseudofunctor.id M).mapComp (A.assocApp a MC.tensorUnit.unit m)
      (A.actHom (𝟙 a) (A.unitApp m))).inv ≫ (Pseudofunctor.id M).map₂ (A.mu a m).inv) =
      (A.mu a m).inv := Category.id_comp _
  have h := core_id_unit (A.actIdIso a (A.actObj MC.tensorUnit.unit m)) (A.mu a m).inv
  rw [← id_unit_merge A] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · erw [e', e, id_whiskerRight, Category.comp_id]
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, whiskerRightIso_hom,
      Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.assoc, Iso.symm_hom,
      Category.comp_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    change _ = 𝟙 _ ≫ (α_ (𝟙 _) (A.assocApp a MC.tensorUnit.unit m)
        (A.actHom (𝟙 a) (A.unitApp m))).hom ≫ 𝟙 _ ◁ (A.mu a m).inv ≫ 𝟙 _ ≫
          (λ_ (A.actHom (MC.tensorUnit.rApp a) (𝟙 m))).hom ≫ (ρ_ _).inv
    simp

/-- The pasting behind the associativity axiom of the identity, over plain cells. -/
theorem core_id_assoc {B : Type*} [Bicategory B] {p q r u t : B} {X : p ⟶ q} {α : q ⟶ r}
    {U : r ⟶ t} {β : p ⟶ u} {β' : u ⟶ t} {I₀ : r ⟶ r} {J : t ⟶ t} {I₃ : t ⟶ t} {I₄ : u ⟶ u}
    (π : X ≫ α ≫ U ⟶ β ≫ β') (ε₀ : I₀ ≅ 𝟙 r) (ε₂ : J ≅ 𝟙 t) (ε₃ : I₃ ≅ 𝟙 t)
    (ε₄ : I₄ ≅ 𝟙 u) :
    𝟙 (𝟙 p ≫ X ≫ α ≫ U) ⊗≫ ((λ_ X).hom ≫ (ρ_ X).inv) ▷ (α ≫ U) ⊗≫
        X ◁ ((λ_ α).hom ≫ (ρ_ α).inv ≫ α ◁ (ε₀.inv ≫ (ρ_ I₀).inv)) ▷ U ⊗≫
        (X ≫ α ≫ I₀) ◁ ((λ_ U).hom ≫ (ρ_ U).inv) ⊗≫
        (X ≫ α) ◁ (ε₀.hom ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv ≫
          U ◁ (ε₂.inv ≫ (ρ_ J).inv ≫ J ◁ ε₃.inv)) ▷ 𝟙 t ⊗≫
        π ▷ (J ≫ I₃ ≫ 𝟙 t) ⊗≫ 𝟙 (β ≫ β' ≫ J ≫ I₃ ≫ 𝟙 t) =
      𝟙 _ ⊗≫ 𝟙 p ◁ π ⊗≫
        ((λ_ β).hom ≫ (ρ_ β).inv ≫ β ◁ (ε₄.inv ≫ (ρ_ I₄).inv)) ▷ β' ⊗≫
        (β ≫ I₄) ◁ ((λ_ β').hom ≫ (ρ_ β').inv ≫ β' ◁ (ε₃.inv ≫ (ρ_ I₃).inv)) ⊗≫
        β ◁ (ε₄.hom ▷ β' ≫ (λ_ β').hom ≫ (ρ_ β').inv ≫ β' ◁ ε₂.inv) ▷ (I₃ ≫ 𝟙 t) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ α ◁ (ε₀.inv ≫ ε₀.hom) ▷ U ⊗≫ (X ≫ α ≫ U) ◁ ε₂.inv ⊗≫
          ((X ≫ α ≫ U) ≫ J) ◁ ε₃.inv ⊗≫ π ▷ (J ≫ I₃) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((X ≫ α ≫ U) ◁ (ε₂.inv ≫ (ρ_ J).inv ≫ J ◁ ε₃.inv) ≫ π ▷ (J ≫ I₃)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (π ▷ 𝟙 t ≫ (β ≫ β') ◁ (ε₂.inv ≫ (ρ_ J).inv ≫ J ◁ ε₃.inv)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ π ⊗≫ (β ≫ β') ◁ (ε₂.inv ▷ 𝟙 t ≫ J ◁ ε₃.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ π ⊗≫ (β ≫ β') ◁ ε₃.inv ⊗≫ (β ≫ β') ◁ ε₂.inv ▷ I₃ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ π ⊗≫ β ◁ (ε₄.inv ▷ β' ≫ I₄ ◁ ((ρ_ β').inv ≫ β' ◁ ε₃.inv)) ⊗≫
          β ◁ ε₄.hom ▷ (β' ≫ I₃) ⊗≫ (β ≫ β') ◁ ε₂.inv ▷ I₃ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      calc
        _ = 𝟙 _ ⊗≫ π ⊗≫ (β ≫ β') ◁ ε₃.inv ⊗≫ β ◁ (ε₄.inv ≫ ε₄.hom) ▷ (β' ≫ I₃) ⊗≫
              (β ≫ β') ◁ ε₂.inv ▷ I₃ ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    _ = _ := by bicategory

/-- A right unit inserted under a pseudofunctor. -/
theorem map₂_rightUnitor_inv_mapComp {B D : Type*} [Bicategory B] [Bicategory D] (T : B ⥤ᵖ D)
    {x y : B} (g : x ⟶ y) :
    T.map₂ (ρ_ g).inv ≫ (T.mapComp g (𝟙 y)).hom =
      (ρ_ (T.map g)).inv ≫ T.map g ◁ (T.mapId y).inv := by
  have h : T.map₂ (ρ_ g).hom = (T.mapComp g (𝟙 y)).hom ≫ T.map g ◁ (T.mapId y).hom ≫
      (ρ_ (T.map g)).hom := T.map₂_right_unitor g
  rw [← cancel_epi (T.map₂ (ρ_ g).hom), ← T.map₂_comp_assoc, Iso.hom_inv_id, T.map₂_id,
    Category.id_comp, h]
  simp

/-- The merging cell of the associativity axiom of the identity. -/
theorem id_assoc_merge (a b c : C) (m : M) :
    (A.actComp (𝟙 a) (𝟙 a) (𝟙 (A.actObj (MC.tensorObj b c) m)) (A.assocApp b c m) ≪≫
        A.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) (idω A b c m) ≪≫
        (A.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) (A.assocApp b c m)
          (A.actHom (𝟙 b) (𝟙 (A.actObj c m)) ≫ 𝟙 (A.actObj b (A.actObj c m)))).symm ≪≫
        whiskerLeftIso _ (A.actComp (𝟙 a) (𝟙 a) (A.actHom (𝟙 b) (𝟙 (A.actObj c m)))
          (𝟙 (A.actObj b (A.actObj c m)))).symm).hom =
      (A.actIdIso a (A.actObj (MC.tensorObj b c) m)).hom ▷ A.actHom (𝟙 a) (A.assocApp b c m) ≫
        (λ_ _).hom ≫ (ρ_ (A.actHom (𝟙 a) (A.assocApp b c m))).inv ≫
        A.actHom (𝟙 a) (A.assocApp b c m) ◁ ((A.mergeId₂ a b (A.actObj c m)).inv ≫ (ρ_ _).inv ≫
          A.actHom (𝟙 a) (A.actHom (𝟙 b) (𝟙 (A.actObj c m))) ◁
            (A.actIdIso a (A.actObj b (A.actObj c m))).inv) := by
  let P := A.actObj b (A.actObj c m)
  let g : ((a, A.actObj (MC.tensorObj b c) m) : C × M) ⟶ (a, P) := 𝟙 a ×ₘ A.assocApp b c m
  let g' : ((a, P) : C × M) ⟶ (a, P) := 𝟙 a ×ₘ A.actHom (𝟙 b) (𝟙 (A.actObj c m))
  let z : 𝟙 ((a, P) : C × M) ⟶ g' := 𝟙 (𝟙 a) ×ₘ (A.actIdIso b (A.actObj c m)).inv
  let w : 𝟙 ((a, A.actObj (MC.tensorObj b c) m) : C × M) ≫ g ⟶ g ≫ g' ≫ 𝟙 _ :=
    (𝟙 a ◁ (λ_ (𝟙 a)).inv) ×ₘ (idω A b c m).hom
  have hw : (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ z ≫ g ◁ (ρ_ g').inv = w := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ 𝟙 (𝟙 a) ≫ 𝟙 a ◁ (ρ_ (𝟙 a)).inv =
        𝟙 a ◁ (λ_ (𝟙 a)).inv
      bicategory
    · change (λ_ (A.assocApp b c m)).hom ≫ (ρ_ (A.assocApp b c m)).inv ≫
        _ ◁ (A.actIdIso b (A.actObj c m)).inv ≫ _ ◁ (ρ_ _).inv = (idω A b c m).hom
      change _ = (λ_ (A.assocApp b c m)).hom ≫ (ρ_ (A.assocApp b c m)).inv ≫
        _ ◁ ((A.actIdIso b (A.actObj c m)).inv ≫ (ρ_ _).inv)
      rw [whiskerLeft_comp]
  have h₂ : (A.mergeId₂ a b (A.actObj c m)).inv = (A.act.mapId (a, P)).inv ≫ A.act.map₂ z := rfl
  have hR : (λ_ (A.act.map g)).hom =
      (A.act.mapId _).inv ▷ A.act.map g ≫ (A.act.mapComp (𝟙 _) g).inv ≫
        A.act.map₂ (λ_ g).hom := by
    rw [A.act.map₂_left_unitor]
    simp
  rw [h₂]
  change (A.act.mapComp (𝟙 _) g).inv ≫ A.act.map₂ w ≫ (A.act.mapComp g (g' ≫ 𝟙 _)).hom ≫
      A.act.map g ◁ (A.act.mapComp g' (𝟙 (a, P))).hom =
    (A.act.mapId _).hom ▷ A.act.map g ≫ (λ_ (A.act.map g)).hom ≫ (ρ_ (A.act.map g)).inv ≫
      A.act.map g ◁ (((A.act.mapId (a, P)).inv ≫ A.act.map₂ z) ≫ (ρ_ (A.act.map g')).inv ≫
        A.act.map g' ◁ (A.act.mapId (a, P)).inv)
  rw [hR, ← map₂_rightUnitor_inv_mapComp A.act g', ← hw]
  simp only [whiskerLeft_comp, PrelaxFunctor.map₂_comp, Category.assoc,
    hom_inv_whiskerRight_assoc, A.act.map₂_whisker_left, Iso.inv_hom_id_assoc]
  rw [reassoc_of% map₂_rightUnitor_inv_mapComp A.act g]

/-- The inverse squares of the identity are unitors. -/
theorem idχNat_inv {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    ((idModuleData A).χNat f x).inv =
      (λ_ (A.actHom f x)).hom ≫ (ρ_ (A.actHom f x)).inv := rfl

/-- The cell `ω` of the identity, on 2-morphisms. -/
theorem idω_hom (a b : C) (m : M) :
    (idω A a b m).hom = (λ_ (A.assocApp a b m)).hom ≫ (ρ_ _).inv ≫
      A.assocApp a b m ◁ ((A.actIdIso a (A.actObj b m)).inv ≫ (ρ_ _).inv) := rfl

/-- The associativity axiom of the identity. -/
theorem id_assoc_axiom : (idModuleData A).AssocAxiom (idω A) := by
  intro a b c m
  have e₁ : (A.actHomIso (Iso.refl (MC.assocApp a b c)) ((Pseudofunctor.id M).mapId m)).hom =
      𝟙 _ := A.act.map₂_id _
  have e₂ : ((Pseudofunctor.id M).mapComp₃ (A.actHom (MC.assocApp a b c) (𝟙 m))
      (A.assocApp a (MC.tensorObj b c) m) (A.actHom (𝟙 a) (A.assocApp b c m))).inv ≫
        (Pseudofunctor.id M).map₂ (A.pentagonator a b c m).hom ≫
          ((Pseudofunctor.id M).mapComp (A.assocApp (MC.tensorObj a b) c m)
            (A.assocApp a b (A.actObj c m))).hom = (A.pentagonator a b c m).hom := by
    change (A.actHom (MC.assocApp a b c) (𝟙 m) ◁ 𝟙 (A.assocApp a (MC.tensorObj b c) m ≫
      A.actHom (𝟙 a) (A.assocApp b c m)) ≫ 𝟙 _) ≫ (A.pentagonator a b c m).hom ≫ 𝟙 _ = _
    simp
  have h := core_id_assoc (A.pentagonator a b c m).hom
    (A.actIdIso a (A.actObj (MC.tensorObj b c) m)) (A.mergeId₂ a b (A.actObj c m))
    (A.actIdIso a (A.actObj b (A.actObj c m))) (A.actIdIso (MC.tensorObj a b) (A.actObj c m))
  rw [← A.assocIdNat_id] at h
  have eN : (A.assocIdNat a b (𝟙 (A.actObj c m))).hom =
      (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (𝟙 (A.actObj c m)))).hom ▷
          A.assocApp a b (A.actObj c m) ≫
        (A.assocNat (𝟙 a) (𝟙 b) (𝟙 (A.actObj c m))).hom := rfl
  rw [eN] at h
  refine Eq.trans ?_ (h.trans ?_)
  · erw [e₁, id_whiskerRight, Category.comp_id, idχNat_inv, idχNat_inv, idω_hom, id_assoc_merge A]
    dsimp only [idModuleData, idχ, ModuleTwoFunctorData.χApp, ModuleTwoFunctorData.χNat,
      ModuleTwoFunctorData.assocSource, ModuleTwoFunctorData.assocTarget, idω, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, id, ActionData.actObj]
    bicategory
  · erw [e₂, idω_hom, idω_hom]
    dsimp only [idModuleData, idχ, ModuleTwoFunctorData.χApp, ModuleTwoFunctorData.χNat,
      ModuleTwoFunctorData.assocSource, ModuleTwoFunctorData.assocTarget, idω, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, id, ActionData.actObj]
    bicategory

end HigherFusion

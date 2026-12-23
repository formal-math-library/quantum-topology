/-
A module 2-functor from its associativity cells.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitCells.Natural

/-!
# The unit cells of a module 2-functor

A pseudofunctor between module 2-categories that commutes with the actions, with natural
associativity cells that satisfy the associativity equation, is a module 2-functor: the unit
equation at the unit determines unit cells, which are natural and satisfy the unit equation.

* `FurtherProofs.EmergentFermions.exists_unitCell`: the unit cells.
* `FurtherProofs.EmergentFermions.functorOfAssoc`: the module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open ModuleTwoFunctorData ActionData Pseudofunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- The unit acts fully on invertible 2-morphisms. -/
theorem exists_actHomIso_unit {n n' : N} {f g : n ⟶ n'}
    (τ : B.actHom (𝟙 MC.tensorUnit.unit) f ≅ B.actHom (𝟙 MC.tensorUnit.unit) g) :
    ∃ e : f ≅ g, B.actHomIso (Iso.refl _) e = τ := by
  obtain ⟨e, he⟩ := SymBicatGeneral.exists_whiskerLeftIso_eq (Bicategory.isEquivalence_app B.unit n)
    ((B.unitNat f).symm ≪≫ whiskerRightIso τ (B.unitApp n') ≪≫ B.unitNat g)
  have h : (B.actHomIso (Iso.refl _) e).hom ▷ B.unitApp n' ≫ (B.unitNat g).hom =
      (B.unitNat f).hom ≫ B.unitApp n ◁ e.hom := B.unit.hom.naturality_naturality e.hom
  exact ⟨e, Iso.ext ((Bicategory.isEquivalence_app B.unit n').whiskerRight_injective
    ((cancel_mono (B.unitNat g).hom).1
      (h.trans ((congrArg (fun t => (B.unitNat f).hom ≫ t) he).trans
        (Iso.hom_inv_id_assoc (B.unitNat f) _)))))⟩

variable {F : ModuleTwoFunctorData A B} {ω : ∀ a b m, F.AssocCell a b m}

/-- Some unit cell satisfies the unit equation at the unit. -/
theorem exists_unitAt (ω : ∀ a b m, F.AssocCell a b m) (m : M) :
    ∃ γ : F.UnitCell m, UnitAt ω γ MC.tensorUnit.unit := by
  let I := MC.tensorUnit.unit
  obtain ⟨Q, hQ⟩ := exists_overCell_compOver (K := F.toPseudofunctor)
    (B.isEquivalence_assocApp I I (F.obj m)) (ω I I m).symm (idSquare F (MC.tensorUnit.rApp I) m)
    (B.mu I (F.obj m)).symm (A.mu I m).symm
  obtain ⟨t, rfl⟩ := exists_trianglePaste_eq (isEquivalence_χApp F I m)
    (F.χNat (𝟙 I) (A.unitApp m)) Q
  obtain ⟨γ, hγ⟩ := exists_actHomIso_unit (B := B)
    ((B.actComp (𝟙 I) (𝟙 I) (F.χApp I m) (F.map (A.unitApp m)) ≪≫
      B.actHomIso (λ_ (𝟙 I)) (Iso.refl _)).symm ≪≫ t.symm)
  refine ⟨γ.symm, ?_⟩
  have e : (B.actComp (𝟙 I) (𝟙 I) (F.χApp I m) (F.map (A.unitApp m)) ≪≫
      B.actHomIso (λ_ (𝟙 I)) γ.symm.symm).symm = t := by
    have h : B.actHomIso (λ_ (𝟙 I)) γ =
        B.actHomIso (λ_ (𝟙 I)) (Iso.refl _) ≪≫ B.actHomIso (Iso.refl _) γ := by
      ext
      simp only [actHomIso, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, ← B.act.map₂_comp]
      exact congrArg B.act.map₂ (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
    rw [Iso.symm_symm_eq, h, hγ]
    ext
    simp
  unfold UnitAt actTriangle
  rw [e]
  exact hQ

/-- **The unit cells of a module 2-functor follow from its associativity cells.** -/
theorem exists_unitCell (F : ModuleTwoFunctorData A B) (ω : ∀ a b m, F.AssocCell a b m)
    (hn : ∀ {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m'),
      B.actHom (MC.tensorHom f g) (F.map x) ◁ (ω a' b' m').hom ≫
          (pasteNat (B.assocNat f g (F.map x))
            (pasteNat (B.actNat (idNat f) (F.χNat g x)) (F.χNat f (A.actHom g x)))).hom =
        (pasteNat (F.χNat (MC.tensorHom f g) x)
            (F.toPseudofunctor.mapSquare (A.assocNat f g x))).hom ≫
          (ω a b m).hom ▷ F.map (A.actHom f (A.actHom g x)))
    (ha : F.AssocAxiom ω) :
    ∃ γ : ∀ m, F.UnitCell m,
      (∀ {m m' : M} (x : m ⟶ m'),
        B.actHom (𝟙 MC.tensorUnit.unit) (F.map x) ◁ (γ m').hom ≫
            (pasteNat (F.χNat (𝟙 MC.tensorUnit.unit) x)
              (F.toPseudofunctor.mapSquare (A.unitNat x))).hom =
          (B.unitNat (F.map x)).hom ≫ (γ m).hom ▷ F.map x) ∧
      F.UnitAxiom ω γ := by
  have hω : AssocNatural ω := fun f g x =>
    overCell_compOver_compOver_iff.2 (LegsComm.of_cube (hn f g x))
  choose γ hγ using exists_unitAt ω
  have hnat {m m' : M} (x : m ⟶ m') := (hγ m).natural hω (hγ m') x
  refine ⟨γ, hnat, fun a m => ?_⟩
  have he : Bicategory.IsEquivalence (B.actHom
      (MC.tensorHom (MC.tensorUnit.rApp a) (𝟙 MC.tensorUnit.unit)) (F.map (𝟙 m))) := by
    obtain ⟨f, ⟨η⟩, ⟨ε⟩⟩ := SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator
      (Bicategory.isEquivalence_app MC.tensorUnit.rightUnitor a)
      ⟨𝟙 MC.tensorUnit.unit, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
    exact Bicategory.IsEquivalence.map' B.act (f := _ ×ₘ F.map (𝟙 m)) ⟨f ×ₘ 𝟙 _,
      ⟨Iso.prod η ((F.mapId m).symm ≪≫ (ρ_ _).symm)⟩, ⟨Iso.prod ε (λ_ _ ≪≫ F.mapId m)⟩⟩
  have h := ((hγ m).tensor hω ha a).of_natural hω (MC.tensorUnit.rApp a) (hnat (𝟙 m)) he
  exact core_freeUnitAxiom (ω a MC.tensorUnit.unit m).symm (F.χNat (𝟙 a) (A.unitApp m))
    (B.actComp (𝟙 a) (𝟙 a) (F.χApp MC.tensorUnit.unit m) (F.map (A.unitApp m)) ≪≫
      B.actHomIso (λ_ (𝟙 a)) (γ m).symm).symm (F.χNat (MC.tensorUnit.rApp a) (𝟙 m))
    (B.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (F.mapId m)) _ _
    (overCell_of_compOver_iff.1 h)

/-- A module 2-functor from its associativity cells. -/
def functorOfAssoc (F : ModuleTwoFunctorData A B) (ω : ∀ a b m, F.AssocCell a b m)
    (hn : ∀ {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m'),
      B.actHom (MC.tensorHom f g) (F.map x) ◁ (ω a' b' m').hom ≫
          (pasteNat (B.assocNat f g (F.map x))
            (pasteNat (B.actNat (idNat f) (F.χNat g x)) (F.χNat f (A.actHom g x)))).hom =
        (pasteNat (F.χNat (MC.tensorHom f g) x)
            (F.toPseudofunctor.mapSquare (A.assocNat f g x))).hom ≫
          (ω a b m).hom ▷ F.map (A.actHom f (A.actHom g x)))
    (ha : F.AssocAxiom ω) : ModuleTwoFunctor A B where
  toModuleTwoFunctorData := F
  ω := ω
  ω_naturality := hn
  γ := (exists_unitCell F ω hn ha).choose
  γ_naturality := (exists_unitCell F ω hn ha).choose_spec.1
  assoc_axiom := ha
  unit_axiom := (exists_unitCell F ω hn ha).choose_spec.2

end FurtherProofs.EmergentFermions

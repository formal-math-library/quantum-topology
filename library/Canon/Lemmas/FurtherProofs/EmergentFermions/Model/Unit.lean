import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Associahedron
import Canon.HigherFusion.BraidedDelooping

/-!
# The unit of a fermion delooping

The unit of the group is a unit for the tensor product of the delooping, with the unitors of the
braided category.

## Main definitions

* `FurtherProofs.EmergentFermions.StepDelooping.relabel`: isomorphisms of the objects of
  1-morphisms as a transformation.
* `FurtherProofs.EmergentFermions.FermionDelooping.tensorUnit`: the unit.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

namespace StepDelooping

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {K : Type w} [Monoid K]
  {R : StepRelation M K} {X : Type u₁} [Bicategory.{w₁, v₁} X]
  {F G : Pseudofunctor X (StepDelooping R)}

theorem isStep_unit {k l : K} (h : k = l) : R.IsStep k l (𝟙_ M) := h ▸ R.unit k

/-- Isomorphisms of the objects of 1-morphisms, as a transformation with unit components. -/
def relabel (he : ∀ a, (F.obj a).elt = (G.obj a).elt)
    (e : ∀ {a b : X} (f : a ⟶ b), Hom.obj (F.map f) ≅ Hom.obj (G.map f))
    (hn : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g),
      CategoryStruct.comp (X := Hom.obj (F.map f)) (F.map₂ η) (e g).hom = (e f).hom ≫ G.map₂ η)
    (hi : ∀ a : X, (e (𝟙 a)).hom ≫ ((G.mapId a).hom : Hom.obj (G.map (𝟙 a)) ⟶ 𝟙_ M) =
      (F.mapId a).hom)
    (hc : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c), (e (f ≫ g)).hom ≫ (G.mapComp f g).hom =
      CategoryStruct.comp (X := Hom.obj (F.map (f ≫ g)))
        (Y := Hom.obj (F.map f) ⊗ Hom.obj (F.map g)) (F.mapComp f g).hom
        ((e f).hom ⊗ₘ (e g).hom)) :
    F ⟶ G where
  app a := (⟨𝟙_ M, isStep_unit (he a)⟩ : Hom _ _)
  naturality f := homIso (ρ_ (Hom.obj (F.map f)) ≪≫ e f ≪≫ (λ_ (Hom.obj (G.map f))).symm)
  naturality_naturality η := HigherFusion.unitTrans_natural (hn η)
  naturality_id a := HigherFusion.unitTrans_id (hi a)
  naturality_comp f g := HigherFusion.unitTrans_comp (hc f g)

theorem isPseudonaturalEquivalence_relabel {he : ∀ a, (F.obj a).elt = (G.obj a).elt}
    {e : ∀ {a b : X} (f : a ⟶ b), Hom.obj (F.map f) ≅ Hom.obj (G.map f)} {hn hi hc} :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (relabel he e hn hi hc) := fun a =>
  ⟨.mkOfAdjointifyCounit (g := (⟨𝟙_ M, isStep_unit (he a).symm⟩ : Hom _ _))
    (homIso (λ_ (𝟙_ M)).symm) (homIso (λ_ (𝟙_ M))), rfl⟩

end StepDelooping

namespace FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} (P : LineCrossing F) (x : AssociatorCochain c)

/-- The left unitor. -/
def leftUnitorTrans : (Bicategory.Prod.sectR (⟨1⟩ : FermionDelooping F c)
      (FermionDelooping F c)).toPseudofunctor.comp (tensor (F.steps c)) ⟶ Pseudofunctor.id _ :=
  relabel (fun a => one_mul a.elt) (fun f => λ_ (Hom.obj f))
    (fun {_ _ f g} η => by
      change (𝟙 (𝟙_ M) ⊗ₘ (η : Hom.obj f ⟶ Hom.obj g)) ≫ (λ_ (Hom.obj g)).hom =
        (λ_ (Hom.obj f)).hom ≫ (η : Hom.obj f ⟶ Hom.obj g)
      simp)
    (fun _ => by
      change (λ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M) = (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
      monoidal)
    (fun f g => by
      change (λ_ (Hom.obj f ⊗ Hom.obj g)).hom ≫ 𝟙 (Hom.obj f ⊗ Hom.obj g) =
        (((ρ_ (𝟙_ M)).inv ⊗ₘ 𝟙 (Hom.obj f ⊗ Hom.obj g)) ≫
          tensorμ (𝟙_ M) (𝟙_ M) (Hom.obj f) (Hom.obj g)) ≫
            ((λ_ (Hom.obj f)).hom ⊗ₘ (λ_ (Hom.obj g)).hom)
      simp only [MonoidalCategory.tensorHom_id, show (ρ_ (𝟙_ M)).inv = (λ_ (𝟙_ M)).inv by monoidal,
        Category.comp_id, Category.assoc]
      exact tensor_left_unitality (Hom.obj f) (Hom.obj g))

/-- The right unitor. -/
def rightUnitorTrans : (Bicategory.Prod.sectL (FermionDelooping F c)
      (⟨1⟩ : FermionDelooping F c)).toPseudofunctor.comp (tensor (F.steps c)) ⟶
    Pseudofunctor.id _ :=
  relabel (fun a => mul_one a.elt) (fun f => ρ_ (Hom.obj f))
    (fun {_ _ f g} η => by
      change MonoidalCategory.tensorHom (C := M) η (𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj g)).hom = _
      rw [MonoidalCategory.tensorHom_id]
      exact MonoidalCategory.rightUnitor_naturality (C := M) η)
    (fun _ => by
      change (ρ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M) = (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
      monoidal)
    (fun f g => by
      change (ρ_ (Hom.obj f ⊗ Hom.obj g)).hom ≫ 𝟙 (Hom.obj f ⊗ Hom.obj g) =
        ((𝟙 (Hom.obj f ⊗ Hom.obj g) ⊗ₘ (λ_ (𝟙_ M)).inv) ≫
          tensorμ (Hom.obj f) (Hom.obj g) (𝟙_ M) (𝟙_ M)) ≫
            ((ρ_ (Hom.obj f)).hom ⊗ₘ (ρ_ (Hom.obj g)).hom)
      simp only [MonoidalCategory.id_tensorHom, Category.comp_id, Category.assoc]
      exact tensor_right_unitality (Hom.obj f) (Hom.obj g))

/-- The unit. -/
noncomputable def tensorUnit : CategoryTheory.TensorUnit (tensorAssociator P x) where
  unit := ⟨1⟩
  leftUnitor := StatementNotions.equivalenceOfTrans leftUnitorTrans
    isPseudonaturalEquivalence_relabel
  rightUnitor := StatementNotions.equivalenceOfTrans rightUnitorTrans
    isPseudonaturalEquivalence_relabel

end FermionDelooping

end FurtherProofs.EmergentFermions

/-
The action on augmented objects.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransMonadLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitMem

/-!
# Augmented objects as a module 2-category

A monoidal bicategory acts by tensoring on the left on the objects with an augmentation of
`𝟙 Y ⊗ a`; all the structure cells are those of the monoidal bicategory.

* `HigherFusion.Reduction.algAct`: the action.
* `HigherFusion.Reduction.algModule`: the module 2-category.
* `HigherFusion.Reduction.algModule_isLinear`: it is linear.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M) {e : M} {a : e ⟶ e}
  (μ : a ≫ a ⟶ a) (η : 𝟙 e ⟶ a)

/-- Tensoring on the left, on augmented objects. -/
def algAct : M × (endMonad MC.toTensorAssociator μ η).Alg ⥤ᵖ
    (endMonad MC.toTensorAssociator μ η).Alg where
  obj p := tensorAlg MC.toTensorAssociator μ η p.1 p.2
  map f := ⟨MC.tensorHom f.1 f.2.1, mem_tensorHom MC.toTensorAssociator μ η f.1 f.2.2⟩
  map₂ {_ _ f g} θ := MC.tensor.map₂ (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1) (θ.1 ×ₘ θ.2)
  map₂_id f := MC.tensor.map₂_id (f.1 ×ₘ f.2.1)
  map₂_comp {_ _ f g h} _ _ :=
    MC.tensor.map₂_comp (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1) (h := h.1 ×ₘ h.2.1) _ _
  mapId p := TransMonad.isoMk (MC.tensor.mapId (p.1, p.2.obj))
  mapComp f g := TransMonad.isoMk (MC.tensor.mapComp (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1))
  map₂_whisker_left {_ _ _} f {g h} _ :=
    MC.tensor.map₂_whisker_left (f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1) (h := h.1 ×ₘ h.2.1) _
  map₂_whisker_right {_ _ _ f g} _ h :=
    MC.tensor.map₂_whisker_right (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1) _ (h.1 ×ₘ h.2.1)
  map₂_associator f g h :=
    MC.tensor.map₂_associator (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1) (h.1 ×ₘ h.2.1)
  map₂_left_unitor f := MC.tensor.map₂_left_unitor (f.1 ×ₘ f.2.1)
  map₂_right_unitor f := MC.tensor.map₂_right_unitor (f.1 ×ₘ f.2.1)

variable {MC μ η}

/-- The associativity transformation. -/
def algAssocHom :
    ((MC.tensor.prod (Pseudofunctor.id _)).comp (algAct MC μ η)) ⟶
      (Prod.reassoc M M _).toPseudofunctor.comp
        (((Pseudofunctor.id M).prod (algAct MC μ η)).comp (algAct MC μ η)) where
  app p := ⟨MC.assocApp p.1.1 p.1.2 p.2.obj, mem_assocApp MC μ η p.1.1 p.1.2 p.2⟩
  naturality f := TransMonad.isoMk (MC.assocNat f.1.1 f.1.2 f.2.1)
  naturality_naturality {_ _ f g} θ :=
    MC.associator.hom.naturality_naturality (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1)
      (θ.1 ×ₘ θ.2)
  naturality_id p := MC.associator.hom.naturality_id (p.1, p.2.obj)
  naturality_comp f g := MC.associator.hom.naturality_comp (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1)

/-- The inverse associativity transformation. -/
def algAssocInv :
    (Prod.reassoc M M _).toPseudofunctor.comp
        (((Pseudofunctor.id M).prod (algAct MC μ η)).comp (algAct MC μ η)) ⟶
      ((MC.tensor.prod (Pseudofunctor.id _)).comp (algAct MC μ η)) where
  app p := ⟨MC.assocInvApp p.1.1 p.1.2 p.2.obj,
    TransMonad.mem_rightAdjoint (MC.assocAdjunction p.1.1 p.1.2 p.2.obj)
      (mem_assocApp MC μ η p.1.1 p.1.2 p.2)⟩
  naturality f := TransMonad.isoMk (MC.assocInvNat f.1.1 f.1.2 f.2.1)
  naturality_naturality {_ _ f g} θ :=
    MC.associator.inv.naturality_naturality (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1)
      (θ.1 ×ₘ θ.2)
  naturality_id p := MC.associator.inv.naturality_id (p.1, p.2.obj)
  naturality_comp f g := MC.associator.inv.naturality_comp (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1)

/-- The associativity equivalence. -/
def algAssoc : Bicategory.Equivalence
    ((MC.tensor.prod (Pseudofunctor.id _)).comp (algAct MC μ η))
    ((Prod.reassoc M M _).toPseudofunctor.comp
      (((Pseudofunctor.id M).prod (algAct MC μ η)).comp (algAct MC μ η))) where
  hom := algAssocHom
  inv := algAssocInv
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun p => TransMonad.isoMk (MC.assocUnitIso p.1.1 p.1.2 p.2.obj))
    (fun f => MC.associator.unit.hom.as.naturality (f.1 ×ₘ f.2.1))
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun p => TransMonad.isoMk (MC.assocCounitIso p.1.1 p.1.2 p.2.obj))
    (fun f => MC.associator.counit.hom.as.naturality (f.1 ×ₘ f.2.1))
  left_triangle := by
    ext p
    exact congrArg (fun m => m.as.app (p.1, p.2.obj)) MC.associator.left_triangle_hom

/-- The unit transformation. -/
def algUnitHom :
    ((Bicategory.Prod.sectR MC.tensorUnit.unit _).toPseudofunctor.comp (algAct MC μ η)) ⟶
      Pseudofunctor.id _ where
  app m := ⟨MC.tensorUnit.lApp m.obj, mem_lApp MC μ η m⟩
  naturality f := TransMonad.isoMk (MC.tensorUnit.lNat f.1)
  naturality_naturality {_ _ f g} θ :=
    MC.tensorUnit.leftUnitor.hom.naturality_naturality (f := f.1) (g := g.1) θ
  naturality_id m := MC.tensorUnit.leftUnitor.hom.naturality_id m.obj
  naturality_comp f g := MC.tensorUnit.leftUnitor.hom.naturality_comp f.1 g.1

/-- The inverse unit transformation. -/
def algUnitInv :
    Pseudofunctor.id _ ⟶
      ((Bicategory.Prod.sectR MC.tensorUnit.unit _).toPseudofunctor.comp (algAct MC μ η)) where
  app m := ⟨MC.tensorUnit.leftUnitor.inv.app m.obj,
    TransMonad.mem_rightAdjoint (MC.tensorUnit.leftUnitor.appAdjunction m.obj)
      (mem_lApp MC μ η m)⟩
  naturality f := TransMonad.isoMk (MC.tensorUnit.leftUnitor.inv.naturality f.1)
  naturality_naturality {_ _ f g} θ :=
    MC.tensorUnit.leftUnitor.inv.naturality_naturality (f := f.1) (g := g.1) θ
  naturality_id m := MC.tensorUnit.leftUnitor.inv.naturality_id m.obj
  naturality_comp f g := MC.tensorUnit.leftUnitor.inv.naturality_comp f.1 g.1

/-- The component of a modification between transformations of pseudofunctors. -/
def modAppIso {B : Type*} [Bicategory B] {D : Type*} [Bicategory D] {F G : B ⥤ᵖ D}
    {σ τ : F ⟶ G} (Γ : σ ≅ τ) (x : B) : σ.app x ≅ τ.app x where
  hom := Γ.hom.as.app x
  inv := Γ.inv.as.app x
  hom_inv_id := congrArg (fun m => m.as.app x) Γ.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app x) Γ.inv_hom_id

/-- The unit equivalence. -/
def algUnit : Bicategory.Equivalence
    ((Bicategory.Prod.sectR MC.tensorUnit.unit _).toPseudofunctor.comp (algAct MC μ η))
    (Pseudofunctor.id _) where
  hom := algUnitHom
  inv := algUnitInv
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun m => TransMonad.isoMk (modAppIso MC.tensorUnit.leftUnitor.unit m.obj))
    (fun f => MC.tensorUnit.leftUnitor.unit.hom.as.naturality f.1)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun m => TransMonad.isoMk (modAppIso MC.tensorUnit.leftUnitor.counit m.obj))
    (fun f => MC.tensorUnit.leftUnitor.counit.hom.as.naturality f.1)
  left_triangle := by
    ext m
    exact congrArg (fun Γ => Γ.as.app m.obj) MC.tensorUnit.leftUnitor.left_triangle_hom

-- The coherence equations are checked against those of `MC` cell by cell.
set_option maxHeartbeats 1000000 in
variable (MC μ η) in
/-- The augmented objects as a module 2-category. -/
def algModule : ModuleTwoCategory MC (endMonad MC.toTensorAssociator μ η).Alg where
  act := algAct MC μ η
  assoc := algAssoc
  unit := algUnit
  pentagonator a b c m := TransMonad.isoMk (MC.pentagonator.app a b c m.obj)
  pentagonator_naturality f g h x := MC.pentagonator.naturality f g h x.1
  lambda c m := TransMonad.isoMk (MC.twoUnitors.lambda c m.obj)
  lambda_naturality f x := MC.twoUnitors.lambda_naturality f x.1
  mu c m := TransMonad.isoMk (MC.twoUnitors.mu c m.obj)
  mu_naturality f x := MC.twoUnitors.mu_naturality f x.1
  associahedron a b c d m := MC.associahedron a b c d m.obj
  unitPrism₂ a c m := MC.unitPrism₂ a c m.obj
  unitPrism₃ a b m := MC.unitPrism₃ a b m.obj

section Linear

variable (k : Type w₀) [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] (hlin : MC.IsLinear k)

variable (μ η) in
include hlin in
/-- The action on augmented objects is linear. -/
theorem algModule_isLinear : (algModule MC μ η).IsLinear k where
  map₂_add_smul_right φ θ θ' r := hlin.map₂_add_smul_right φ θ θ' r
  map₂_add_smul_left φ φ' θ r := hlin.map₂_add_smul_left φ φ' θ r

variable (MC) in
include hlin in
/-- The pseudofunctor `Y ↦ Y ⊗ e` is additive on 2-morphisms. -/
theorem additive_partialObj (e : M) (a b : M) :
    ((partialObj MC.tensor e).mapFunctor a b).Additive where
  map_add {f g θ θ'} := by
    change MC.tensor.map₂ (f := f ×ₘ 𝟙 e) (g := g ×ₘ 𝟙 e) ((θ + θ') ×ₘ 𝟙 (𝟙 e)) =
      MC.tensor.map₂ (f := f ×ₘ 𝟙 e) (g := g ×ₘ 𝟙 e) (θ ×ₘ 𝟙 (𝟙 e)) +
        MC.tensor.map₂ (f := f ×ₘ 𝟙 e) (g := g ×ₘ 𝟙 e) (θ' ×ₘ 𝟙 (𝟙 e))
    have h := hlin.map₂_add_smul_left θ θ' (𝟙 (𝟙 e)) 1
    rw [one_smul, one_smul] at h
    exact h

end Linear

end HigherFusion.Reduction

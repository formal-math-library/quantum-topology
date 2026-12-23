/-
Images of module transformations after a linear module 2-functor.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.Bicategory.DirectSum.Family
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModuleTwoFunctorEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Semisimple
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Inverses

/-!
# Direct sums of module 2-functors, componentwise and after a module 2-functor

Composition with a linear module 2-functor preserves orthogonal inclusions and projections of
linear module 2-functors, and the components of a direct sum are a direct sum.

* `HigherFusion.Reduction.postHom`: composition with a module 2-functor on transformations.
* `HigherFusion.Reduction.appSum`: the components of a direct sum.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- A linear module 2-functor followed by another. -/
abbrev compEnd (F G : LinearModuleEnd k A) : LinearModuleEnd k A :=
  ⟨F.1.comp G.1, isLinear_comp k F.2 G.2⟩

/-- A transformation followed by a module 2-functor. -/
def postHom {F F' : LinearModuleEnd k A} (θ : F ⟶ F') (G : LinearModuleEnd k A) :
    compEnd F G ⟶ compEnd F' G :=
  InducedBicategory.mkHom (postTransformation θ.hom G.1)

/-- An invertible 2-morphism between linear module 2-functors, underlying. -/
def homIso {F F' : LinearModuleEnd k A} {f g : F ⟶ F'} (η : f ≅ g) : f.hom ≅ g.hom where
  hom := η.hom.hom
  inv := η.inv.hom
  hom_inv_id := congrArg (fun Γ ↦ Γ.hom) η.hom_inv_id
  inv_hom_id := congrArg (fun Γ ↦ Γ.hom) η.inv_hom_id

/-- A module modification followed by a module 2-functor, invertible. -/
def postHomIso {F F' : ModuleTwoFunctor A A} {θ θ' : F ⟶ F'} (Γ : θ ≅ θ')
    (G : ModuleTwoFunctor A A) : postTransformation θ G ≅ postTransformation θ' G where
  hom := postModification Γ.hom G
  inv := postModification Γ.inv G
  hom_inv_id := Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m ↦ by
    change G.map₂ (Γ.hom.1.as.app m) ≫ G.map₂ (Γ.inv.1.as.app m) = 𝟙 _
    rw [← PrelaxFunctor.map₂_comp]
    exact (congrArg (fun Δ ↦ G.map₂ (Δ.1.as.app m)) Γ.hom_inv_id).trans (G.map₂_id _))
  inv_hom_id := Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m ↦ by
    change G.map₂ (Γ.inv.1.as.app m) ≫ G.map₂ (Γ.hom.1.as.app m) = 𝟙 _
    rw [← PrelaxFunctor.map₂_comp]
    exact (congrArg (fun Δ ↦ G.map₂ (Δ.1.as.app m)) Γ.inv_hom_id).trans (G.map₂_id _))

/-- An inclusion followed by its projection, after a module 2-functor. -/
def postUnit {F F' : LinearModuleEnd k A} {σ : F' ⟶ F} {π : F ⟶ F'} (η : σ ≫ π ≅ 𝟙 F')
    (G : LinearModuleEnd k A) : postHom σ G ≫ postHom π G ≅ 𝟙 (compEnd F' G) :=
  InducedBicategory.isoMk
    ((postWhiskerCompIso σ.hom π.hom G.1).symm ≪≫ postHomIso (homIso η) G.1 ≪≫
      postWhiskerIdIso F'.1 G.1)

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- A conjugate of an isomorphism is undone by conjugating back. -/
theorem inv_conj_hom {a b : M} {x y z v : a ⟶ b} (i : x ≅ y) (γ : y ≅ z) (j : v ≅ z) :
    i.inv ≫ (i ≪≫ γ ≪≫ j.symm).hom ≫ j.hom = γ.hom := by
  simp

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- An invertible 2-morphism after an equivalence comes from one before it. -/
theorem exists_whiskerRightIso_of_isEquivalence {W Y Z : M} {e : Y ⟶ Z} (he : IsEquivalence e)
    {a b : W ⟶ Y} (γ : a ≫ e ≅ b ≫ e) : ∃ θ : a ≅ b, whiskerRightIso θ e = γ := by
  have := isEquivalence_postcomp he W
  exact ⟨((postcomposing W Y Z).obj e).preimageIso γ,
    Iso.ext (((postcomposing W Y Z).obj e).map_preimage γ.hom)⟩

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k]

/-- The component at an object, as an additive map. -/
def appHom {F G : LinearModuleEnd k A} (f g : F ⟶ G) (X : M) :
    (f ⟶ g) →+ (f.hom.trans.app X ⟶ g.hom.trans.app X) :=
  AddMonoidHom.mk' (fun Γ ↦ Γ.hom.1.as.app X) fun _ _ ↦ rfl

/-- The components of a zero transformation are zero. -/
theorem isZero_app {F G : LinearModuleEnd k A} {f : F ⟶ G} (hf : IsZero f) (X : M) :
    IsZero (f.hom.trans.app X) :=
  (IsZero.iff_id_eq_zero _).2 <| (congrArg (appHom f f X) ((IsZero.iff_id_eq_zero f).1 hf)).trans
    (map_zero _)

/-- A zero composite stays zero after a module 2-functor. -/
theorem isZero_postHom {F F' F'' : LinearModuleEnd k A} {σ : F ⟶ F'} {π : F' ⟶ F''}
    (h : IsZero (σ ≫ π)) (G : LinearModuleEnd k A) : IsZero (postHom σ G ≫ postHom π G) := by
  refine (IsZero.iff_id_eq_zero _).2
    (InducedBicategory.hom₂_ext (modification_ext fun X ↦ IsZero.eq_of_src ?_ _ _))
  have := G.2
  have := Pseudofunctor.IsLinear.additive (k := k) (F := G.1.toPseudofunctor)
    (F.1.obj X) (F''.1.obj X)
  exact ((G.1.toPseudofunctor.mapFunctor _ _).map_isZero (isZero_app h X)).of_iso
    (G.1.toPseudofunctor.mapComp (σ.hom.trans.app X) (π.hom.trans.app X)).symm

/-- The components of a direct sum of linear module 2-functors. -/
def appSum [IsLocallyAdditive (LinearModuleEnd k A)] {J : Type} [Fintype J]
    {x : J → LinearModuleEnd k A} (S : FamilyDirectSum x) (X : M) :
    FamilyDirectSum fun j ↦ (x j).1.obj X where
  pt := S.pt.1.obj X
  π j := (S.π j).hom.trans.app X
  incl j := (S.incl j).hom.trans.app X
  unit j := appIso (S.unit j) X
  orth h := isZero_app (S.orth h) X
  split j := (S.split j).hom.1.as.app X
  merge j := (S.merge j).hom.1.as.app X
  merge_split j := congrArg (fun Γ ↦ Γ.hom.1.as.app X) (S.merge_split j)
  total :=
    (map_sum (appHom (𝟙 S.pt) (𝟙 S.pt) X) (fun j ↦ S.split j ≫ S.merge j) Finset.univ).symm.trans
      (congrArg (appHom (𝟙 S.pt) (𝟙 S.pt) X) S.total)

end HigherFusion.Reduction

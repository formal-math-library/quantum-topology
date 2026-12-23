/-
Module transformations between module 2-functors into equivariant objects.
-/
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftFunctor

/-!
# Module transformations into equivariant objects

A module transformation between the underlying module 2-functors of two module 2-functors into
equivariant objects lifts as soon as it has squares over the given 1-morphisms that respect the
merging cells and commute with its cells.  Likewise a module modification between underlying
transformations lifts when it commutes with the squares.

* `HigherFusion.Reduction.ModuleMerge.underlying`: the underlying module 2-functor.
* `HigherFusion.Reduction.ModuleMerge.liftTransformation`: the lifted transformation.
* `HigherFusion.Reduction.ModuleMerge.liftModification`: the lifted modification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}
  {W : ModuleMerge A K}

/-- The underlying pseudofunctor, with the comparison. -/
def underlyingData (G : ModuleTwoFunctor B W.equivariantModule) : ModuleTwoFunctorData B A where
  toPseudofunctor :=
    { obj := fun X => (G.obj X).obj
      map := fun f => (G.map f).1.hom
      map₂ := fun η => (G.map₂ η).1
      map₂_id := fun f => congrArg (fun t => t.1) (G.map₂_id f)
      map₂_comp := fun η θ => congrArg (fun t => t.1) (G.map₂_comp η θ)
      mapId := fun X => (MergeData.Equivariant.forget W.mergeData).map₂Iso (G.mapId X)
      mapComp := fun f g => (MergeData.Equivariant.forget W.mergeData).map₂Iso (G.mapComp f g)
      map₂_whisker_left := fun {_ _ _} f {_ _} θ => congrArg (fun t => t.1) (G.map₂_whisker_left f θ)
      map₂_whisker_right := fun θ h => congrArg (fun t => t.1) (G.map₂_whisker_right θ h)
      map₂_associator := fun f g h => congrArg (fun t => t.1) (G.map₂_associator f g h)
      map₂_left_unitor := fun f => congrArg (fun t => t.1) (G.map₂_left_unitor f)
      map₂_right_unitor := fun f => congrArg (fun t => t.1) (G.map₂_right_unitor f) }
  χ :=
    { app := fun p => (G.χApp p.1 p.2).1.hom
      naturality := fun f =>
        (MergeData.Equivariant.forget W.mergeData).map₂Iso (G.χNat f.1 f.2)
      naturality_naturality := fun η => congrArg (fun t => t.1) (G.χ.naturality_naturality η)
      naturality_id := fun p => congrArg (fun t => t.1) (G.χ.naturality_id p)
      naturality_comp := fun f g => congrArg (fun t => t.1) (G.χ.naturality_comp f g) }
  χ_isEquivalence p := by
    obtain ⟨e, he⟩ := G.χ_isEquivalence p
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := (G.χApp p.1 p.2).1.hom)
      (g := e.inv.1.hom)
      ((MergeData.Equivariant.forget W.mergeData).map₂Iso
        (e.unit ≪≫ eqToIso (by rw [he]; rfl) : 𝟙 _ ≅ G.χApp p.1 p.2 ≫ e.inv))
      ((MergeData.Equivariant.forget W.mergeData).map₂Iso
        (eqToIso (by rw [he]; rfl) ≪≫ e.counit : e.inv ≫ G.χApp p.1 p.2 ≅ 𝟙 _)), rfl⟩

/-- The underlying module 2-functor. -/
def underlying (G : ModuleTwoFunctor B W.equivariantModule) : ModuleTwoFunctor B A where
  toModuleTwoFunctorData := underlyingData G
  ω a b X := (MergeData.Equivariant.forget W.mergeData).map₂Iso (G.ω a b X)
  ω_naturality f g x := congrArg (fun t => t.1) (G.ω_naturality f g x)
  γ X := (MergeData.Equivariant.forget W.mergeData).map₂Iso (G.γ X)
  γ_naturality x := congrArg (fun t => t.1) (G.γ_naturality x)
  assoc_axiom a b c X := congrArg (fun t => t.1) (G.assoc_axiom a b c X)
  unit_axiom a X := congrArg (fun t => t.1) (G.unit_axiom a X)

variable {G G' : ModuleTwoFunctor B W.equivariantModule}

/-- The 1-morphism of pointed objects at an object. -/
def liftApp (θ : underlying G ⟶ underlying G')
    (sq : ∀ (X : N) (i : K), θ.trans.app X ≫ (G'.obj X).pt i ≅
      (G.obj X).pt i ≫ (W.F i).map (θ.trans.app X)) (X : N) :
    (G.obj X).toPointed ⟶ (G'.obj X).toPointed :=
  ⟨θ.trans.app X, sq X⟩

variable (θ : underlying G ⟶ underlying G')
  (sq : ∀ (X : N) (i : K), θ.trans.app X ≫ (G'.obj X).pt i ≅
    (G.obj X).pt i ≫ (W.F i).map (θ.trans.app X))
  (hmem : ∀ X : N, MergeData.Mem (G.obj X) (G'.obj X) (liftApp θ sq X))
  (hnat : ∀ {X Y : N} (f : X ⟶ Y),
    Pointed.IsCompat ((G.map f).1 ≫ liftApp θ sq Y) (liftApp θ sq X ≫ (G'.map f).1)
      (θ.trans.naturality f).hom)
  (hcomp : ∀ (c : C) (X : N),
    Pointed.IsCompat ((G.χApp c X).1 ≫ liftApp θ sq (B.actObj c X))
      (W.actPointed (𝟙 c) (liftApp θ sq X) ≫ (G'.χApp c X).1) (θ.comparison c X).hom)

/-- A module transformation between module 2-functors into equivariant objects, from one between
the underlying ones. -/
def liftTransformation : G ⟶ G' where
  trans :=
    { app := fun X => ⟨liftApp θ sq X, hmem X⟩
      naturality := fun f =>
        MergeData.Equivariant.isoMk (Pointed.isoMk (θ.trans.naturality f) (hnat f))
      naturality_naturality := fun η => Pointed.hom₂_ext (θ.trans.naturality_naturality η)
      naturality_id := fun X => Pointed.hom₂_ext (θ.trans.naturality_id X)
      naturality_comp := fun f g => Pointed.hom₂_ext (θ.trans.naturality_comp f g) }
  comparison c X :=
    MergeData.Equivariant.isoMk (Pointed.isoMk (θ.comparison c X) (hcomp c X))
  comparison_naturality f x := Pointed.hom₂_ext (θ.comparison_naturality f x)
  assoc_axiom a b X := Pointed.hom₂_ext (θ.assoc_axiom a b X)
  unit_axiom X := Pointed.hom₂_ext (θ.unit_axiom X)

/-- A module modification between module transformations into equivariant objects, from its
components. -/
def liftModification {φ φ' : G ⟶ G'} (γ : ∀ X : N, (φ.trans.app X).1 ⟶ (φ'.trans.app X).1)
    (hnat : ∀ {X Y : N} (f : X ⟶ Y), (G.map f).1.hom ◁ (γ Y).1 ≫ (φ'.trans.naturality f).hom.1 =
      (φ.trans.naturality f).hom.1 ≫ (γ X).1 ▷ (G'.map f).1.hom)
    (hmod : ∀ (c : C) (X : N),
      (G.χApp c X).1.hom ◁ (γ (B.actObj c X)).1 ≫ (φ'.comparison c X).hom.1 =
        (φ.comparison c X).hom.1 ≫
          A.act.map₂ (f := 𝟙 c ×ₘ (φ.trans.app X).1.hom) (g := 𝟙 c ×ₘ (φ'.trans.app X).1.hom)
            (𝟙 (𝟙 c) ×ₘ (γ X).1) ▷ (G'.χApp c X).1.hom) :
    φ ⟶ φ' :=
  ⟨{ as := { app := γ, naturality := fun f => Pointed.hom₂_ext (hnat f) } },
    fun c X => Pointed.hom₂_ext (hmod c X)⟩

end HigherFusion.Reduction.ModuleMerge

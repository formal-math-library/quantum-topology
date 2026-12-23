/-
Restriction of cocones on a surface is precomposition with the inclusion of discs.
-/
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Restrict
import Mathlib.CategoryTheory.PathCategory.MorphismProperty

/-!
# Restriction of cocones to an open subsurface

A cocone on a surface in the sense of the proofs (`Canon.DiscCocone`) gives a value to every family
of embedded discs with objects of the coefficients in them, and morphisms for isotopies, for
renumberings, for two discs in one and for a disc filled with the unit. So it is a functor on the
category that these changes generate, and the transformations of cocones are the natural
transformations. The restriction of cocones to an open subsurface is Mathlib's precomposition with
the inclusion of the discs of the subsurface.

## Main definitions

* `Published2.Links.FactorizationHomology.discFunctor`: cocones as functors on labelled discs, a
  fully faithful functor.

## Main results

* `Published2.Links.FactorizationHomology.discFunctor_restrictOpen`: restriction of cocones is
  precomposition.
* `Published2.Links.FactorizationHomology.restrictOpenFunctor_comp_discFunctor`: the same with the
  transformations.
-/

noncomputable section

universe w v u vE uE uM

open CategoryTheory Canon MonoidalCategory

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {E : Type uE} [Category.{vE} E] {M : Type uM} [TopologicalSpace M]

variable (A) in
/-- Families of embedded discs in a surface, each disc labelled by an object of the coefficients. -/
structure LabelledDiscs (o : SurfaceOrientation M) where
  /-- The number of discs. -/
  num : ℕ
  /-- The embedded discs. -/
  discs : FundamentalGroupoid (DiscEmbeddings o num)
  /-- The labels. -/
  label : Fin num → A

variable {o : SurfaceOrientation M}

/-- The elementary changes of labelled discs: isotopies and morphisms of the labels, renumberings,
two discs in one disc that takes the tensor product, and a disc put in with the unit. -/
inductive LabelledDiscs.Move : LabelledDiscs A o → LabelledDiscs A o → Type (max u v uM)
  | change {r : ℕ} {e e' : FundamentalGroupoid (DiscEmbeddings o r)} {X X' : Fin r → A}
      (p : e ⟶ e') (f : X ⟶ X') : Move ⟨r, e, X⟩ ⟨r, e', X'⟩
  | relabel {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : FundamentalGroupoid (DiscEmbeddings o r))
      (X : Fin r → A) :
      Move ⟨r, (FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).obj e, X ∘ τ⟩
        ⟨r, e, X⟩
  | fuse (r : ℕ) (e : FundamentalGroupoid (DiscEmbeddings o (r + 1))) (X : Fin (r + 2) → A) :
      Move ⟨r + 2, (FundamentalGroupoid.map (DiscConfiguration.pair r).precomp).obj e, X⟩
        ⟨r + 1, e, (DiscTuple.merge A r).obj X⟩
  | unit (r : ℕ) (e : FundamentalGroupoid (DiscEmbeddings o (r + 1))) (X : Fin r → A) :
      Move ⟨r, (FundamentalGroupoid.map (DiscConfiguration.drop r).precomp).obj e, X⟩
        ⟨r + 1, e, (DiscTuple.addUnit A r).obj X⟩

instance : Quiver (LabelledDiscs A o) := ⟨LabelledDiscs.Move⟩

variable [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [Preadditive E]
  [Linear k E]

/-- The values of a cocone at labelled discs, with its isomorphisms for the elementary changes. -/
def valuePrefunctor (σ : DiscCocone k A E o) : LabelledDiscs A o ⥤q E where
  obj x := ((σ.value x.num).obj x.discs).obj x.label
  map
    | .change (e' := e') (X := X) p f => ((σ.value _).map p).app X ≫ ((σ.value _).obj e').map f
    | .relabel τ e X => ((σ.relabel τ).hom.app e).app X
    | .fuse r e X => ((σ.fuse r).hom.app e).app X
    | .unit r e X => ((σ.unit r).hom.app e).app X

variable (k A E o) in
/-- The cocones on a surface as functors on the category that the elementary changes of labelled
discs generate. -/
def discFunctor : DiscCoconeCat k A E o ⥤ Paths (LabelledDiscs A o) ⥤ E where
  obj σ := Paths.lift (valuePrefunctor σ.cocone)
  map {σ σ'} f := Paths.liftNatTrans (fun x : LabelledDiscs A o =>
      ((f.app x.num).app x.discs).app x.label) fun {x y} m => by
    rw [Paths.lift_toPath, Paths.lift_toPath]
    cases m with
    | change p g =>
      exact (Category.assoc _ _ _).trans ((congrArg _ (((f.app _).app _).naturality g)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (congr_app ((f.app _).naturality p) _)).trans (Category.assoc _ _ _))))
    | relabel τ e X => exact congr_app (congr_app (f.relabel_comm τ) e) X
    | fuse r e X => exact congr_app (congr_app (f.fuse_comm r) e) X
    | unit r e X => exact congr_app (congr_app (f.unit_comm r) e) X
  map_id σ := rfl
  map_comp f g := rfl

/-- Transformations of cocones are determined by the natural transformations. -/
instance : (discFunctor k A E o).Faithful where
  map_injective {σ σ'} f g h := DiscCocone.Transformation.ext (funext fun r => by
    ext e X
    exact congr_app h (⟨r, e, X⟩ : LabelledDiscs A o))

/-- Every natural transformation is one of cocones. -/
instance : (discFunctor k A E o).Full where
  map_surjective {σ σ'} η := by
    have h : ∀ {x y : LabelledDiscs A o} (m : x ⟶ y), (valuePrefunctor σ.cocone).map m ≫ η.app y =
        η.app x ≫ (valuePrefunctor σ'.cocone).map m := fun {x y} m =>
      (congrArg (· ≫ η.app y) (Paths.lift_toPath _ m).symm).trans
        ((η.naturality (Quiver.Hom.toPath m)).trans
          (congrArg (η.app x ≫ ·) (Paths.lift_toPath _ m)))
    let α (r : ℕ) (e : FundamentalGroupoid (DiscEmbeddings o r)) :
        (σ.cocone.value r).obj e ⟶ (σ'.cocone.value r).obj e :=
      { app := fun X => η.app (⟨r, e, X⟩ : LabelledDiscs A o)
        naturality := fun X X' f => by
          refine Eq.trans ?_ ((h (.change (𝟙 e) f)).trans ?_) <;> simp [valuePrefunctor] <;> rfl }
    refine ⟨{ app := fun r => { app := α r, naturality := fun e e' p => ?_ }
              relabel_comm := fun τ => ?_
              fuse_comm := fun r => ?_
              unit_comm := fun r => ?_ }, ?_⟩
    · ext X
      refine Eq.trans ?_ ((h (.change p (𝟙 X))).trans ?_) <;>
        simp [valuePrefunctor, α] <;> rfl
    · ext e X
      exact h (.relabel τ e X)
    · ext e X
      exact h (.fuse r e X)
    · ext e X
      exact h (.unit r e X)
    · rfl

variable {U : Set M} (hU : IsOpen U)

/-- Labelled discs in an open subsurface are labelled discs in the surface. -/
def discInclusion : LabelledDiscs A (o.restrict hU) ⥤q LabelledDiscs A o where
  obj x := ⟨x.num, (DiscEmbeddings.openFunctor hU x.num).obj x.discs, x.label⟩
  map
    | .change p f => .change ((DiscEmbeddings.openFunctor hU _).map p) f
    | .relabel τ e X => .relabel τ ((DiscEmbeddings.openFunctor hU _).obj e) X
    | .fuse r e X => .fuse r ((DiscEmbeddings.openFunctor hU _).obj e) X
    | .unit r e X => .unit r ((DiscEmbeddings.openFunctor hU _).obj e) X

/-- **Restriction of cocones is precomposition**: the functor of a cocone that the proofs restrict
to an open subsurface is the functor of the cocone after the inclusion of the discs of the
subsurface, for every cocone and every open subset. -/
theorem discFunctor_restrictOpen (σ : DiscCocone k A E o) :
    (discFunctor k A E (o.restrict hU)).obj ⟨σ.restrictOpen hU⟩ =
      Paths.lift (discInclusion hU ⋙q Paths.of _) ⋙ (discFunctor k A E o).obj ⟨σ⟩ := by
  refine (Paths.lift_unique (valuePrefunctor (σ.restrictOpen hU)) _
    (Prefunctor.ext (fun _ => rfl) fun x y m => ?_)).symm
  refine (congrArg ((discFunctor k A E o).obj ⟨σ⟩).map
    (Paths.lift_toPath (discInclusion hU ⋙q Paths.of (LabelledDiscs A o)) m)).trans
      ((Paths.lift_toPath (valuePrefunctor σ) ((discInclusion hU).map m)).trans ?_)
  cases m <;> rfl

/-- **Restriction as a functor**: on the cocones with their transformations the restriction of the
proofs is Mathlib's functor of precomposition with the inclusion of the discs. -/
theorem restrictOpenFunctor_comp_discFunctor :
    DiscCocone.restrictOpenFunctor hU ⋙ discFunctor k A E (o.restrict hU) =
      discFunctor k A E o ⋙ (Functor.whiskeringLeft _ _ E).obj
        (Paths.lift (discInclusion hU ⋙q Paths.of (LabelledDiscs A o))) := by
  have h : ∀ σ : DiscCoconeCat k A E o,
      (DiscCocone.restrictOpenFunctor hU ⋙ discFunctor k A E (o.restrict hU)).obj σ =
        (discFunctor k A E o ⋙ (Functor.whiskeringLeft _ _ E).obj
          (Paths.lift (discInclusion hU ⋙q Paths.of (LabelledDiscs A o)))).obj σ :=
    fun σ => discFunctor_restrictOpen hU σ.cocone
  refine CategoryTheory.Functor.ext h fun σ σ' f => ?_
  ext x
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Published2.Links.FactorizationHomology

end

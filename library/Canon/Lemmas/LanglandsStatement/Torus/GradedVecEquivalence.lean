/-
The Satake category of a torus as graded vector spaces.
-/
import Canon.LanglandsStatement.GradedVec
import Canon.Lemmas.CategoryTheory.GradedObjectReindex
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint
import Canon.Lemmas.LanglandsStatement.Torus.Stalks

/-!
# The Satake category of a torus and graded vector spaces

The stalks, reindexed along `λ ↦ t^λ`, form a monoidal equivalence of the Satake category of the
torus `Spec k[M]` with the finite-dimensional `(M →+ ℤ)`-graded vector spaces.  It takes the delta
module at `t^λ` to the character `λ` and de Rham cohomology to forgetting the grading.

## Main definitions

* `LanglandsStatement.TorusSatakeCat.toGradedVec`: the functor, with its monoidal structure.
* `LanglandsStatement.TorusSatakeCat.toGradedVecDeltaIso`: its value on a delta module.
* `LanglandsStatement.TorusSatakeCat.deRhamIso`: de Rham cohomology forgets the grading.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.ObjectProperty

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A C : Type*} [Category A] [MonoidalCategory A] [Category C] [MonoidalCategory C]
  (P : ObjectProperty C) [P.IsMonoidal] (F : A ⥤ C) [F.Monoidal] (h : ∀ X, P (F.obj X))

/-- A monoidal functor with values in a monoidal full subcategory is monoidal as a functor into
it. -/
@[implicit_reducible]
def liftMonoidal : (P.lift F h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (Functor.Monoidal.εIso F)
      μIso := fun X Y => P.isoMk (Functor.Monoidal.μIso F X Y)
      μIso_hom_natural_left := fun f X' => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.μ_natural_left F f X')
      μIso_hom_natural_right := fun X' f => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.μ_natural_right F X' f)
      associativity := fun X Y Z => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.associativity F X Y Z)
      left_unitality := fun X => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.left_unitality F X)
      right_unitality := fun X => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.right_unitality F X) }

end CategoryTheory.ObjectProperty

namespace LanglandsStatement

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

namespace TorusSatakeCat

/-- The stalks at the points `t^λ`, as a graded vector space. -/
def cocharacterStalks : TorusSatakeCat k M ⥤ GradedObject (M →+ ℤ) (ModuleCat.{u} k) :=
  stalks (k := k) (M := M) ⋙ GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M)

instance : (cocharacterStalks (k := k) (M := M)).Monoidal :=
  letI : (GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M) :
      GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k) ⥤
        GradedObject (M →+ ℤ) (ModuleCat.{u} k)).Monoidal :=
    GradedObject.reindexMonoidal (k := k) (I := M →+ ℤ) (J := TorusGrassmannianPoints k M)
      (cocharacterEquiv k M)
  inferInstanceAs
    (stalks (k := k) (M := M) ⋙
      GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M)).Monoidal

/-- The graded vector space of stalks has finite total dimension. -/
theorem isFiniteFamily_cocharacterStalks (X : TorusSatakeCat k M) :
    IsFiniteFamily ((cocharacterStalks (k := k) (M := M)).obj X) := by
  obtain ⟨h1, h2, -⟩ := ((familyEquivalence k M).inverse.obj X).property
  exact ⟨fun l => h1 (cocharacterEquiv k M l),
    (h2.preimage (f := fun l => cocharacterEquiv k M l)
      (cocharacterEquiv k M).injective.injOn).subset fun _ hl => hl⟩

/-- The functor to the finite-dimensional graded vector spaces. -/
def toGradedVec : TorusSatakeCat k M ⥤ FinGradedVec k (M →+ ℤ) :=
  (IsFiniteFamily (k := k) (Λ := M →+ ℤ)).lift cocharacterStalks isFiniteFamily_cocharacterStalks

instance : (toGradedVec (k := k) (M := M)).Monoidal :=
  ObjectProperty.liftMonoidal _ _ _

/-- The stalks at the points `t^λ` determine the morphisms. -/
instance isEquivalence_toGradedVec : (toGradedVec (k := k) (M := M)).IsEquivalence := by
  let e := cocharacterEquiv k M
  let E := GradedObject.comapEquiv (ModuleCat.{u} k) e.toEquiv.symm
  have hE : (GradedObject.comap (ModuleCat.{u} k) e).IsEquivalence :=
    inferInstanceAs E.functor.IsEquivalence
  have hfull : (cocharacterStalks (k := k) (M := M)).Full :=
    inferInstanceAs (stalks (k := k) (M := M) ⋙ GradedObject.comap (ModuleCat.{u} k) e).Full
  have hfaith : (cocharacterStalks (k := k) (M := M)).Faithful :=
    inferInstanceAs (stalks (k := k) (M := M) ⋙ GradedObject.comap (ModuleCat.{u} k) e).Faithful
  refine
    { full := inferInstanceAs ((IsFiniteFamily (k := k) (Λ := M →+ ℤ)).lift cocharacterStalks
        isFiniteFamily_cocharacterStalks).Full
      faithful := inferInstanceAs ((IsFiniteFamily (k := k) (Λ := M →+ ℤ)).lift cocharacterStalks
        isFiniteFamily_cocharacterStalks).Faithful
      essSurj := ⟨fun V => ?_⟩ }
  · let W : GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k) :=
      fun y => V.obj (e.symm y)
    have hW : IsTorusSatakeFamily W := (isTorusSatakeFamily_iff W).2
      ⟨fun y => V.property.1 (e.symm y),
        (V.property.2.preimage (f := fun y => e.symm y) e.symm.injective.injOn).subset
          fun _ hy => hy⟩
    rw [← essImage_stalks] at hW
    obtain ⟨X, ⟨i⟩⟩ := hW
    refine ⟨X, ⟨ObjectProperty.isoMk _ (GradedObject.isoMk _ _ fun l => ?_)⟩⟩
    exact (GradedObject.eval (e l)).mapIso i ≪≫ eqToIso (congrArg V.obj (e.symm_apply_apply l))

/-- The delta module at `t^λ` goes to the character `λ`. -/
def toGradedVecDeltaIso (l : M →+ ℤ) :
    (toGradedVec (k := k) (M := M)).obj (delta (cocharacterPoint k l)) ≅
      FinGradedVec.character l :=
  ObjectProperty.isoMk _ <| GradedObject.isoMk _ _ fun m =>
    (GradedObject.eval (cocharacterEquiv k M m)).mapIso (stalksDeltaIso (cocharacterPoint k l)) ≪≫
      if h : m = l then
        GradedObject.singleObjApplyIsoOfEq (cocharacterPoint k l) (𝟙_ (ModuleCat.{u} k))
            (cocharacterEquiv k M m) (congrArg (cocharacterPoint k) h) ≪≫
          (GradedObject.singleObjApplyIsoOfEq l (𝟙_ (ModuleCat.{u} k)) m h).symm
      else
        (GradedObject.isInitialSingleObjApply (cocharacterPoint k l) (𝟙_ (ModuleCat.{u} k))
            (cocharacterEquiv k M m) ((cocharacterPoint_bijective k).1.ne h)).uniqueUpToIso
          (GradedObject.isInitialSingleObjApply l (𝟙_ (ModuleCat.{u} k)) m h)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Reindexing the summands of a coproduct is natural. -/
theorem reindex_hom_naturality {I J : Type u} (ε : I ≃ J) {F G : J → ModuleCat.{u} k}
    (φ : ∀ j, F j ⟶ G j) :
    (Sigma.reindex ε F).hom ≫ Limits.Sigma.map φ =
      Limits.Sigma.map (f := F ∘ ε) (g := G ∘ ε) (fun i => φ (ε i)) ≫ (Sigma.reindex ε G).hom :=
  Sigma.hom_ext _ _ fun i => by simp

/-- De Rham cohomology is the graded vector space with the grading forgotten. -/
def deRhamIso : deRhamCohomology (k := k) (M := M) ≅
    toGradedVec (k := k) (M := M) ⋙ FinGradedVec.forgetGrading :=
  NatIso.ofComponents
    (fun X => (Sigma.reindex (cocharacterEquiv k M).toEquiv
      ((stalks (k := k) (M := M)).obj X : TorusGrassmannianPoints k M → ModuleCat.{u} k)).symm)
    fun {X Y} f => by
      refine (Iso.eq_inv_comp _).2 ?_
      refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
      exact reindex_hom_naturality (cocharacterEquiv k M).toEquiv
        fun y => (stalks (k := k) (M := M)).map f y

end TorusSatakeCat

end LanglandsStatement

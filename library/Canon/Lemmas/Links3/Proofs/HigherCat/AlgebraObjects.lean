import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveFamily
import Canon.HigherCat.MoritaObject.Proofs.SegalClause
import Canon.Lemmas.HigherCat.AlgUpleUnique
import Canon.Lemmas.Links3.Proofs.HigherCat.MoritaSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Objects

/-!
# Algebras as objects of the Morita category

Some proofs write an `E_n`-monoidal quasicategory as a diagram of quasicategories on `(Δᵒᵖ)ⁿ`, an
algebra of it as a section, and regard this algebra as a family of bimodules over `([0], …, [0])`.
A cell of the space of composite algebras with this family is the algebra as an object of the
official Morita category.

## Main results

* `Published3.Links.AlgebraObjects.isAlgebraObject_iff_exists_toBimoduleFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace Published3.Links.AlgebraObjects

open CartesianMonoidalCategory (fst snd lift)
open HigherCat HigherCat.Bridge InfinityCat NUpleSimplicialSpace
open Canon (MultiSimplex EnAlgebra BimoduleFamily relativeNerve moritaSpace)
open Canon.RelativeNerve (sectionEquiv uliftMap_sectionEquiv)

variable {n : ℕ}

/-- The chains of multi-simplices in the two universes. -/
def chainIso (n : ℕ) : NDelta.{u} n ≅ SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex n)ᵒᵖ) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x ⋙ (downFunctor.{u} n).op⟩
      invFun := fun y => y.down ⋙ (DeltaN.lift.{u} n).op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

variable {G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The map to the relative nerve given by an algebra. -/
def algebraMap (A : EnAlgebra G) : NDelta.{u} n ⟶ relativeNerve G :=
  (chainIso n).hom ≫ (sectionEquiv A.1).1

/-- The point of the official uple space of maps given by a family. -/
noncomputable def familyPoint {v : MultiSimplex (n + 1)} (t : BimoduleFamily G v) :
    (((algAmbient n).obj (relativeNerve G)).obj (op v)) _⦋0⦌ :=
  sectionSimplex (F := G) (I := (initFunctor n).obj v) (b := v (Fin.last n)) (q := ⦋0⦌)
    (t.toSection.pullback (Canon.toMoritaDomain v ⦋0⦌))

/-- A family is determined by its point. -/
theorem familyPoint_injective {v : MultiSimplex (n + 1)} :
    Function.Injective (familyPoint : BimoduleFamily G v → _) := fun s t h => by
  have h' := congrArg (fun t : Canon.NerveSection _ G => t.pullback (Canon.ofMoritaDomain v ⦋0⦌))
    (sectionSimplex_injective h)
  obtain ⟨s, _⟩ := s
  obtain ⟨t, _⟩ := t
  obtain rfl : s = t := h'
  rfl

/-- The point of an algebra over `([0], …, [0])` is its official object. -/
theorem familyPoint_toBimoduleFamily (A : EnAlgebra G) :
    familyPoint A.toBimoduleFamily = algObj (algebraMap A) := by
  let f := NDelta.overProj.{u} (zeroIndex n) ≫ algebraMap A
  have h : sectionMap (F := G) (I := (initFunctor n).obj (zeroIndex (n + 1))) (b := ⦋0⦌) (q := ⦋0⦌)
      (A.toBimoduleFamily.toSection.pullback (Canon.toMoritaDomain _ _)) = fst _ _ ≫ f :=
    (congrArg ((paramChainIso (zeroIndex n) ⦋0⦌ ⦋0⦌).hom ≫ ·) (uliftMap_sectionEquiv A.1
      (Canon.toMoritaDomain (zeroIndex (n + 1) : MultiSimplex (n + 1)) ⦋0⦌ ≫
        Canon.moritaProjection _ _)).symm).trans rfl
  refine (congrArg (fun y => SSet.yonedaEquiv (MonoidalClosed.curry (MonoidalClosed.curry y)))
    h).trans ?_
  refine Eq.trans (congrArg (fun y => SSet.yonedaEquiv (MonoidalClosed.curry y))
    ((const_homVertexEquiv f).symm.trans (SSet.comp_const (fst _ _) _).symm)) ?_
  exact (congrArg SSet.yonedaEquiv (const_homVertexEquiv _).symm).trans (SSet.yonedaEquiv_const _)

variable (E : Canon.EnMonoidalQuasicategory.{u} n)

/-- The embedding of the space of composite algebras into the official uple space of maps. -/
noncomputable def toMaps : (E.moritaUple : NUpleSimplicialSpace.{u} (n + 1)) ⟶
    (algAmbient n).obj (relativeNerve E.diagram) :=
  (moritaSpaceIncl ((Functor.const (Discrete PUnit.{1})).obj E.diagram)).app ⟨⟨⟩⟩

/-- If relative tensor products are good, the space of composite algebras is embedded as the
official one. -/
theorem isAlgEmbedding_toMaps (hE : Canon.HasGoodEnRelativeTensorProducts E) :
    IsAlgEmbedding (diagramBase E.diagram) (toMaps E) := fun K => by
  have h := mono_and_range_moritaSpaceIncl ((Functor.const (Discrete PUnit.{1})).obj E.diagram)
    (fun _ => E.isQuasicategory) (fun _ _ _ _ hs => hs) ⟨⟨⟩⟩ (op K)
  exact ⟨h.1, h.2.trans ((MoritaSpace.predIncl_range_congr
    (fun I M hM => (MoritaSpace.isComposite_iff E hE I M hM).symm) K).trans (range_predIncl_eq K))⟩

/-- The family of a cell of the space of composite algebras. -/
abbrev family {v : MultiSimplex (n + 1)} (x : (E.moritaUple.obj (op v)) _⦋0⦌) :
    BimoduleFamily E.diagram v :=
  BimoduleFamily.ofCell (F := (Functor.const (Discrete PUnit.{1})).obj E.diagram) x

variable {E}

/-- The embedding sends an object to the official object of an algebra exactly when its family is
that of the algebra. -/
theorem objMap_toMaps_eq_algObj_iff (A : EnAlgebra E.diagram)
    (x : NUpleSimplicialSpace.Obj (E.moritaUple : NUpleSimplicialSpace.{u} (n + 1))) :
    objMap (toMaps E) x = algObj (algebraMap A) ↔ family E x = A.toBimoduleFamily := by
  rw [← familyPoint_toBimoduleFamily]
  exact familyPoint_injective.eq_iff (a := family E x)

/-- **Algebras as objects.** If relative tensor products are good, an algebra gives an object of the
official Morita category exactly when this object comes, by a completion, from an object of the
space of composite algebras whose family of bimodules is the algebra over `([0], …, [0])`. -/
theorem isAlgebraObject_iff_exists_toBimoduleFamily
    (hE : Canon.HasGoodEnRelativeTensorProducts E) (A : EnAlgebra E.diagram)
    {X : NUpleSimplicialSpace.{u} (n + 1)} {x : X.Obj} :
    IsAlgebraObject (diagramBase E.diagram) X (algebraMap A) x ↔
      ∃ (i : (underlyingSegal (n + 1)).obj E.moritaUple ⟶ X)
        (y : NUpleSimplicialSpace.Obj ((underlyingSegal (n + 1)).obj E.moritaUple)),
        IsCompletion i ∧ objMap i y = x ∧
          family E (objMap ((underlyingSegalCounit (n + 1)).app E.moritaUple) y) =
            A.toBimoduleFamily := by
  let U := underlyingSegal.{u} (n + 1)
  have hι := isAlgEmbedding_toMaps E hE
  rw [FurtherTheory.isAlgebraObject_iff]
  constructor
  · rintro ⟨-, -, Y, i, ι, y, hY, hi, rfl, hy⟩
    obtain ⟨e, rfl⟩ := hY.exists_iso_comp_eq hι
    refine ⟨U.map e.inv ≫ i, objMap (U.map e.hom) y, hi.levelwise_comp
      (fun K => (hi.1.of_iso (U.mapIso e)).kanComplex_level K) (fun K => hi.1.kanComplex_level K)
      fun K => isWeakEquivalence_of_isIso _, ?_, (objMap_toMaps_eq_algObj_iff A _).1 ?_⟩
    · have h : U.map e.hom ≫ U.map e.inv ≫ i = i := by
        rw [← Category.assoc, ← U.map_comp, e.hom_inv_id, U.map_id, Category.id_comp]
      exact congrArg (fun t => objMap t y) h
    · have h : U.map e.hom ≫ (underlyingSegalCounit (n + 1)).app E.moritaUple ≫ toMaps E =
          (underlyingSegalCounit (n + 1)).app Y ≫ e.hom ≫ toMaps E := by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) ((underlyingSegalCounit (n + 1)).naturality e.hom)
      exact (congrArg (fun t => objMap t y) h).trans hy
  · rintro ⟨i, y, hi, rfl, hy⟩
    exact ⟨isDeltaMonoidal_diagramBase E,
      fun k _ _ hr => (hasGoodRelativeTensorProducts_iff_hasBarColimits E k hr).2 (hE k), _, i,
      toMaps E, y, hι, hi, rfl, (objMap_toMaps_eq_algObj_iff A _).2 hy⟩

end Published3.Links.AlgebraObjects

import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.PrLTensor.TrivialAlgebra
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionRegular
import Canon.Lemmas.InfinityCat.SectionEdges

/-!
# The map from the truth values to the trivial algebra

The functors to a point commute with all operations, so they are a map from the algebra of truth
values to the trivial algebra among presentable infinity-categories.

## Main results

* `FurtherTheory.nonempty_toTrivialAlgebra`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

noncomputable section

namespace FurtherTheory

/-- The functors to a point, as a transformation of families. -/
def conjunctionToTrivial : Conjunction.functor.{w, u} ⟶ TrivialAlgebra.functor.{w, u} where
  app n := PrLTensor.familyHom (fun _ => Conjunction.truth) (fun _ => TrivialAlgebra.point) some
    (fun _ => ZeroCategory.isTerminalPoint.from _)
    fun _ _ _ => ZeroCategory.preservesSmallColimits _
  naturality m n f := by
    refine Subtype.ext (CatFamily.mapObj_ext (funext fun i => ?_) fun k c g z => ?_)
    · exact Option.bind_fun_some _
    · exact SSet.yonedaEquiv.symm.injective (ZeroCategory.isTerminalPoint.hom_ext _ _)

/-- The functors to a point, as a functor out of the interval. -/
def conjunctionToTrivialInterval :
    Fin 2 × FinPtd.{u + 1} ⥤ PresentableFamily.subcategory.{w, u}.Obj :=
  Functor.uncurry.obj (ComposableArrows.mk₁ conjunctionToTrivial)

/-- It lies over pointed finite sets. -/
theorem conjunctionToTrivialInterval_index :
    conjunctionToTrivialInterval.{w, u} ⋙ Conjunction.index = CategoryTheory.Prod.snd _ _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · obtain ⟨a, n⟩ := x
    fin_cases a <;> rfl
  · obtain ⟨a, n⟩ := x
    obtain ⟨b, m⟩ := y
    obtain ⟨g, f⟩ := f
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd (leOfHom g) (show ¬ ((1 : Fin 2) ≤ 0) by decide)
      | exact funext fun i => (Option.bind_fun_some _).symm

/-- The transformation of the sections of the two algebras. -/
def conjunctionToTrivialHomotopy : NFin.{u + 1} ⊗ Δ[1] ⟶ PrLTensor.{w, u} :=
  ({ app := fun d => ↾fun x =>
        Functor.prod' ((stdSimplex.objEquiv x.2).toOrderHom.monotone.functor)
          (x.1 : (nerve FinPtd.{u + 1}).obj d) ⋙ conjunctionToTrivialInterval
     naturality := fun _ _ _ => rfl } :
    NFin.{u + 1} ⊗ Δ[1] ⟶ nerve PresentableFamily.subcategory.{w, u}.Obj) ≫
      CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj

theorem conjunctionToTrivialHomotopy_proj :
    conjunctionToTrivialHomotopy.{w, u} ≫ PrLTensor.proj = fst _ _ ≫ 𝟙 _ := by
  ext d x
  refine (Conjunction.proj_app d _).trans ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans ?_
  exact congrArg (Functor.prod' ((stdSimplex.objEquiv x.2).toOrderHom.monotone.functor)
    (x.1 : (nerve FinPtd.{u + 1}).obj d) ⋙ ·) conjunctionToTrivialInterval_index

/-- It starts at the algebra of truth values. -/
theorem ι₀_conjunctionToTrivialHomotopy :
    ι₀ ≫ conjunctionToTrivialHomotopy.{w, u} = Conjunction.sectionMap := by
  ext d x
  refine congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app d) ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j f => ?_)
  refine (Category.id_comp _).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- It ends at the trivial algebra. -/
theorem ι₁_conjunctionToTrivialHomotopy :
    ι₁ ≫ conjunctionToTrivialHomotopy.{w, u} = TrivialAlgebra.sectionMap := by
  ext d x
  refine congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app d) ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j f => ?_)
  refine (Category.id_comp _).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- There is a map from the algebra of truth values to the trivial algebra. -/
theorem nonempty_toTrivialAlgebra :
    Nonempty (Edge Conjunction.algebra.{w, u} TrivialAlgebra.algebra.{w, u}) := by
  refine ⟨(exists_sectionEdge (π := PrLTensor.proj.{w, u}) (m := 𝟙 NFin.{u + 1})
    (P := IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u}) (x := Conjunction.algebra)
    (y := TrivialAlgebra.algebra) conjunctionToTrivialHomotopy
    conjunctionToTrivialHomotopy_proj ?_ ?_).choose⟩
  · exact ι₀_conjunctionToTrivialHomotopy.trans (Equiv.symm_apply_apply _ _).symm
  · exact ι₁_conjunctionToTrivialHomotopy.trans (Equiv.symm_apply_apply _ _).symm

end FurtherTheory

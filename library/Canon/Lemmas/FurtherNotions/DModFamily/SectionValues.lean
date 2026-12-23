import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal

/-!
# Values of families of modules that respect base change

The families of modules over the dg algebras of a diagram `f`, compatible with base change, form a
symmetric monoidal infinity-category.  The value at one point of the diagram is a symmetric
monoidal functor to the modules over its algebra, and an equivalence when the point is initial.

## Main results

* `FurtherNotions.DModFamily.isSymmetricMonoidal_sections`
* `FurtherNotions.DModFamily.exists_value`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry

namespace FurtherNotions.DModFamily

variable {k : Type u} [CommRing k] [Algebra ℚ k] {P : SSet.{u + 1}} (f : P ⟶ DGAlgebra k)

/-- The families of modules over a diagram of dg algebras form a symmetric monoidal
infinity-category. -/
theorem isSymmetricMonoidal_sections :
    IsSymmetricMonoidal (coCartesianSectionsProj (moduleFamilyProj k) (f ▷ NFin.{u + 1})) :=
  have := quasicategory_dgAlgebra k
  (isCoCartesianFamily_moduleFamilyProj k).isSymmetricMonoidal_sections f

/-- The module of a family at a point of the diagram is a symmetric monoidal functor of the family,
and an equivalence when the point is initial. -/
theorem exists_value (z : P _⦋0⦌) :
    ∃ ev : (coCartesianSections (moduleFamilyProj k) (f ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
        Mod (f.app _ z),
      ev ≫ (Mod (f.app _ z)).ι = coCartesianSectionsEval (moduleFamilyProj k) _ z ∧
        IsSymMonFunctor (coCartesianSectionsProj (moduleFamilyProj k) (f ▷ NFin.{u + 1}))
          (modProj (f.app _ z)) ev ∧
        (IsStronglyInitial z → IsEquivalence ev) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have sq := Prestack.isPullback_mod (f.app _ z)
  have hg : lift (SSet.const z) (𝟙 NFin.{u + 1}) ≫ f ▷ NFin.{u + 1} =
      lift (SSet.const (f.app _ z)) (𝟙 _) := by
    rw [lift_whiskerRight, SSet.const_comp]
  have hc : coCartesianSectionsEval (moduleFamilyProj k) (f ▷ NFin.{u + 1}) z ≫
      moduleFamilyProj k = coCartesianSectionsProj (moduleFamilyProj k) (f ▷ NFin.{u + 1}) ≫
        lift (SSet.const (f.app _ z)) (𝟙 _) := by
    rw [coCartesianSectionsEval_comp, ← hg, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  let ev := sq.lift _ _ hc
  refine ⟨ev, sq.lift_fst _ _ hc, ⟨sq.lift_snd _ _ hc, fun e he => ?_⟩, fun hz => ?_⟩
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    have h := (hq.1.isCoCartesianEdge_familiesProj_iff (g := f ▷ _) e).1 he z
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr h
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ hc) _) e).trans ?_
    exact congrArg (fun y => (familiesMap (moduleFamilyProj k) _).app _ (y, e))
      (const_app_one (A := (coCartesianSections (moduleFamilyProj k) (f ▷ NFin.{u + 1}) :
        SSet.{u + 1})) z e)
  · have := hq.1.1
    have : InnerFibration (modProj (f.app _ z)) :=
      ⟨MorphismProperty.of_isPullback (P := innerFibrations) sq (mem_innerFibrations _)⟩
    have : Quasicategory (Mod (f.app _ z) : SSet.{u + 1}) :=
      SSet.quasicategory_of_innerFibration (modProj _)
    obtain ⟨e, _, he, h⟩ :=
      hq.1.exists_evaluation_trivialFibration_of_isStronglyInitial hz (hg ▸ sq)
    obtain rfl : ev = e :=
      (cancel_mono (Mod (f.app _ z)).ι).1 ((sq.lift_fst _ _ hc).trans he.symm)
    have := SSet.quasicategory_of_trivialFibrations h
    exact isEquivalence_of_trivialFibration _ fun n => h _ (.infer_property _)

end FurtherNotions.DModFamily

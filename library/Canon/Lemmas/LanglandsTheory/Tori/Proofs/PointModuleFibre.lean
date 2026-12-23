import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration

/-!
# The family of complexes is an inner fibration

The space of every operation in the family of complexes is a point, so its points over the dg
algebras are the pairs of an operation and an algebra, and the family is an inner fibration over
the operators.

## Main results

* `LanglandsTheory.innerFibration_pointFamily_proj`
* `LanglandsTheory.quasicategory_fibre_pointFamily`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry LanglandsStatement LanglandsSpectral AlgebraicGeometry

namespace LanglandsTheory

variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
/-- The points over the dg algebras of the space of every operation are the operation and the
algebra, so they form a left fibration over operations and algebras. -/
theorem leftFibrations_pointSpaces :
    SSet.leftFibrations (lift
      (pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _)
      (pullback.snd (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k))) := by
  let Q : SSet.{u + 1} := nerve HeckeOperation.{u}
  have : IsIso (lift
      (pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _)
      (pullback.snd (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k))) := by
    refine ⟨pullback.lift (Q ◁ toAnimated k) (snd Q (DGAlgebra k)) (whiskerLeft_snd Q _), ?_, ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.id_comp]
        erw [pullback.lift_fst]
        rw [lift_whiskerLeft]
        refine CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst]) ?_
        rw [lift_snd]
        exact pullback.condition.symm
      · rw [Category.assoc, Category.id_comp]
        erw [pullback.lift_snd, lift_snd]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.id_comp, lift_fst, ← Category.assoc]
        erw [pullback.lift_fst, whiskerLeft_fst]
      · rw [Category.assoc, Category.id_comp, lift_snd]
        erw [pullback.lift_snd]
  exact MorphismProperty.of_isIso SSet.leftHornInclusions.{u + 1}.rlp _

/-- **The family of complexes over the operations of Hecke actions is an inner fibration.** -/
theorem innerFibration_pointFamily_proj :
    SSet.InnerFibration (pointFamily.proj k) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact innerFibration_proj_of_leftFibration _ _ (leftFibrations_pointSpaces k) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm)

/-- The complexes over the module without labels form an infinity-category. -/
theorem quasicategory_fibre_pointFamily :
    SSet.Quasicategory (fibre (pointFamily.proj k) moduleVertex : SSet.{u + 1}) := by
  have := innerFibration_pointFamily_proj k
  exact quasicategory_fibre _ _

end LanglandsTheory

end

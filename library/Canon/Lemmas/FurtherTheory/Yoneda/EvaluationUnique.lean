import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.FurtherTheory.Yoneda.ExtensionUnique
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve

/-!
# Evaluation at the identities is unique

Two evaluations at the identities for the same map and the same identification are naturally
equivalent over the base, as maps out of the maps from representable presheaves to a left
fibration are determined by their restrictions to the arrows.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Theorem 5.8.13.
See more: Adámek, Herrlich, Strecker, Abstract and Concrete Categories, 6.18.

## Main result

* `FurtherTheory.areNaturallyEquivalentOver_of_isYonedaEvaluation`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet

namespace FurtherTheory

/-- The classified fibration of evaluation is a left fibration. -/
theorem leftFibrations_proj_evaluation (C : SSet.{w + 1}) :
    SSet.leftFibrations (InfinityFoundations.classifiedFibration.proj
      (InfinityFoundations.evaluation.{w} C)) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  exact MorphismProperty.pullback_fst (P := leftHornInclusions.{w + 1}.rlp) _ _
    (InfinityCat.altSlice.leftFibrations_forget _)

/-- Evaluations at the identities for the same data are naturally equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_isYonedaEvaluation {C : SSet.{w + 1}} [Quasicategory C]
    (j : C ⟶ presheaves.{w} C)
    {χ : edgewiseSubdivision.obj C ⟶
      InfinityFoundations.classifiedFibration (InfinityFoundations.adjointFunctor j)}
    {φ φ' : InfinityFoundations.mapsFromRepresentables j ⟶
      InfinityFoundations.classifiedFibration (InfinityFoundations.evaluation C)}
    (hφ : InfinityFoundations.IsYonedaEvaluation j χ φ)
    (hφ' : InfinityFoundations.IsYonedaEvaluation j χ φ') :
    InfinityCat.AreNaturallyEquivalentOver
      (InfinityFoundations.classifiedFibration.proj (InfinityFoundations.evaluation C)) φ φ' := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (presheaves.{w} C) := inferInstance
  have hq := leftFibrations_proj_evaluation C
  have hcc := hq.isCoCartesianFibration
  exact TwistedArrowUnique.areNaturallyEquivalentOver_of_ofArrows (j := j)
    (h := by rw [InfinityFoundations.edgewiseSubdivision_map_twistedDiagonal, Category.assoc,
      tensorHom_def']) hq hφ.1 hφ'.1
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hcc hφ.2
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hcc hφ'.2))

end FurtherTheory

import Canon.Lemmas.FurtherTheory.Yoneda.EvaluationUnique
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.TwistedArrow.Extension

/-!
# Evaluations at the identities exist

A map over the base from the twisted arrows to the classified fibration of the adjoint functor
extends along the arrows of the category to the maps out of representable presheaves.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Theorem 5.8.13.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, Definition 7.29;
Lurie, Kerodon, Definition 8.2.0.1.

## Main result

* `FurtherTheory.exists_isYonedaEvaluation_of_over`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace FurtherTheory

open InfinityFoundations

/-- A map over the base from the twisted arrows extends to an evaluation at the identities. -/
theorem exists_isYonedaEvaluation_of_over {C : SSet.{w + 1}} [Quasicategory C]
    (j : C ⟶ presheaves.{w} C)
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    (hχ : χ ≫ classifiedFibration.proj (adjointFunctor j) = twistedDiagonal C) :
    ∃ φ, IsYonedaEvaluation j χ φ := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  let q := classifiedFibration.proj (evaluation C)
  have hq := leftFibrations_proj_evaluation.{w} C
  let p := mapsFromRepresentables.proj j
  let r : mapsFromRepresentables j ⟶ edgewiseSubdivision.obj (presheaves.{w} C) :=
    pullback.fst _ _
  have hrp : r ≫ twistedDiagonal (presheaves.{w} C) = p ≫ (opFunctor.map j ▷ presheaves.{w} C) :=
    pullback.condition
  have hgp : mapsFromRepresentables.ofArrows j ≫ p = twistedDiagonal C ≫ (C.op ◁ j) :=
    pullback.lift_snd _ _ _
  have he : (χ ≫ classifiedFibration.baseChange (C.op ◁ j) (evaluation C)) ≫ q =
      twistedDiagonal C ≫ (C.op ◁ j) :=
    (Category.assoc χ _ _).trans ((congrArg (χ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hχ)))
  obtain ⟨φ, hφ, H, H₀, H₁, hH⟩ := TwistedArrow.exists_extension_along hq _ he r (p ≫ fst _ _)
    (by rw [reassoc_of% hrp, whiskerRight_fst, Category.assoc])
    (mapsFromRepresentables.ofArrows j) (pullback.lift_fst _ _ _)
    (by rw [reassoc_of% hgp, whiskerLeft_fst])
  have hp : lift (p ≫ fst _ _) (r ≫ twistedDiagonal (presheaves.{w} C) ≫ snd _ _) = p := by
    refine CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) ?_
    rw [lift_snd, reassoc_of% hrp, whiskerRight_snd]
  rw [hp] at hφ
  have hFG : (mapsFromRepresentables.ofArrows j ≫ φ) ≫ q =
      (χ ≫ classifiedFibration.baseChange (C.op ◁ j) (evaluation C)) ≫ q := by
    rw [Category.assoc, hφ, hgp, he]
  have := hq.innerFibration
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ presheaves.{w} C) := InfinityCat.quasicategory_tensorObj _ _
  have : Quasicategory (classifiedFibration (evaluation C)) := quasicategory_of_innerFibration q
  refine ⟨φ, hφ, InfinityCat.areNaturallyEquivalentOver_of_transformation H H₀ H₁
    (by rw [hH, hFG]) fun k => (InfinityCat.isInvertibleEdge_iff_edge _).2
      (hq.isInvertibleEdge_of_map ?_)⟩
  change SSet.IsInvertibleEdge _ (q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, InfinityCat.component_fst_comp]
  exact (InfinityCat.isInvertibleEdge_iff_edge (Edge.id _)).1 (InfinityCat.isInvertibleEdge_id _)

end FurtherTheory

import Canon.Lemmas.FurtherTheory.ExteriorProduct.OneObjectBase

/-!
# Exterior products over the one-object category are determined by their values

Over the one-object category the bar construction `B ×_A C` is a localization of `B × C`, its fibre
over `[0]`.  So a map out of it that inverts the coCartesian edges is determined, up to natural
equivalence, by its values `(b, c) ↦ P (b, c)` there.

## Main results

* `FurtherTheory.ExteriorProduct.isExteriorProduct_of_fibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory.ExteriorProduct

variable {A B C E : SSet.{u}} {qA : A ⟶ NDelta.{u} 1} [IsIso qA] {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- Over the one-object category a map that inverts the coCartesian edges of the bar construction is
an exterior product as soon as it has the values of one. -/
theorem isExteriorProduct_of_fibre (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC)
    (hqE : IsDeltaMonoidal 1 qE)
    {P P' : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC qA P)
    (hP' : ∀ e, IsCoCartesianEdge (barToBase qA (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) e → IsInvertibleEdge (Edge.mk' (P'.app _ e)))
    (h : AreNaturallyEquivalent ((fibre (barToBase qA (rightModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
      ((fibre (barToBase qA _ _) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P')) :
    IsExteriorProduct qB qC qE f g hB hC qA P' := by
  have hp := isDeltaMonoidal_of_isIso qA
  have := hqE.isCoCartesianFibration.1
  have := quasicategory_fibre qE (NDelta.corolla 1)
  obtain ⟨hq, hs⟩ := PointBar.exists_isEquivalence_firstVertex
    (exists_isEquivalence_rightModuleOfFunctor hp hqB hP.1).1
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqC hP.2.1)
  obtain ⟨μ, hμ, hιμ⟩ := PointBar.exists_localization_fibre hq hs
  exact (isExteriorProduct_iff hqE hP).2 ((areNaturallyEquivalent_of_section hμ hιμ fun e he =>
    isInvertibleEdge_app hqE hp.isCoCartesianFibration hqB.isCoCartesianFibration
      hqC.isCoCartesianFibration hP he).symm.trans
        ((h.comp_left μ).trans (areNaturallyEquivalent_of_section hμ hιμ hP')))

end FurtherTheory.ExteriorProduct

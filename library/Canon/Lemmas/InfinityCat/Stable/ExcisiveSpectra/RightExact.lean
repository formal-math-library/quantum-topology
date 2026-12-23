import Canon.Lemmas.ComplementaryLemmas.StableBridge.Cubes
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.PullbackDiagrams
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.StableValue

/-!
# Reduced excisive functors to stable ∞-categories are right exact

Let `J` be an `∞`-category with an initial object and pushouts.  A functor from `J` is reduced and
excisive when it carries initial objects to terminal objects and pushout squares to pullback
squares.  If its target is stable, then these are zero objects and pushout squares, so it preserves
finite colimits.

See more: Lurie, *Higher algebra*, Definition 1.4.2.1 and Proposition 1.4.2.13.

## Main results

* `InfinityCat.image_isStronglyCocartesianCube`: the squares of strongly cocartesian cubes.
* `InfinityCat.excZero_eq_rightExactFunctors`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {J D : SSet.{u}} [Quasicategory J]

/-- The squares of strongly cocartesian cubes of dimension two are the **pushout squares**. -/
theorem image_isStronglyCocartesianCube :
    (squareCube ≫ ·) '' {q | IsStronglyCocartesianCube (X := J) q} =
      {z | IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)} := by
  refine Set.ext fun z => ⟨?_, fun hz => ⟨ComplementaryLemmas.cubeSquare ≫ z, ?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    exact (ComplementaryLemmas.isStronglyCocartesianCube_iff_isPushoutSquare q).1 hq
  · refine (ComplementaryLemmas.isStronglyCocartesianCube_iff_isPushoutSquare _).2 ?_
    rwa [← Category.assoc, ComplementaryLemmas.squareCube_cubeSquare, Category.id_comp]
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z)
      ComplementaryLemmas.squareCube_cubeSquare)).trans (Category.id_comp z)

/-- **Reduced excisive functors to a stable `∞`-category** are the right exact ones. -/
theorem excZero_eq_rightExactFunctors (h₀ : ∃ c, IsHomInitial J c)
    (hJ : HasColimitsOfShape (squareSpan.{u} : SSet.{u}) J) (hD : IsStableCategory D) :
    excZero J D = rightExactFunctors J D := by
  have := hD.quasicategory
  rw [excZero_eq_pullbackDiagrams, image_isStronglyCocartesianCube]
  refine congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun F => ?_)
  change ((∀ t ∈ _, _) ∧ ∀ q ∈ _, _) ↔ SSet.IsRightExact (homOfVertex F)
  simp only [Set.mem_ofPred_eq, evalAt_app_eq_homOfVertex_app,
    isPullbackSquare_iff_isPushoutSquare_of_stable hD]
  refine ⟨fun h => ?_, fun h => ⟨fun c hc => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨c, hc⟩ := h₀
    exact isRightExact_of_map_pushoutSquares _ (isStronglyInitial_of_isHomInitial hc)
      (isStronglyInitial_of_isHomInitial
        (InfinityFoundations.isZeroVertex_of_isHomTerminal hD (h.1 c hc)).1) hJ h.2
  · exact (isZeroVertex_of_isStronglyInitial hD.exists_zero
      (isStronglyInitial_app_of_isRightExact h (isStronglyInitial_of_isHomInitial hc))).2
  · rw [isPushoutSquare_iff_squareSpan] at hz ⊢
    have := (isRightExact_iff_isColimitCocone _).1 h _ _ _ hz
    simp only [Category.assoc] at this
    exact this

end InfinityCat

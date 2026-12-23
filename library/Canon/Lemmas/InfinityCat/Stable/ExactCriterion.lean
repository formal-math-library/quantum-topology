import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Exact functors of stable ∞-categories

A map of stable ∞-categories is right exact as soon as it carries zero objects to initial objects
and pullback squares to pullback squares, these being the pushout squares; and it then does so
(Lurie, *Higher algebra*, Proposition 1.1.4.1).

## Main results

* `InfinityCat.isRightExact_of_map_pullbackSquares`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- **A map of stable ∞-categories that keeps zero objects and pullback squares is right exact.** -/
theorem isRightExact_of_map_pullbackSquares {X Y : SSet.{u}} (hX : IsStableCategory X)
    (hY : IsStableCategory Y) (F : X ⟶ Y)
    (hzero : ∀ z, IsZeroVertex X z → IsStronglyInitial (F.app _ z))
    (hF : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (w ≫ F))
          ((unitSquareTriangle 1 0).map (w ≫ F))) :
    SSet.IsRightExact F := by
  have := hX.quasicategory
  have := hY.quasicategory
  obtain ⟨z, hz⟩ := hX.exists_zero
  exact isRightExact_of_map_pushoutSquares F (isStronglyInitial_of_isHomInitial hz.1) (hzero z hz)
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hX) _)
    fun w hw => (isPullbackSquare_iff_isPushoutSquare_of_stable hY _).1
      (hF w ((isPullbackSquare_iff_isPushoutSquare_of_stable hX w).2 hw))

end InfinityCat

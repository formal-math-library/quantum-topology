/-
A sphere with `N - 1` dots in the maps of link cobordisms.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam
import Canon.Lemmas.FurtherNotions.RoundMaps

/-!
# Spheres with `N - 1` dots

The flat map of the death of a circle undoes the birth with `N - 1` dots up to sign.  As an event
the death has minus this map, so in the maps of link cobordisms a sphere with `N - 1` dots is `1`.

## Main results

* `FoamCat.RoundCircle.exists_isFlatMap_sphere_eq_id`
-/

open GlFoam Knot

namespace FoamCat.RoundCircle

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **A sphere with `N - 1` dots is `1`** in the maps of link cobordisms: the death of a circle
has as event minus its flat map `F`, and this undoes the birth `G` with `N - 1` dots. -/
theorem exists_isFlatMap_sphere_eq_id {N : ℕ} (hN : 0 < N) (k : Type) [CommRing k] :
    ∃ (T : LocalTerm N) (F : GradedChainMap N target.diagram source.diagram (1 - (N : ℤ)))
      (G : GradedChainMap N source.diagram target.diagram ((N : ℤ) - 1)),
      IsFlatMap (roundDisc 0 7) T F ∧
      IsFlatEvent N k target source cap.reverse (-F.homologyMap k) ∧
      (∀ r s (hE : IsEmpty (Fin (source.diagram.resolution r).numEdges))
        (hΓ : IsDiamondWeb (target.diagram.resolution s)), G.component r s =
          StateSpace.foamMap N ℤ
            (FoamBetween.polygonStep (hΓ.isPolygonStep hE) (dotPower (N - 1)))) ∧
      (-F.homologyMap k).comp (G.homologyMap k) = LinearMap.id := by
  obtain ⟨T, F, G, hF, hT, hG, h⟩ := FurtherNotions.RoundMaps.exists_death_dots hN
    (D := source.diagram) (D' := target.diagram) rfl rfl
  refine ⟨T, F, G, hF, isFlatEvent_death T F hF hT, hG, ?_⟩
  rw [LinearMap.neg_comp, h, neg_neg]

end FoamCat.RoundCircle

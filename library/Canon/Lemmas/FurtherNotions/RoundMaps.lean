/-
The maps of the round birth and the round death, and the value of a dotted sphere.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.DeathFoam

/-!
# The value of a dotted sphere

The map of the death of a circle after that of a disc with `N - 1` dots is minus the identity on
homology, as the evaluation of foams gives a sphere with `N - 1` dots the value `-1`.  For `N = 1`
the disc is that of the birth.

## Main results

* `FurtherNotions.RoundMaps.exists_death_dots`
* `FurtherNotions.RoundMaps.exists_birth_death_one`
-/

open GlFoam
open FoamCat FoamCat.RoundCircle

namespace FurtherNotions.RoundMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **A disc with `N - 1` dots and the death.** -/
theorem exists_death_dots {N : ℕ} (hN : 0 < N) {D D' : DrawnDiagram}
    (hD : D = Witness.emptyDiagram) (hD' : D' = DrawnCurves.diamond true 1 one_pos) :
    ∃ (T : LocalTerm N) (F : GradedChainMap N D' D (1 - (N : ℤ)))
      (G : GradedChainMap N D D' ((N : ℤ) - 1)),
      IsFlatMap (roundDisc 0 7) T F ∧
      T.support = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)} ∧
      (∀ r s (hE : IsEmpty (Fin (D.resolution r).numEdges)) (hΓ : IsDiamondWeb (D'.resolution s)),
        G.component r s = StateSpace.foamMap N ℤ (FoamBetween.polygonStep (hΓ.isPolygonStep hE)
          (dotPower (N - 1)))) ∧
      ∀ (k : Type) [CommRing k], (F.homologyMap k).comp (G.homologyMap k) = -LinearMap.id := by
  subst hD hD'
  obtain ⟨T, F, hF, hT, hc⟩ := exists_flatMap_death_cap N (show (2 : ℝ) ≤ 7 by norm_num)
  obtain ⟨G, hG⟩ := (exists_cup_cap_chainMaps N (N - 1)).1
  revert G
  rw [show 2 * ((N - 1 : ℕ) : ℤ) - ((N : ℤ) - 1) = (N : ℤ) - 1 by
    rw [Nat.cast_sub hN]; push_cast; ring]
  intro G hG
  refine ⟨T, F, G, hF, hT, fun r s _ _ => hG r s, fun k _ => homologyMap_comp_eq_neg_id k G F
    (sub_add_sub_cancel' _ _ _ |>.trans (sub_self _))
    (Crossingless.toFun_comp_eq_neg_id rfl rfl G F fun r s => ?_)⟩
  rw [hG, hc s r]
  exact (isDiamondWeb_resolution s).capMap_comp_cupMap (diamond_resolution_facts r s).1
    (by omega) (Witness.emptyDiagram.hasIntegralSplitting_resolution N r)
    ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution N s)

/-- **The birth and the death for `N = 1`.** -/
theorem exists_birth_death_one {D D' : DrawnDiagram} (hD : D = Witness.emptyDiagram)
    (hD' : D' = DrawnCurves.diamond true 1 one_pos) :
    ∃ (T T' : LocalTerm 1) (F : GradedChainMap 1 D D' (1 - ((1 : ℕ) : ℤ)))
      (F' : GradedChainMap 1 D' D (1 - ((1 : ℕ) : ℤ))),
      IsFlatMap (roundDisc 0 7) T F ∧ IsFlatMap (roundDisc 0 7) T' F' ∧
      T.support = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ taxi p.1 = coneLevel p.2} ∧
      T'.support = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)} ∧
      ∀ (k : Type) [CommRing k], (F'.homologyMap k).comp (F.homologyMap k) = -LinearMap.id := by
  subst hD hD'
  obtain ⟨T, F, hF, hT, hc⟩ := exists_flatMap_birth_cup 1 (show (2 : ℝ) ≤ 7 by norm_num)
  obtain ⟨T', F', hF', hT', hc'⟩ := exists_flatMap_death_cap 1 (show (2 : ℝ) ≤ 7 by norm_num)
  refine ⟨T, T', F, F', hF, hF', hT, hT', fun k _ => homologyMap_comp_eq_neg_id k F F'
    (by norm_num) (Crossingless.toFun_comp_eq_neg_id rfl rfl F F' fun r s => ?_)⟩
  rw [hc r s (diamond_resolution_facts r s).1, hc' s r]
  exact (isDiamondWeb_resolution s).capMap_comp_cupMap (diamond_resolution_facts r s).1
    rfl (Witness.emptyDiagram.hasIntegralSplitting_resolution 1 r)
    ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution 1 s)

end FurtherNotions.RoundMaps

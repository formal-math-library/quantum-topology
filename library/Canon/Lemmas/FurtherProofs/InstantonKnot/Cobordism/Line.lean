/-
The cylinder over a 3-manifold as a four-manifold with two ends.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.FourModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach

/-!
# The cylinder over a 3-manifold

The cylinder `ℝ × Y` with charts in Euclidean four-space, so that handles can be attached to it.

## Main definitions

* `FurtherProofs.InstantonKnot.Line Y`: the manifold.
* `FurtherProofs.InstantonKnot.line Y`: the diffeomorphism of `ℝ × Y` with it.

## Main results

* `FurtherProofs.InstantonKnot.isExit_line`, `FurtherProofs.InstantonKnot.isRest_line`: its two
  ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Manifold Module
open BordismPresentation.Signature (OverFour)

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem finrank_line : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
  simp

variable (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The cylinder over a 3-manifold, with charts in four-space. -/
abbrev Line : Type := OverFour (𝓘(ℝ, ℝ).prod (𝓡 3)) finrank_line (ℝ × Y)

variable [IsManifold (𝓡 3) ∞ Y]

/-- The points of the cylinder. -/
def line : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ Line Y := OverFour.diffeomorph _ _ _

variable [CompactSpace Y]

theorem isRest_line : IsRest (map (line Y) (comap Prod.fst atBot)) (line Y) where
  sup_eq := by
    have h1 : cocompact (ℝ × Y) = comap Prod.fst atBot ⊔ comap Prod.fst atTop := by
      rw [← coprod_cocompact, cocompact_eq_bot (X := Y), Filter.coprod, comap_bot, sup_bot_eq,
        cocompact_eq_atBot_atTop, comap_sup]
    rw [← Filter.map_sup, ← h1]
    refine le_antisymm (line Y).toHomeomorph.isClosedEmbedding.tendsto_cocompact ?_
    rw [← map_id (f := cocompact (Line Y)), ← (line Y).toHomeomorph.self_comp_symm, ← map_map]
    exact map_mono (line Y).toHomeomorph.symm.isClosedEmbedding.tendsto_cocompact
  disjoint := (disjoint_map (line Y).injective).2 (disjoint_comap disjoint_atBot_atTop)

theorem isExit_line : IsExit (line Y) where
  injective := (line Y).injective
  isLocalDiffeomorph := (line Y).isLocalDiffeomorph
  tendsto := (isRest_line Y).sup_eq ▸ le_sup_right

end FurtherProofs.InstantonKnot

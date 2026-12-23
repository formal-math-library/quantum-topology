/-
Sheets of necks in the layers between the levels of a function.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.Layers

/-!
# Sheets of necks in a layer

The levels of a function at whole numbers and a half cut a piece into layers.  A map to the circle
is a sheet of necks in a layer if there it is transversal to the edge, the sutures and the levels
and each component is an annulus off the sutures of the thin children in the layer, or a disc that
crosses them twice.  These run near the sutures of the piece and near the points of the edge at
which a level has the side of the suture function that it leaves.

## Main definitions

* `FurtherTheorems.ZeroSurgery.layer`, `FurtherTheorems.ZeroSurgery.layerSutures`
* `FurtherTheorems.ZeroSurgery.IsLayerSheet`
-/

noncomputable section

open Set Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The part of the piece between the levels next to `i`. -/
def layer (P : Piece N) (W : N → ℝ) (i : ℤ) : Set N :=
  {x | 0 ≤ P.height x ∧ |W x - i| ≤ 1 / 2}

/-- The sutures and the points of the two levels next to `i` on the edge near which thin children in
the layer have sutures: in `R₊` on the lower level, in `R₋` on the upper one. -/
def layerSutures (P : Piece N) (W : N → ℝ) (i : ℤ) : Set N :=
  {x | P.height x = 0 ∧ (P.sign x = 0 ∨ W x = i - 1 / 2 ∧ 0 < P.sign x ∨
    W x = i + 1 / 2 ∧ P.sign x < 0)}

/-- The map `σ` is in the layer about `i` a transversal sheet of necks, off the filled sutures and
the circles of the levels that are parallel to these. -/
structure IsLayerSheet (P : Piece N) (W : N → ℝ) (i : ℤ) (σ : N → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ σ
  norm_eq_one : ∀ x ∈ P.side, ‖σ x‖ = 1
  regular : ∀ x ∈ layer P W i, σ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (σ y).im) x ≠ 0
  transverse : ∀ x ∈ layer P W i, σ x = 1 → P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (σ y).im)) x)
  transverse_sutures : ∀ x ∈ layer P W i, σ x = 1 → P.height x = 0 → P.sign x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, (σ y).im)) x)
  transverse_level : ∀ x ∈ layer P W i, σ x = 1 → |W x - i| = 1 / 2 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (W y, (σ y).im)) x)
  transverse_corner : ∀ x ∈ layer P W i, σ x = 1 → |W x - i| = 1 / 2 → P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, W y, (σ y).im)) x)
  notMem_filled : ∀ x ∈ layer P W i, σ x = 1 →
    x ∉ P.filled ∧ ¬ P.IsParallelToFilled (levelMap W) x
  isNeck : ∀ x ∈ layer P W i, σ x = 1 →
    let C := connectedComponentIn {y ∈ layer P W i | σ y = 1} x
    (∃ y ∈ C, P.height y = 0 ∨ |W y - i| = 1 / 2) ∧
      (HasEulerChar C 0 ∧ Disjoint C (layerSutures P W i) ∨
        HasEulerChar C 1 ∧ (C ∩ layerSutures P W i).ncard = 2)

end FurtherTheorems.ZeroSurgery

end

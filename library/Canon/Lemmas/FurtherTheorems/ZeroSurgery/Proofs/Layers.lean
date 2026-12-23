/-
Layers between the levels of a pair of sheets.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelSheet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnedRim

/-!
# Layers

Two opposite sheets of a taut piece that climb `k` and `l` times in the bands are turned to a tight
pair, whose double sum consists of `k + l` levels like `R₊` and two levels at the ends.  The levels
between cut the piece into layers, in which the first sheet runs as necks about the crossings:
annuli off the sutures, or discs that cross them twice.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsTightPair`
* `FurtherTheorems.ZeroSurgery.levelClip`
* `FurtherTheorems.ZeroSurgery.IsNeck`, `FurtherTheorems.ZeroSurgery.IsLayering`
-/

noncomputable section

open Set Metric Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- The function `t`, made zero for negative numbers. -/
def rectify (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t)

/-- The function `t`, held at `0` below and at `n` above. -/
def levelClip (n : ℕ) (t : ℝ) : ℝ := n - rectify (n - rectify t)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A count pair `φ₀`, `ψ₀` turned to a transverse pair `φ`, `ψ` in which no crossing circle bounds
a disc of one of the sheets off the edge.  For narrow windows the levels between have the Euler
characteristic of `R₊`, those next to them that of a disc if the rim meets the sutures and zero if
not, there are no others, and every component of a sheet or a level reaches the edge. -/
structure IsTightPair (P : Piece N) (δ : ℝ) (o : N → ℝ) (e : N × ℝ → N) (k l : ℕ) (ζ η : ℝ)
    (φ₀ ψ₀ φ ψ : N → ℂ) (v : N → ℝ) (V : Set N) : Prop where
  isCountPair : IsCountPair P δ o e k l φ₀ ψ₀
  turn_mem : ζ ∈ Ioo 0 (1 / 4)
  shift_mem : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32))
  isLiftedPair : P.IsLiftedPair φ ψ v V
  isTransversePair : P.IsTransversePair φ ψ
  isTurnedEdge : IsTurnedEdge P δ o k l ζ η φ₀ ψ₀ φ ψ v
  meetsEdge_left : P.MeetsEdge φ
  meetsEdge_right : P.MeetsEdge ψ
  boundsNoDisc_below : BoundsNoDisc P {x ∈ P.rim ψ | v x < 0}
  boundsNoDisc_above : BoundsNoDisc P {x ∈ P.rim ψ | k + l < v x}
  not_disc : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) {x | 0 < P.height x} →
    MapsTo D (sphere 0 1) (P.sheet φ ∩ P.sheet ψ) →
    ¬ MapsTo D (closedBall 0 1) (P.sheet φ) ∧ ¬ MapsTo D (closedBall 0 1) (P.sheet ψ)
  exists_levels : ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀,
    P.AreLevelsTransversal (levelFun w v φ ψ) ∧
    (∀ i ∈ Ico (0 : ℤ) (k + l),
      HasEulerChar ↥(P.levelSlice (levelFun w v φ ψ) i) (eulerCharacteristic P.rPlus)) ∧
    (∀ i : ℤ, i = -1 ∨ i = k + l → HasEulerChar ↥(P.levelSlice (levelFun w v φ ψ) i)
      (min 1 (P.rim φ ∩ P.sutures).ncard : ℕ)) ∧
    (∀ i ∉ Icc (-1 : ℤ) (k + l), P.levelSlice (levelFun w v φ ψ) i = ∅) ∧
    ∀ i, ∀ x ∈ P.levelSlice (levelFun w v φ ψ) i,
      (connectedComponentIn (P.levelSlice (levelFun w v φ ψ) i) x ∩ P.edge).Nonempty

/-- An annulus off the sutures, or a disc that crosses them twice. -/
def IsNeck (P : Piece N) (C : Set N) : Prop :=
  (Nonempty (C ≃ₜ Circle × Icc (0 : ℝ) 1) ∧ Disjoint C P.sutures) ∨
    (Nonempty (C ≃ₜ closedBall (0 : ℂ) 1) ∧ (C ∩ P.sutures).ncard = 2)

/-- The sheet `ψ`, some copies of `R₊` on the edge in bands of width `δ`, cuts the piece into taut
layers; in those with a filled suture the class of `φ` is that of a sheet of necks. -/
structure IsLayering (P : Piece N) (δ : ℝ) (φ ψ : N → ℂ) (ε : ℝ) : Prop where
  isSheet : P.IsSheet ψ
  exists_isShifted : ∃ (o : N → ℝ) (n : ℕ), 0 < n ∧ P.IsSideChoice δ o ∧ P.SidesAway o ∧
    P.IsShifted (fun _ => -1) δ o n ψ
  meetsEdge : P.MeetsEdge ψ
  hasNormalRim : P.HasNormalRim ψ
  hasBandRim : P.HasBandRim ψ
  isTaut_child : ∀ P', P.IsChild ψ P' → P'.IsTaut
  nonempty_sutures_child : ∀ P', P.IsChild ψ P' → P'.sutures.Nonempty
  isAdmissibleWidth : P.IsAdmissibleWidth ψ ε
  isPreconnected_filled : ∀ P', P.IsChildOfWidth ψ ε P' → IsPreconnected P'.filled
  exists_necks : ∀ P', P.IsChildOfWidth ψ ε P' → P'.filled.Nonempty →
    ∃ (σ : N → ℂ) (θ : N → ℝ), P'.IsSheet σ ∧ ContinuousOn θ P'.side ∧
      (∀ x ∈ P'.side, σ x = φ x * (Circle.exp (θ x) : ℂ)) ∧
      ∀ x ∈ P'.sheet σ, IsNeck P' (connectedComponentIn (P'.sheet σ) x)

end FurtherTheorems.ZeroSurgery

end

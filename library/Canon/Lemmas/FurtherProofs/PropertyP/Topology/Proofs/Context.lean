/-
Maps of a closed three-manifold to the circle that turn outside a side.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.Induction
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# Maps to the circle that turn outside a side

A smooth map `E` of a closed three-manifold to the circle turns outside the side `0 ≤ h` when it has
no critical point there, is near `-1` on the side, and on the edge turns along vectors that enter
the side where `Im E` is positive, leave it where `Im E` is negative, and are tangent to the edge
where `E = -1`.  So `-Im E` is the sign of the side as a sutured piece, and the fibres of `E` over a
neighbourhood of `1` do not meet the side.

Such a side can be cut along the sheet where a map `ψ` to the circle is `1` as soon as there are two
fields next to it: one that turns `E` and keeps `ψ`, and one that turns `ψ` and, next to the edge,
keeps `E` and the height.

## Main definitions

* `FurtherProofs.PropertyP.TurnsOutside`
* `FurtherProofs.PropertyP.IsReady`: a side that is ready to be cut.
* `FurtherProofs.PropertyP.PlacedPiece`: a piece and the closed manifold that holds it.
* `FurtherProofs.PropertyP.PlacedPiece.children`
* `FurtherProofs.PropertyP.IsMappedCopy`, `FurtherProofs.PropertyP.HasCopiesOf`
* `FurtherProofs.PropertyP.IsContext`: what the induction over a hierarchy keeps.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- A sutured piece and the closed three-manifold that holds it. -/
structure PlacedPiece where
  /-- The manifold. -/
  space : Type
  [topologicalSpace : TopologicalSpace space]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) space]
  [isManifold : IsManifold (𝓡 3) ∞ space]
  [t2Space : T2Space space]
  [compactSpace : CompactSpace space]
  /-- The piece. -/
  piece : Piece space

section Instances

variable (P : PlacedPiece)

instance PlacedPiece.instTopologicalSpace : TopologicalSpace P.space := P.topologicalSpace

instance PlacedPiece.instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) P.space :=
  P.chartedSpace

instance PlacedPiece.instIsManifold : IsManifold (𝓡 3) ∞ P.space := P.isManifold

instance PlacedPiece.instT2Space : T2Space P.space := P.t2Space

instance PlacedPiece.instCompactSpace : CompactSpace P.space := P.compactSpace

end Instances

/-- The children of a piece along a sheet, in the same manifold. -/
def PlacedPiece.children (P : PlacedPiece) (φ : P.space → ℂ) (w : ℝ) : Set PlacedPiece :=
  PlacedPiece.mk P.space '' {Q | P.piece.IsChildOfWidth φ w Q}

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The map `E` to the circle turns outside the side `0 ≤ h`, on which it is near `-1`, and crosses
its edge with the sign `-Im E`. -/
structure TurnsOutside (h : N → ℝ) (E : N → ℂ) : Prop where
  isCompactSide : Chartwise.IsCompactSide h
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E
  norm_eq_one : ∀ x, ‖E x‖ = 1
  re_neg : ∀ x, 0 ≤ h x → (E x).re < 0
  exists_turn : ∀ x, h x ≤ 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
    0 < turnRate (fun _ => v) E x ∧ (h x = 0 → rateAlong (fun _ => v) h x = (E x).im)

/-- The side `0 ≤ h` with the map `E` is ready to be cut along the sheet where the map `ψ` to the
circle is `1`.  Up to the distance `d` from the edge the field `X` turns `E` and keeps `ψ`, and `Z`
turns `ψ`, where it is not `-1`, and keeps `E` and the height. -/
structure IsReady [IsManifold (𝓡 3) ∞ N] (h : N → ℝ) (E ψ : N → ℂ)
    (X Z : N → EuclideanSpace ℝ (Fin 3)) (d : ℝ) : Prop where
  isCompactSide : Chartwise.IsCompactSide h
  contMDiff_map : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E
  norm_map : ∀ x, ‖E x‖ = 1
  re_map : ∀ x, -d ≤ h x → (E x).re < 0
  contMDiff_sheet : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ
  norm_sheet : ∀ x, -d ≤ h x → ‖ψ x‖ = 1
  contMDiff_along : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)
  contMDiff_across : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N)
  pos : 0 < d
  turn_along : ∀ x, h x ≤ d → 0 < turnRate X E x
  height_along : ∀ x, |h x| ≤ d → rateAlong X h x = (E x).im
  sheet_along : ∀ x, |h x| ≤ d → turnRate X ψ x = 0
  sheet_across : ∀ x, -d ≤ h x → ψ x ≠ -1 → 0 < turnRate Z ψ x
  edge_across : ∀ x, |h x| ≤ d → ψ x ≠ -1 → rateAlong Z h x = 0 ∧ turnRate Z E x = 0

/-- The map `j`, an open embedding of a neighbourhood `W` of the piece `P`, carries `P` to a
component of the side `0 ≤ h`, and its sign to `a` times the sign `-Im E` of that side. -/
structure IsMappedCopy (P : Piece M) (W : TopologicalSpace.Opens M) (j : W → N) (a : ℝ) (h : N → ℝ)
    (E : N → ℂ) : Prop where
  side_subset : P.side ⊆ W
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j
  injective : Injective j
  sq_eq_one : a ^ 2 = 1
  nonneg_iff : ∀ x : W, 0 ≤ h (j x) ↔ (x : M) ∈ P.side
  sign_iff : ∀ x : W, (x : M) ∈ P.edge →
    (0 < P.sign x ↔ a * (E (j x)).im < 0) ∧ (P.sign x = 0 ↔ (E (j x)).im = 0)

/-- Every component of the side `0 ≤ h` is a copy of a piece in the class `S`. -/
def HasCopiesOf (S : Set PlacedPiece) (h : N → ℝ) (E : N → ℂ) : Prop :=
  ∀ y, 0 ≤ h y → ∃ P ∈ S, ∃ (W : TopologicalSpace.Opens P.space) (j : W → N) (a : ℝ),
    IsMappedCopy P.piece W j a h E ∧ y ∈ range j

/-- What the induction over a hierarchy keeps: `E` turns outside the side, and its level `-1` there
is connected; the maps `a` and `b`, which are `1` next to the side, complete it to a map of odd
degree that is regular over `(-1, -1)`; and another such map `c` cuts out of the level one closed
curve on which `b` has degree one. -/
structure IsContext (h : N → ℝ) (a b E : N → ℂ) : Prop extends
    TurnsOutside h E, IsOddFibre a b E where
  isPreconnected_level : IsPreconnected {x | h x < 0 ∧ E x = -1}
  eventually_eq_one : ∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, a y = 1 ∧ b y = 1
  surjective_turn : ∀ x, a x = -1 → b x = -1 →
    Surjective fun v : EuclideanSpace ℝ (Fin 3) => (rateAlong (fun _ => v) (fun y => (a y).im) x,
      rateAlong (fun _ => v) (fun y => (b y).im) x, turnRate (fun _ => v) E x)
  exists_dual : ∃ (c : N → ℂ) (β : ℝ → N), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c ∧ (∀ x, ‖c x‖ = 1) ∧
    (∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, c y = 1) ∧
    (∀ x, E x = -1 → c x = -1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((E y).im, (c y).im)) x)) ∧
    IsClosedCurve {x | E x = -1 ∧ c x = -1} β ∧ InjOn β (Ico 0 1) ∧
    range β = {x | E x = -1 ∧ c x = -1} ∧ HasDegree b β 1

end FurtherProofs.PropertyP

end

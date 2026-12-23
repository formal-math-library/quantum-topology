/-
Lines of the Reeb flow, and the planes over them in the symplectisation.
-/
import Canon.KnotContact.CylindricalStructure
import Canon.Lemmas.KnotContact.FlowLines
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic

/-!
# Lines of the Reeb flow

Over a line of the Reeb flow lies a plane that is a holomorphic curve for every cylindrical
structure.  Generic data have no disc in such a plane except the cylinders over chords, if no three
points of the Legendrian link lie on one line, and every other disc is tangent to these planes at
isolated points only.

## Main definitions

* `KnotContact.HasSimpleLines A`: no three points of `A` lie on one line of the flow.
* `KnotContact.reebPlane x`: the tangent space at `x` of the plane over its line.
* `KnotContact.scaleFibre c`: translation in the symplectisation.
* `KnotContact.cylinderCoordinate x T`: the strip coordinate of the cylinder over a segment.

## Main results

* `KnotContact.HasSimpleLines.encard_le_two`: simple lines meet the set in at most two points.
* `KnotContact.mem_reebPlane`: the elements of the plane.
* `KnotContact.IsCylindrical.isHolomorphicOn_scaleFibre`: translations keep holomorphic maps.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- From a point of `A` the Reeb flow comes back to `A` at one positive time at most. -/
def HasSimpleLines (A : Set Phase) : Prop :=
  ∀ x ∈ A, ∀ σ τ : ℝ, 0 < σ → 0 < τ → reebFlow σ x ∈ A → reebFlow τ x ∈ A → σ = τ

/-- Simple lines meet the set in at most two points. -/
theorem HasSimpleLines.encard_le_two {A : Set Phase} (h : HasSimpleLines A) (x : Phase) :
    (A ∩ range fun τ => reebFlow τ x).encard ≤ 2 :=
  encard_inter_range_le_two fun {u v w} hu hv hw huv huw => by
    have := h _ hu (v - u) (w - u) (sub_pos.2 huv) (sub_pos.2 huw)
      (by rwa [reebFlow_reebFlow, sub_add_cancel]) (by rwa [reebFlow_reebFlow, sub_add_cancel])
    linarith

/-- The plane spanned by the Reeb direction and that of the symplectisation. -/
def reebPlane (x : Phase) : Submodule ℝ Phase :=
  Submodule.span ℝ {((x.2, 0) : Phase), (0, x.2)}

/-- The translation in the symplectisation that multiplies covectors by `c`. -/
def scaleFibre (c : ℝ) (x : Phase) : Phase :=
  (x.1, c • x.2)

/-- The strip coordinate of the cylinder over the segment of length `T` of the flow from `x`. -/
def cylinderCoordinate (x : Phase) (T : ℝ) (y : Phase) : ℂ :=
  (Real.pi / T : ℝ) * (Real.log ‖y.2‖ + ⟪y.1 - x.1, x.2⟫ * Complex.I)

theorem mem_reebPlane {x v : Phase} :
    v ∈ reebPlane x ↔ ∃ a b : ℝ, v = (a • x.2, b • x.2) := by
  rw [reebPlane, Submodule.mem_span_pair]
  refine exists₂_congr fun a b => ?_
  simp [eq_comm]

theorem scaleFibre_scaleFibre (c d : ℝ) (x : Phase) :
    scaleFibre c (scaleFibre d x) = scaleFibre (c * d) x := by
  simp [scaleFibre, mul_smul]

/-- Translations in the symplectisation keep holomorphic maps. -/
theorem IsCylindrical.isHolomorphicOn_scaleFibre {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) {u : ℂ → Phase} {U : Set ℂ} (hU : IsOpen U)
    (hu : HolomorphicCurve.IsHolomorphicOn J u U) (h0 : ∀ z ∈ U, (u z).2 ≠ 0) {c : ℝ}
    (hc : 0 < c) : HolomorphicCurve.IsHolomorphicOn J (fun z => scaleFibre c (u z)) U :=
  hu.map hU ((ContinuousLinearMap.id ℝ Space).prodMap (c • ContinuousLinearMap.id ℝ Space))
    fun z hz v => hJ.apply_scale (u z) c (h0 z hz) hc v

end KnotContact

end

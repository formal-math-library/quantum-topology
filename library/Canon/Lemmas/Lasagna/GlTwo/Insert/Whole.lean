/-
The frame of an inserted diagram near and away from the middle ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Insert.Plan

/-!
# The view of the whole

The view of an inserted diagram is that of the outer one followed by a map `J` in the middle chart.
Here are the coordinates of the three frames of a plan on their collars in terms of that chart, the
whole view, and the places and coordinates at the outer balls, which are those of the outer frame.

## Main definitions and results

* `InsertPlan.IsWholeView`: the relation of the two views.
* `InsertPlan.IsGood.coord_whole_inl`, `InsertPlan.IsGood.coord_whole_inr`: coordinates.
* `InsertPlan.IsWholeView.view_eq`, `InsertPlan.IsWholeView.view_eq_of_notMem`: the view.
* `InsertPlan.IsWholeView.eventually_chartMap_inr`: the outer cone points.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

namespace InsertPlan

variable (S : InsertPlan D₁ D₂ D)

theorem middleChart_apply (y : E4) :
    S.middleChart y = (D₂.ball none).toFun (S.middle.coord (0, y)) :=
  congrFun (ballChart_spec (D₂.ball none)).1 _

theorem coord_outer_none (p : ℝ) (y : E4) :
    S.outerFrame.coord none (p, y) = S.middleChart y :=
  (coord_frameOf D₂ S.view S.outerChange none (0, y)).trans (S.middleChart_apply y).symm

theorem coord_outer_some (p : ℝ) (i : ι₂) (y : E4) :
    S.outerFrame.coord (some i) (p, y) = (D₂.ball (some i)).toFun y :=
  coord_frameOf D₂ S.view S.outerChange (some i) (0, y)

theorem coord_inner (p : ℝ) (j : ι₁) (y : E4) :
    S.innerFrame.coord j (p, y) = (D₁.ball j).toFun y :=
  coord_frameOf D₁ (S.shrink.trans S.middle) (fun _ => BallChange.still) j (0, y)

theorem coord_whole (A : BallChange ℝ) (p : ℝ) (i : ι₁ ⊕ ι₂) (y : E4) :
    (S.wholeFrame A).coord i (p, y) = (D.ball i).toFun ((S.transition i).coord (0, y)) :=
  coord_frameOf D A S.transition i (0, y)

theorem view_inner (p : ℝ) (z : R3 × ℝ) :
    S.innerFrame.view.toFun (p, z) = S.middle.coord (0, S.shrink.coord (0, spaceToBall z)) := rfl

theorem view_outer (p : ℝ) (z : R3 × ℝ) :
    S.outerFrame.view.toFun (p, z) = S.view.coord (0, spaceToBall z) := rfl

theorem view_whole (A : BallChange ℝ) (p : ℝ) (z : R3 × ℝ) :
    (S.wholeFrame A).view.toFun (p, z) = A.coord (0, spaceToBall z) := rfl

variable {S} {ρ ε : ℝ}

namespace IsGood

variable (hS : S.IsGood ρ ε)
include hS

theorem mem_source_middleChart {y : E4} (hy : ‖y‖ ≤ 1 + 2 * S.flow.width) :
    y ∈ S.middleChart.source := by
  obtain ⟨h1, -, h2⟩ := (hS.outer_width.mem none 0 y hy).1
  exact ⟨h1, h2⟩

theorem norm_middleChart_lt {y : E4} (hy : ‖y‖ ≤ 1 + 2 * S.flow.width) :
    ‖S.middleChart y‖ < 1 :=
  S.coord_outer_none 0 y ▸ (hS.outer_width.mem none 0 y hy).2

theorem coord_whole_inl (A : BallChange ℝ) (p : ℝ) (j : ι₁) {v : E4}
    (hv : ‖v‖ ≤ 1 + 2 * S.flow.width) :
    (S.wholeFrame A).coord (.inl j) (p, v) =
      (D₂.ball none).toFun (S.innerFrame.coord j (p, v)) := by
  rw [coord_whole, coord_inner]
  exact hS.transition_inl j v hv

theorem coord_whole_inr (A : BallChange ℝ) (p : ℝ) (i : ι₂) {v : E4}
    (hv : ‖v‖ ≤ 1 + 2 * S.flow.width) :
    (S.wholeFrame A).coord (.inr i) (p, v) = S.outerFrame.coord (some i) (p, v) := by
  rw [coord_whole, coord_outer_some]
  exact hS.transition_inr i v hv

/-- The inner collars are in the middle chart, deep inside. -/
theorem exists_whole_inl (A : BallChange ℝ) (p : ℝ) (j : ι₁) {v : E4}
    (hv : ‖v‖ ≤ 1 + 2 * S.flow.width) :
    ∃ y, ‖y‖ < S.flow.inner ∧ (S.wholeFrame A).coord (.inl j) (p, v) = S.middleChart y := by
  obtain ⟨y, hy, e⟩ := hS.collar_inner j v hv
  exact ⟨y, hy, by rw [hS.coord_whole_inl A p j hv, middleChart_apply, e, coord_inner]⟩

/-- The outer collars miss the middle one. -/
theorem coord_whole_inr_ne (A : BallChange ℝ) (p : ℝ) (i : ι₂) {v y : E4}
    (hv : ‖v‖ ≤ 1 + 2 * S.flow.width) (hy : ‖y‖ ≤ 1 + 2 * S.flow.width) :
    (S.wholeFrame A).coord (.inr i) (p, v) ≠ S.middleChart y := by
  rw [hS.coord_whole_inr A p i hv, ← S.coord_outer_none p y]
  exact hS.outer_width.apart (some i) none p v y (Option.some_ne_none i) hv hy

theorem inner_lt_core : S.flow.inner < S.core :=
  S.flow.inner_lt_rim.trans hS.rim_lt_core

/-- A point of the middle collar outside the inner part is in no other collar. -/
theorem notMem_collarDom_whole (A : BallChange ℝ) {w : ℝ → ℝ} (hw : w = fun _ => S.flow.width)
    {p : ℝ} {y : E4} (hy : ‖y‖ ≤ 1 + 2 * S.flow.width) (hin : S.flow.inner ≤ ‖y‖)
    (i : ι₁ ⊕ ι₂) : (p, S.middleChart y) ∉ collarDom (S.wholeFrame A) w i := by
  subst hw
  rintro ⟨ht, hlt⟩
  have e := (S.wholeFrame A).coord_coordInv i ht
  rcases i with j | i
  · obtain ⟨y', hy', e'⟩ := hS.exists_whole_inl A p j hlt.le
    have h1 : y' = y := S.middleChart.injOn
      (hS.mem_source_middleChart (by linarith [S.flow.inner_lt_rim, S.flow.rim_le_one,
        S.flow.width_pos])) (hS.mem_source_middleChart hy) (e'.symm.trans e)
    exact absurd (h1 ▸ hy') (not_lt.2 hin)
  · exact hS.coord_whole_inr_ne A p i hlt.le hy e

theorem transition_sphereDiffeo (i : ι₁ ⊕ ι₂) :
    (S.transition i).sphereDiffeo 0 = Diffeomorph.refl (𝓡 3) S3 ∞ :=
  Diffeomorph.ext fun x => Subtype.ext (hS.transition_id i x (mem_sphere_zero_iff_norm.1 x.2).le)

end IsGood

/-- The view of the whole is that of the outer diagram followed by `J` in the middle chart. -/
structure IsWholeView (S : InsertPlan D₁ D₂ D) (A : BallChange ℝ) (J : E4 → E4) : Prop where
  /-- In the chart it is followed by `J`. -/
  apply : ∀ x v, v ∈ S.middleChart.source → S.view.coord (0, x) = S.middleChart v →
    A.coord (0, x) = S.middleChart (J v)
  /-- Off the part that `J` moves it is the same. -/
  apply_of_notMem : ∀ x, S.view.coord (0, x) ∉ S.middleChart '' closedBall 0 S.bound →
    A.coord (0, x) = S.view.coord (0, x)

namespace IsWholeView

variable {A : BallChange ℝ} {J : E4 → E4} (hA : S.IsWholeView A J) (hS : S.IsGood ρ ε)
include hA hS

theorem view_eq {p : ℝ} {z : R3 × ℝ} {v : E4} (hv : ‖v‖ ≤ 1 + 2 * S.flow.width)
    (e : S.outerFrame.view.toFun (p, z) = S.middleChart v) :
    (S.wholeFrame A).view.toFun (p, z) = S.middleChart (J v) :=
  hA.apply _ v (hS.mem_source_middleChart hv) e

omit hS in
theorem view_eq_of_notMem {p : ℝ} {z : R3 × ℝ}
    (e : S.outerFrame.view.toFun (p, z) ∉ S.middleChart '' closedBall 0 S.bound) :
    (S.wholeFrame A).view.toFun (p, z) = S.outerFrame.view.toFun (p, z) :=
  hA.apply_of_notMem _ e

/-- Over an outer collar the two views are the same. -/
theorem view_eq_of_inr {p : ℝ} {z : R3 × ℝ} {i : ι₂} {v : E4}
    (hv : ‖v‖ ≤ 1 + 2 * S.flow.width)
    (e : S.outerFrame.view.toFun (p, z) = S.outerFrame.coord (some i) (p, v)) :
    (S.wholeFrame A).view.toFun (p, z) = S.outerFrame.view.toFun (p, z) :=
  hA.view_eq_of_notMem fun ⟨y, hy, hye⟩ => hS.outer_width.apart (some i) none p v y
    (Option.some_ne_none i) hv
    (by linarith [mem_closedBall_zero_iff.1 hy, hS.bound_lt, S.flow.width_pos])
    (by rw [← e, coord_outer_none, hye])

/-- The outer places are those of the outer frame. -/
theorem place_inr (p : ℝ) (i : ι₂) :
    (S.wholeFrame A).place (.inr i) p = S.outerFrame.place (some i) p := by
  obtain ⟨ht, hv⟩ := S.outerFrame.place_spec (some i) p
  have h0 : ‖(0 : E4)‖ ≤ 1 + 2 * S.flow.width := by simp; linarith [S.flow.width_pos]
  have e : (S.wholeFrame A).view.toFun (p, S.outerFrame.place (some i) p) =
      (S.wholeFrame A).middle (.inr i) p := by
    rw [hA.view_eq_of_inr hS h0 hv, hv]
    exact (hS.coord_whole_inr A p i h0).symm
  rw [BallFrame.place, ← e]
  exact (S.wholeFrame A).view.place_apply' p _ ht

/-- At the outer places the views in the coordinates are those of the outer frame. -/
theorem chartMap_inr {p : ℝ} {i : ι₂} {v : E4}
    (hv : (p, v) ∈ S.outerFrame.chartDom (some i)) :
    (p, v) ∈ (S.wholeFrame A).chartDom (.inr i) ∧
      (S.wholeFrame A).chartMap (.inr i) (p, v) = S.outerFrame.chartMap (some i) (p, v) := by
  obtain ⟨ht, hn⟩ := hv
  set x := S.outerFrame.coordInv (some i) (S.outerFrame.seen (some i) (p, v))
  have hx : ‖x‖ ≤ 1 + 2 * S.flow.width := by linarith [S.flow.width_pos]
  have e : S.outerFrame.view.toFun (p, S.outerFrame.place (some i) p + spaceTime v) =
      S.outerFrame.coord (some i) (p, x) := (S.outerFrame.coord_coordInv (some i) ht).symm
  have hseen : (S.wholeFrame A).seen (.inr i) (p, v) =
      (p, (S.wholeFrame A).coord (.inr i) (p, x)) := by
    show (p, (S.wholeFrame A).view.toFun (p, (S.wholeFrame A).place (.inr i) p + spaceTime v)) = _
    rw [hA.place_inr hS p i, hA.view_eq_of_inr hS hx e, e, hS.coord_whole_inr A p i hx]
  have hs := (S.wholeFrame A).mem_source' (.inr i) p x hn.le
  have hinv : (S.wholeFrame A).coordInv (.inr i) ((S.wholeFrame A).seen (.inr i) (p, v)) = x := by
    rw [hseen, (S.wholeFrame A).coordInv_coord _ hs]
  exact ⟨⟨hseen ▸ (S.wholeFrame A).mem_target _ hs, lt_of_eq_of_lt (congrArg _ hinv) hn⟩, hinv⟩

theorem eventually_chartMap_inr (p : ℝ) (i : ι₂) :
    (S.wholeFrame A).chartMap (.inr i) =ᶠ[𝓝 (p, 0)] S.outerFrame.chartMap (some i) :=
  eventually_of_mem ((S.outerFrame.isOpen_chartDom (some i)).mem_nhds
    (S.outerFrame.mem_chartDom_zero (some i) p)) fun _ hv => (hA.chartMap_inr hS hv).2

/-- The outer spheres are seen alike in the directions at their places. -/
theorem coneDir_inr (p : ℝ) (i : ι₂) :
    (S.wholeFrame A).coneDir (.inr i) p = S.outerFrame.coneDir (some i) p := by
  have hl : (S.wholeFrame A).coneLinear (.inr i) p = S.outerFrame.coneLinear (some i) p := by
    have e1 : linearPart ((S.wholeFrame A).chartMap (.inr i)) p =
        linearPart (S.outerFrame.chartMap (some i)) p := by
      rw [linearPart, linearPart, (hA.eventually_chartMap_inr hS p i).fderiv_eq]
    rw [(S.wholeFrame A).linearPart_chartMap, S.outerFrame.linearPart_chartMap,
      ← BallFrame.coneLinear_coe, ← BallFrame.coneLinear_coe] at e1
    exact ContinuousLinearEquiv.ext (funext fun v => congrArg (fun B : E4 →L[ℝ] E4 => B v) e1)
  show (dirDiffeo _).trans ((S.transition (.inr i)).sphereDiffeo 0) =
    (dirDiffeo _).trans (BallChange.still.sphereDiffeo 0)
  rw [hl, hS.transition_sphereDiffeo]
  exact congrArg _ (Diffeomorph.ext fun x => Subtype.ext rfl)

end IsWholeView

end InsertPlan

end Lasagna.GlTwo

end

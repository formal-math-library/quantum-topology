/-
The functions on the regions of the diagram of a stage read at the darts of the stage.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Juxtaposition
import Canon.Lemmas.FloerTheory.BorderedPairing.ChartTransfer
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Bordered
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Crossing
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StraightCrossing

/-!
# Values at the darts of a stage

A function on the regions of the bordered diagram of a based stage gives each dart of the stage its
value in the quadrant of the dart, and zero on the side of the cap.  The quarters of a positive
chart at a crossing of the diagram have the values of the four darts there, so the corners of a
domain are alternating sums at the darts.

## Main definitions

* `FurtherProofs.BorderedNice.IsBased.side`: the diagram off its puncture as a side of the stage.
* `FurtherProofs.BorderedNice.IsBased.dartValue`: the values at the darts.

## Main results

* `FurtherProofs.BorderedNice.IsBased.exists_quarters`: the quarters at a crossing.
* `FurtherProofs.BorderedNice.IsBased.hasCornerJumps_iff`: the corners of a domain.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3 FloerAnalysis BoundaryCoordinates
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice.IsBased

attribute [local implicit_reducible] cappedFrame

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {m : ℕ}
  {w : Fin m → Capped C H} {b : Fin H.genus → Circle → Capped C H}
  (h : IsBased γ w b₀ b ρ)

/-- A radius below the free circles and the end of the segment. -/
def sideRadius : ℝ := min h.isFreeSystem.exists_sideRadius.choose ρ

/-- It is between one half and one. -/
theorem sideRadius_mem : h.sideRadius ∈ Ioo (1 / 2 : ℝ) 1 :=
  have hr := h.isFreeSystem.exists_sideRadius.choose_spec.1
  ⟨lt_min hr.1 h.radius_mem.1, (min_le_left _ _).trans_lt hr.2⟩

/-- The free circles are outside the disc of this radius. -/
theorem pulled_notMem (j : Fin H.genus) (t : Circle) :
    pulled b j t ∉ H.endChart.symm '' closedBall 0 h.sideRadius := fun h' =>
  h.isFreeSystem.exists_sideRadius.choose_spec.2 j t
    (image_mono (closedBall_subset_closedBall (min_le_left _ _)) h')

/-- The diagram off its puncture as a side of the stage. -/
def side : OpenPartialHomeomorph h.isFreeSystem.bordered.Surface (Capped C H) :=
  sideMap C H h.sideRadius_mem

/-- The α-curves go to the lower circles. -/
theorem side_mem_alphaUnion_iff {y : h.isFreeSystem.bordered.Surface}
    (hy : y ≠ h.isFreeSystem.bordered.puncture) :
    h.side y ∈ (stageSystem γ b (stageBase C H ρ w)).alphaUnion ↔
      y ∈ h.isFreeSystem.bordered.alphaSet := by
  rw [alphaUnion_stageSystem]
  exact sideMap_mem_lower_iff C H h.sideRadius_mem hy

/-- The β-circles go to the upper circles. -/
theorem side_mem_betaUnion_iff {y : h.isFreeSystem.bordered.Surface}
    (hy : y ≠ h.isFreeSystem.bordered.puncture) :
    h.side y ∈ (stageSystem γ b (stageBase C H ρ w)).betaUnion ↔
      y ∈ h.isFreeSystem.bordered.betaSet :=
  h.isFreeSystem.sideMap_mem_upper_iff h.sideRadius_mem h.pulled_notMem _ hy

/-- The points off the curves correspond. -/
theorem side_mem_complement_iff {y : h.isFreeSystem.bordered.Surface}
    (hy : y ≠ h.isFreeSystem.bordered.puncture) :
    h.side y ∈ (stageSystem γ b (stageBase C H ρ w)).complement ↔
      y ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet :=
  not_congr (or_congr (h.side_mem_alphaUnion_iff hy) (h.side_mem_betaUnion_iff hy))

/-- A point off the curves is not the puncture. -/
theorem ne_puncture {y : h.isFreeSystem.bordered.Surface}
    (hy : y ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet) :
    y ≠ h.isFreeSystem.bordered.puncture := fun e => hy (.inl (.inl (.inl e)))

/-- A point of the side off the curves comes from one off the curves. -/
theorem side_symm_notMem {z : Capped C H}
    (hz : z ∈ (stageSystem γ b (stageBase C H ρ w)).complement) (ho : z ∈ outer C H) :
    h.side.symm z ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet :=
  (h.side_mem_complement_iff (h.side.map_target ho)).1 (by rwa [h.side.right_inv ho])

/-- A crossing of the diagram is a crossing of the stage. -/
theorem side_mem_crossings {q : h.isFreeSystem.bordered.Surface}
    (hq : q ∈ h.isFreeSystem.bordered.alphaSet ∩ h.isFreeSystem.bordered.betaSet) :
    q ≠ h.isFreeSystem.bordered.puncture ∧
      h.side q ∈ (stageSystem γ b (stageBase C H ρ w)).crossings := by
  have hne : q ≠ h.isFreeSystem.bordered.puncture := by
    rintro rfl
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hq.2
    refine h.pulled_notMem j t ?_
    rw [show pulled b j t = H.puncture from ht]
    exact image_mono ball_subset_closedBall (puncture_mem H (by linarith [h.sideRadius_mem.1]))
  exact ⟨hne, (h.side_mem_alphaUnion_iff hne).2 hq.1, (h.side_mem_betaUnion_iff hne).2 hq.2⟩

/-- A crossing on the side of the diagram is one of the diagram. -/
theorem side_symm_mem {p : Capped C H} (hp : p ∈ (stageSystem γ b (stageBase C H ρ w)).crossings)
    (ho : p ∈ outer C H) : h.side.symm p ∈
      h.isFreeSystem.bordered.alphaSet ∩ h.isFreeSystem.bordered.betaSet := by
  have hne := h.side.map_target ho
  exact ⟨(h.side_mem_alphaUnion_iff hne).1 ((h.side.right_inv ho).symm ▸ hp.1),
    (h.side_mem_betaUnion_iff hne).1 ((h.side.right_inv ho).symm ▸ hp.2)⟩

/-- Off a disc about the puncture the side is the piece of the capped surface. -/
theorem side_eq_right {y : H.Surface} (hy : y ∉ H.endChart.symm '' closedBall 0 h.sideRadius) :
    h.side y = right C H y := by
  show sideMap C H h.sideRadius_mem y = _
  rw [sideMap_apply, shift_of_notMem H h.sideRadius_mem.1 fun h' =>
    hy (image_mono ball_subset_closedBall h')]

open Classical in
/-- The value of a function on the diagram at a point of the stage, zero off its side. -/
def sideValue (f : h.isFreeSystem.bordered.Surface → ℤ) (z : Capped C H) : ℤ :=
  if z ∈ outer C H then f (h.side.symm z) else 0

/-- On the side the value is that of the function. -/
theorem sideValue_side (f : h.isFreeSystem.bordered.Surface → ℤ)
    {y : h.isFreeSystem.bordered.Surface} (hy : y ≠ h.isFreeSystem.bordered.puncture) :
    h.sideValue f (h.side y) = f y :=
  (if_pos (h.side.map_source hy)).trans (congrArg f (h.side.left_inv hy))

variable (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)

/-- The value of a function on the diagram in the quadrant of a dart. -/
def dartValue (f : h.isFreeSystem.bordered.Surface → ℤ)
    (d : (stageSystem γ b (stageBase C H ρ w)).Dart) : ℤ :=
  h.sideValue f ((dartChart G.isTransverse d.1).chart.symm (quadrant d.2))

variable {f : h.isFreeSystem.bordered.Surface → ℤ}
  (hf : ∀ a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet,
    ∀ b' ∈ connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a, f b' = f a)
include hf

/-- A function on the regions of the diagram has one value on each region of the stage. -/
theorem sideValue_eq {R : (stageSystem γ b (stageBase C H ρ w)).Region} {z z' : Capped C H}
    (hz : z ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R)
    (hz' : z' ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R) :
    h.sideValue f z = h.sideValue f z' := by
  by_cases ho : z ∈ outer C H
  · have hsub : (stageSystem γ b (stageBase C H ρ w)).regionSet R ⊆ h.side.target :=
      regionSet_subset_outer h.isFreeSystem.isCapSystem hz ho
    have hpre : IsPreconnected ((stageSystem γ b (stageBase C H ρ w)).regionSet R) := by
      rw [regionSet_eq_connectedComponentIn hz]
      exact isPreconnected_connectedComponentIn
    have hoff : ∀ y ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R, h.side.symm y ∉ _ :=
      fun y hy => h.side_symm_notMem (regionSet_subset_complement R hy) (hsub hy)
    have ho' : z' ∈ outer C H := hsub hz'
    rw [sideValue, if_pos ho, sideValue, if_pos ho']
    refine (hf _ (hoff z hz) _ ?_).symm
    exact (hpre.image _ (h.side.continuousOn_symm.mono hsub)).subset_connectedComponentIn
      (mem_image_of_mem _ hz) (by rintro _ ⟨y, hy, rfl⟩; exact hoff y hy) (mem_image_of_mem _ hz')
  · rw [sideValue, if_neg ho, sideValue, if_neg fun hc =>
      ho (regionSet_subset_outer h.isFreeSystem.isCapSystem hz' hc hz)]

/-- The value at a dart is the value at each point of its region. -/
theorem dartValue_eq {d : (stageSystem γ b (stageBase C H ρ w)).Dart} {z : Capped C H}
    (hz : z ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d)) :
    h.dartValue G f d = h.sideValue f z :=
  h.sideValue_eq hf (mem_regionSet.2 ⟨_, rfl⟩) hz

/-- The darts of one region have one value. -/
theorem dartValue_congr {d d' : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hd : dartRegion G.isTransverse d = dartRegion G.isTransverse d') :
    h.dartValue G f d = h.dartValue G f d' :=
  h.dartValue_eq G hf (hd.symm ▸ mem_regionSet.2 ⟨_, rfl⟩)

/-- **The quarters at a crossing of the diagram.**  In a positive chart at the crossing the quarters
have the values of the darts with their numbers. -/
theorem exists_quarters (p : (stageSystem γ b (stageBase C H ρ w)).crossings)
    (hp : (p : Capped C H) ∈ outer C H) :
    ∃ Ψ : OpenPartialHomeomorph h.isFreeSystem.bordered.Surface ℂ,
      IsStraightening 1 (h.side.symm p) Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ h.isFreeSystem.bordered.alphaSet ↔ (Ψ z).im = 0) ∧
        (z ∈ h.isFreeSystem.bordered.betaSet ↔ (Ψ z).re = 0)) ∧
      ∀ j : ZMod 4, f (quadrantPoint (CornerChart.onUniv Ψ) j) = h.dartValue G f (p, j) := by
  obtain ⟨Ψ₀, hΨ₀, hax₀, hq₀⟩ := exists_straightening_crossingChart
    (F := cappedFrame C H) (dartChart G.isTransverse p)
  set K := H.endChart.symm '' closedBall 0 h.sideRadius
  have hK : IsClosed K := isClosed_disc H h.sideRadius_mem.2
  have hKs : Kᶜ ⊆ (right C H).source := fun y hy => outside_subset_source C H fun h' =>
    hy (image_mono (closedBall_subset_closedBall h.sideRadius_mem.1.le) h')
  have hKp : ∀ y ∈ Kᶜ, y ≠ H.puncture := fun y hy e =>
    hy (e ▸ image_mono ball_subset_closedBall (puncture_mem H (by linarith [h.sideRadius_mem.1])))
  -- the crossing on the diagram
  obtain ⟨y, hy, hyp⟩ : ∃ y ∈ Kᶜ, right C H y = p := by
    obtain hc | hc := (betaUnion_stageSystem (stageBase C H ρ w)).subset p.2.2
    · exact absurd hp (Set.disjoint_left.1 h.isFreeSystem.isCapSystem.disjoint_outer hc)
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 hc
      exact ⟨_, h.pulled_notMem j t, (h.isFreeSystem.pulled_spec j t).2.2.trans ht⟩
  have hsymm : ∀ y ∈ Kᶜ, (right C H).symm (right C H y) = y := fun y hy =>
    (right C H).left_inv (hKs hy)
  have hside : h.side.symm p = y := by
    rw [← hyp, ← h.side_eq_right hy]
    exact h.side.left_inv (hKp y hy)
  obtain ⟨Ψ, hΨ, hax, hq⟩ := FloerTheory.BorderedPairing.exists_straightening_image
    (right C H).symm (ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp))
    (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp))
    (O := right C H '' Kᶜ) (L := h.isFreeSystem.bordered.alphaSet)
    (U := h.isFreeSystem.bordered.betaSet)
    ((right C H).isOpen_image_of_subset_source hK.isOpen_compl hKs)
    (by rintro _ ⟨y, hy, rfl⟩; exact (right C H).map_source (hKs hy))
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [hsymm y hy, ← h.side_eq_right hy]
      exact (h.side_mem_alphaUnion_iff (hKp y hy)).symm)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [hsymm y hy, ← h.side_eq_right hy]
      exact (h.side_mem_betaUnion_iff (hKp y hy)).symm)
    ⟨y, hy, hyp⟩ hΨ₀ hax₀
  have hpy : (right C H).symm p = y := hyp ▸ hsymm y hy
  refine ⟨Ψ, hside ▸ hpy ▸ hΨ, hax, fun j => ?_⟩
  obtain ⟨_, ⟨hx, y', hy', rfl⟩, w', hw', hx'⟩ := hq j
  obtain ⟨hxs, hxq⟩ := hq₀ j _ hx
  rw [← CornerChart.apply_eq_quadrantPoint hf
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) hw',
    h.dartValue_eq G hf (d := (p, j)) (mem_regionSet_dartRegion _ _ hxs hxq),
    ← h.side_eq_right hy', h.sideValue_side f (hKp y' hy')]
  exact congrArg f (hx'.trans (hsymm y' hy'))

open Classical in
/-- **The corners of a domain at the darts.**  A function on the regions has the corners of a domain
exactly when the alternating sums of its values at the darts of the diagram are those. -/
theorem hasCornerJumps_iff (x y : h.isFreeSystem.bordered.Generator) :
    IndexAdditivity.HasCornerJumps f x y ↔
      ∀ p : (stageSystem γ b (stageBase C H ρ w)).crossings, (p : Capped C H) ∈ outer C H →
        h.dartValue G f (p, 0) - h.dartValue G f (p, 1) + h.dartValue G f (p, 2) -
            h.dartValue G f (p, 3) =
          x.1.indicator 1 (h.side.symm p) - y.1.indicator 1 (h.side.symm p) := by
  constructor
  · intro hc p hp
    obtain ⟨Ψ, hΨ, hax, hq⟩ := h.exists_quarters G hf p hp
    obtain ⟨Ψ', hΨ', hax', he⟩ := hc _ (h.side_symm_mem p.2 hp)
    rw [← he, ← CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero hΨ hΨ'
      hax hax', CornerChart.alternatingSum, hq, hq, hq, hq]
    rfl
  · intro hc q hq
    obtain ⟨hne, hqc⟩ := h.side_mem_crossings hq
    obtain ⟨Ψ, hΨ, hax, hv⟩ := h.exists_quarters G hf ⟨_, hqc⟩ (h.side.map_source hne)
    have hback : h.side.symm (h.side q) = q := h.side.left_inv hne
    refine ⟨Ψ, hback ▸ hΨ, hax, ?_⟩
    have := hc ⟨_, hqc⟩ (h.side.map_source hne)
    rw [show h.side.symm ((⟨_, hqc⟩ : (stageSystem γ b (stageBase C H ρ w)).crossings) :
      Capped C H) = q from hback] at this
    rw [CornerChart.alternatingSum, hv, hv, hv, hv]
    exact this

end FurtherProofs.BorderedNice.IsBased

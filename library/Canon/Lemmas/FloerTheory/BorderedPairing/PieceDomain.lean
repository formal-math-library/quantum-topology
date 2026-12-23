/-
The domains of one piece read from the domains of a surface that contains it.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Connectivity
import Canon.Lemmas.BorderedFloer.Gluing.Restrict
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.FloerTheory.BorderedPairing.ChartTransfer

/-!
# The domain of a piece

A surface that contains a bordered diagram outside a disc about its puncture reads a function on
its regions as one on the regions of the diagram.  The corners, the point measures and the values
in the sectors at the puncture are kept.

## Main definitions

* `FloerTheory.BorderedPairing.IsPieceOf`: a holomorphic piece of a surface with two sets of curves.
* `FloerTheory.BorderedPairing.pieceDomain`: the function on the diagram.

## Main results

* `FloerTheory.BorderedPairing.IsPieceOf.alternatingSum_eq`: the corners are kept.
* `FloerTheory.BorderedPairing.IsPieceOf.pointMeasureAt_eq`: the point measures are kept.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z) {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The diagram outside the disc of radius `1/2` is holomorphically a piece of the surface, its
two sets of curves the traces of two sets there. -/
structure IsPieceOf (e : OpenPartialHomeomorph H.Surface Y) (L U : Set Y) : Prop where
  /-- The outside of the disc is in the piece. -/
  mem_source : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ∈ e.source
  /-- The α-curves are the trace of the first set. -/
  mem_lower : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ L ↔ x ∈ H.alphaSet)
  /-- The β-circles are the trace of the second set. -/
  mem_upper : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ U ↔ x ∈ H.betaSet)
  /-- The piece is holomorphic. -/
  holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source
  /-- So is its inverse. -/
  holomorphic_symm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target

open Classical in
/-- A function of the surface on the regions of a piece, zero on the curves. -/
def pieceDomain (e : OpenPartialHomeomorph H.Surface Y) (f : Y → ℤ) (a : H.Surface) : ℤ :=
  if a ∈ H.alphaSet ∪ H.betaSet then 0 else restrictDomain H e f a

variable {H} {e : OpenPartialHomeomorph H.Surface Y} {L U : Set Y} {f : Y → ℤ}

omit [ChartedSpace ℂ Y] in
/-- The domain of a piece is zero on the curves. -/
theorem pieceDomain_eq_zero {a : H.Surface} (ha : a ∈ H.alphaSet ∪ H.betaSet) :
    pieceDomain H e f a = 0 :=
  if_pos ha

omit [ChartedSpace ℂ Y] in
/-- Off the curves it reads the pushed point. -/
theorem pieceDomain_apply {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    pieceDomain H e f a = f (e (radialPush H a)) :=
  if_neg ha

omit [ChartedSpace ℂ Y] in
/-- Outside the disc it reads the point itself. -/
theorem pieceDomain_of_notMem {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet)
    (hd : a ∉ H.endChart.symm '' ball 0 (1 / 2)) : pieceDomain H e f a = f (e a) := by
  rw [pieceDomain_apply ha, radialPush_of_notMem H hd]

variable (H) in
/-- The closed disc of radius `1/2` at the puncture is closed. -/
theorem isClosed_disc : IsClosed (H.endChart.symm '' closedBall (0 : ℂ) (1 / 2)) :=
  ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono (by
      rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num)))).isClosed

/-- A crossing lies outside the chart at the puncture. -/
theorem notMem_source_of_crossing {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    p ∉ H.endChart.source := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
  exact disjoint_left.1 (H.circle_spec.1 j).2 hj

variable (H) in
/-- The middle of a sector is outside the disc. -/
theorem sectorPoint_notMem_disc (j : Fin (4 * k + 1)) :
    H.sectorPoint j ∉ H.endChart.symm '' ball 0 (1 / 2) := by
  simp only [AnalyticBorderedDiagram.sectorPoint]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact halfPoint_notMem H _

omit [ChartedSpace ℂ Y] in
/-- The sectors are read at their middles. -/
theorem pieceDomain_sectorPoint (j : Fin (4 * k + 1)) :
    pieceDomain H e f (H.sectorPoint j) = f (e (H.sectorPoint j)) :=
  pieceDomain_of_notMem (H.sectorPoint_notMem j) (sectorPoint_notMem_disc H j)

namespace IsPieceOf

variable (he : IsPieceOf H e L U)
include he

/-- A crossing of the piece goes to a crossing. -/
theorem mem_crossing {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) : e p ∈ L ∩ U :=
  have hd := notMem_disc H (notMem_source_of_crossing hp) (ball_subset_ball (by norm_num))
  ⟨(he.mem_lower p hd).2 hp.1, (he.mem_upper p hd).2 hp.2⟩

/-- The domain of a piece is constant on the regions. -/
theorem pieceDomain_eq_on_regions
    (hf : ∀ y ∉ L ∪ U, ∀ z ∈ connectedComponentIn (L ∪ U)ᶜ y, f z = f y) :
    ∀ a ∉ H.alphaSet ∪ H.betaSet, ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a,
      pieceDomain H e f b = pieceDomain H e f a := by
  intro a ha b hb
  have hb' : b ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hb
  rw [pieceDomain_apply ha, pieceDomain_apply hb']
  exact hf _ (restrict_notMem H e he.mem_lower he.mem_upper ha) _
    (push_mem_component H e he.mem_source he.mem_lower he.mem_upper ha hb)

variable [RiemannSurface Y]

/-- A straightening chart at a crossing of the piece has one at the image whose quarters read the
same values. -/
theorem exists_chart {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet)
    {Ψ : OpenPartialHomeomorph H.Surface ℂ} (hΨ : IsStraightening 1 p Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ H.alphaSet ↔ (Ψ x).im = 0) ∧ (x ∈ H.betaSet ↔ (Ψ x).re = 0))
    (hf : ∀ y ∉ L ∪ U, ∀ z ∈ connectedComponentIn (L ∪ U)ᶜ y, f z = f y) :
    ∃ Ψ' : OpenPartialHomeomorph Y ℂ, IsStraightening 1 (e p) Ψ' ∧
      (∀ y ∈ Ψ'.source, (y ∈ L ↔ (Ψ' y).im = 0) ∧ (y ∈ U ↔ (Ψ' y).re = 0)) ∧
      ∀ j, pieceDomain H e f (quadrantPoint (CornerChart.onUniv Ψ) j) =
        f (quadrantPoint (CornerChart.onUniv Ψ') j) := by
  set O := (H.endChart.symm '' closedBall (0 : ℂ) (1 / 2))ᶜ
  have hd : ∀ x ∈ O, x ∉ H.endChart.symm '' ball 0 (1 / 2) := fun x hx h =>
    hx (image_mono ball_subset_closedBall h)
  have hpO : p ∈ O :=
    notMem_disc H (notMem_source_of_crossing hp) (closedBall_subset_ball (by norm_num))
  obtain ⟨Ψ', hΨ', hax', hq⟩ := exists_straightening_image e he.holomorphic he.holomorphic_symm
    (isClosed_disc H).isOpen_compl (fun x hx => he.mem_source x (hd x hx))
    (fun x hx => he.mem_lower x (hd x hx)) (fun x hx => he.mem_upper x (hd x hx)) hpO hΨ hax
  exact ⟨Ψ', hΨ', hax', quadrantPoint_eq_of_transfer (he.pieceDomain_eq_on_regions hf) hf
    (fun x hx hx' => pieceDomain_of_notMem hx' (hd x hx))
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
    (CornerChart.isCrossingChart_onUniv hΨ'.target_eq hΨ'.mem_source hΨ'.map_self hax') hq⟩

/-- **The corners are kept**: the alternating sums in positive charts agree. -/
theorem alternatingSum_eq {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet)
    {Ψ : OpenPartialHomeomorph H.Surface ℂ} (hΨ : IsStraightening 1 p Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ H.alphaSet ↔ (Ψ x).im = 0) ∧ (x ∈ H.betaSet ↔ (Ψ x).re = 0))
    {Φ : OpenPartialHomeomorph Y ℂ} (hΦ : IsStraightening 1 (e p) Φ)
    (hax' : ∀ y ∈ Φ.source, (y ∈ L ↔ (Φ y).im = 0) ∧ (y ∈ U ↔ (Φ y).re = 0))
    (hf : ∀ y ∉ L ∪ U, ∀ z ∈ connectedComponentIn (L ∪ U)ᶜ y, f z = f y) :
    CornerChart.alternatingSum (pieceDomain H e f) (CornerChart.onUniv Ψ) =
      CornerChart.alternatingSum f (CornerChart.onUniv Φ) := by
  obtain ⟨Ψ', hΨ', haxΨ', hq⟩ := he.exists_chart hp hΨ hax hf
  rw [← CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero hΨ' hΦ
    haxΨ' hax']
  simp only [CornerChart.alternatingSum, hq]

/-- **The point measures are kept.** -/
theorem pointMeasureAt_eq {d : ℕ} {a b : Fin d → Set Y} (ha : curveUnion a = L)
    (hb : curveUnion b = U) {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet)
    (hf : ∀ y ∉ L ∪ U, ∀ z ∈ connectedComponentIn (L ∪ U)ᶜ y, f z = f y) :
    pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
      (pieceDomain H e f) p = pointMeasureAt a b f (e p) := by
  obtain ⟨Ψ, hΨ, hax⟩ := exists_straightening H hp
  obtain ⟨Ψ', hΨ', hax', hq⟩ := he.exists_chart hp hΨ hax hf
  rw [pointMeasureAt_eq_sum (a := fun _ : Fin 1 => H.alphaSet) (b := fun _ : Fin 1 => H.betaSet)
      (iUnion_const _) (iUnion_const _) (he.pieceDomain_eq_on_regions hf)
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax),
    pointMeasureAt_eq_sum ha hb hf
      (CornerChart.isCrossingChart_onUniv hΨ'.target_eq hΨ'.mem_source hΨ'.map_self hax'),
    Finset.sum_congr rfl fun j _ => hq j]

end IsPieceOf

end FloerTheory.BorderedPairing

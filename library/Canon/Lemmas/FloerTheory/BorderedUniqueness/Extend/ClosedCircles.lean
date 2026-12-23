/-
The circles of a bordered diagram closed by the peripheral circle.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.PeripheralGluing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Cap
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# The circles of the diagram closed by the peripheral circle

In the capped surface of a bordered diagram with torus boundary the α-circles and the glued arcs
are one family and the β-circles with the collar the other, numbered as in the code closed by the
peripheral circle.  The collar is that circle.  The surface is later capped off at two points:
one in the direction of the basepoint on the side of the diagram, the other on the side of the
cap.  The rest keeps out of a small disc at the first and of the side of the cap off the lower
circles.

## Main definitions

* `FloerTheory.BorderedUniqueness.Extend.closedLower`, `closedUpper`: the two families.
* `FloerTheory.BorderedUniqueness.Extend.sidePoint`: the point on the side of the diagram.
* `FloerTheory.BorderedUniqueness.Extend.keptSet`: the part that is kept when capping off.
* `FloerTheory.BorderedUniqueness.Extend.sideDisc`: a coordinate disc about the point.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.exists_radius`: the small disc.
* `FloerTheory.BorderedUniqueness.Extend.range_subset_keptSet`: the circles are kept.
-/

open scoped Manifold ContDiff
open Set Metric Function Manifold3 HeegaardFloer BorderedFloer BorderedFloer.Gluing
  FloerTheory.BorderedUniqueness.CodeSquare
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar outer capSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable (H : AnalyticBorderedDiagram torusCircle)

/-- The lower family: the α-circles and the glued arcs. -/
def closedLower (i : Fin (H.alphaCount + 2)) : Circle → GluedSurface cap H :=
  lowerCircle cap H (Sum.map (Sum.elim Sum.inr Fin.elim0) id (closeLower.symm i))

/-- The upper family: the β-circles and the collar. -/
def closedUpper (j : Fin (H.alphaCount + 2)) : Circle → GluedSurface cap H :=
  Sum.elim (fun j => right cap H ∘ upperCircles H j) (fun _ => collar H) (closeUpper.symm j)

/-- The point on the side of the diagram at the radius `3/4` in the direction of the basepoint. -/
def sidePoint : GluedSurface cap H :=
  right cap H (H.endChart.symm (3 / 4))

/-- The coordinate disc of radius `ε` about this point. -/
def sideDisc (ε : ℝ) (z : ℂ) : GluedSurface cap H :=
  right cap H (H.endChart.symm (3 / 4 + (ε : ℂ) * z))

/-- What is kept: all but the side of the cap off the lower circles and the small open disc. -/
def keptSet (ε : ℝ) : Set (GluedSurface cap H) :=
  ((capSide H \ circleSet (lowerCircle cap H)) ∪
    right cap H '' (H.endChart.symm '' ball (3 / 4) ε))ᶜ

theorem range_upperCircles_subset (j : Fin (H.alphaCount + 1)) :
    range (upperCircles H j) ⊆ H.betaSet :=
  iUnion_range_upperCircles H ▸ subset_iUnion (fun j => range (upperCircles H j)) j

theorem notMem_source_of_mem_betaSet {y : H.Surface} (hy : y ∈ H.betaSet) :
    y ∉ H.endChart.source := by
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
  exact beta_notMem H j s

theorem right_mem_outer_of_notMem {y : H.Surface} (hy : y ∉ H.endChart.source) :
    right cap H y ∈ outer H :=
  ⟨y, notMem_disc H hy (closedBall_subset_ball (by norm_num)), rfl⟩

theorem iUnion_closedLower : (⋃ i, range (closedLower H i)) = circleSet (lowerCircle cap H) := by
  refine subset_antisymm (iUnion_subset fun i => subset_iUnion
    (fun i => range (lowerCircle cap H i)) _) (iUnion_subset fun x => ?_)
  rcases x with (i | i) | s
  · exact i.elim0
  · intro p hp
    exact mem_iUnion.2 ⟨closeLower (.inl (.inl i)), by simpa [closedLower] using hp⟩
  · intro p hp
    exact mem_iUnion.2 ⟨closeLower (.inr s), by simpa [closedLower] using hp⟩

theorem iUnion_closedUpper :
    (⋃ j, range (closedUpper H j)) = right cap H '' H.betaSet ∪ range (collar H) := by
  refine subset_antisymm (iUnion_subset fun j => ?_) (union_subset ?_ ?_)
  · unfold closedUpper
    rcases closeUpper.symm j with j | j
    · exact subset_union_of_subset_left ((range_comp _ _).trans_subset
        (image_mono (range_upperCircles_subset H j))) _
    · exact subset_union_right
  · rw [← iUnion_range_upperCircles, image_iUnion]
    exact iUnion_subset fun j p hp => mem_iUnion.2
      ⟨closeUpper (.inl j), by simpa [closedUpper, range_comp] using hp⟩
  · exact fun p hp => mem_iUnion.2 ⟨closeUpper (.inr 0), by simpa [closedUpper] using hp⟩

theorem closedLower_spec :
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (closedLower H i)) ∧
      Pairwise fun i i' => Disjoint (range (closedLower H i)) (range (closedLower H i')) := by
  refine ⟨fun i => (lowerCircle_spec cap H).1 _, (lowerCircle_spec cap H).2.comp_of_injective ?_⟩
  refine (Sum.map_injective.2 ⟨?_, injective_id⟩).comp closeLower.symm.injective
  rintro (a | a) (b | b) h <;> first | exact a.elim0 | exact b.elim0 | simp_all

/-- The β-circles are on the side of the diagram, so off the collar. -/
theorem disjoint_collar (j : Fin (H.alphaCount + 1)) :
    Disjoint (range (collar H)) (range (right cap H ∘ upperCircles H j)) :=
  disjoint_left.2 fun _ ⟨u, hu⟩ ⟨t, ht⟩ => Nice.collar_notMem_outer H u ((hu.trans ht.symm) ▸
    right_mem_outer_of_notMem H (notMem_source_of_mem_betaSet H
      (range_upperCircles_subset H j (mem_range_self t))))

theorem closedUpper_spec :
    (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (closedUpper H j)) ∧
      Pairwise fun j j' => Disjoint (range (closedUpper H j)) (range (closedUpper H j')) := by
  have hinj : Injective fun j : Fin (H.alphaCount + 1) =>
      (Sum.inr (j.cast (add_comm _ _)) : Fin cap.genus ⊕ Fin H.genus) :=
    Sum.inr_injective.comp (finCongr (add_comm H.alphaCount 1)).injective
  refine ⟨fun j => ?_, fun j j' hjj => ?_⟩
  · unfold closedUpper
    rcases closeUpper.symm j with j | j
    exacts [(upperCircle_spec cap H).1 (.inr _), Nice.isSmoothEmbedding_collar H]
  · have hne := closeUpper.symm.injective.ne hjj
    simp only [closedUpper]
    revert hne
    generalize closeUpper.symm j = x
    generalize closeUpper.symm j' = x'
    rcases x with x | x <;> rcases x' with x' | x' <;> intro hne
    · exact (upperCircle_spec cap H).2 (hinj.ne fun e => hne (congrArg _ e))
    · exact (disjoint_collar H x).symm
    · exact disjoint_collar H x'
    · exact absurd (congrArg Sum.inr (Subsingleton.elim (α := Fin 1) x x')) hne

/-- The lower family crosses the upper one. -/
theorem closed_crosses (i j : Fin (H.alphaCount + 2)) (s t : Circle)
    (h : closedLower H i s = closedUpper H j t) :
    ((starRingEnd ℂ) (velocity (closedLower H i) s) * velocity (closedUpper H j) t).im ≠ 0 := by
  revert h
  unfold closedLower closedUpper
  rcases closeUpper.symm j with j | j <;> intro h
  · exact crosses cap H _ (.inr (j.cast (add_comm _ _))) s t h
  · exact Nice.crosses_collar H _ s t h

/-- **The small disc** at the radius `3/4` misses the curves of the diagram. -/
theorem exists_radius : ∃ ε ∈ Ioo (0 : ℝ) (1 / 16),
    Disjoint (H.endChart.symm '' closedBall (3 / 4) (2 * ε)) (H.alphaSet ∪ H.betaSet) := by
  have hball : closedBall (3 / 4 : ℂ) (1 / 8) ⊆ ball 0 1 :=
    closedBall_subset_ball' (by norm_num [dist_eq_norm])
  have hclosed : IsClosed (H.alphaSet ∪ H.betaSet) :=
    (DomainFiniteness.isClosed_alphaSet H).union (DomainFiniteness.isClosed_betaSet H)
  have h0 : (3 / 4 : ℂ) ∈ ball (0 : ℂ) 1 := hball (mem_closedBall_self (by norm_num))
  have hne : H.endChart.symm (3 / 4) ∉ H.alphaSet ∪ H.betaSet := by
    rw [DomainFiniteness.symm_mem_curves_iff H h0 (by norm_num)]
    rintro ⟨q, hq⟩
    rw [show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num] at hq
    have he : Complex.exp ((H.angle q : ℂ) * Complex.I) = 1 := by
      push_cast at hq
      linear_combination -(4 / 3 : ℂ) * hq
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
    have hθ : H.angle q = n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    obtain ⟨hlo, hhi⟩ := H.angle_spec.2 q
    rw [hθ] at hlo hhi
    have h1 : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have h2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    norm_cast at h1 h2
    omega
  have hct : (3 / 4 : ℂ) ∈ H.endChart.target := mem_endChart_target H (mem_ball_zero_iff.1 h0)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
    ((H.endChart.continuousAt_symm hct).preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hne))
  refine ⟨min (δ / 4) (1 / 32), ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hzc
  exact hδs (closedBall_subset_ball (by linarith [min_le_left (δ / 4) (1 / 32)]) hz) hzc

variable {H} {ε : ℝ}

/-- The small disc is in the chart, outside the radius `5/8`. -/
theorem norm_mem_of_mem_closedBall (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {z : ℂ}
    (hz : z ∈ closedBall (3 / 4 : ℂ) (2 * ε)) : ‖z‖ ∈ Ioo (5 / 8 : ℝ) (7 / 8) := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h := abs_le.1 ((abs_norm_sub_norm_le z (3 / 4 : ℂ)).trans hz)
  rw [show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num] at h
  exact ⟨by linarith [hε.2], by linarith [hε.2]⟩

theorem disc_notMem (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {z : ℂ}
    (hz : z ∈ closedBall (3 / 4 : ℂ) (2 * ε)) :
    H.endChart.symm z ∉ H.endChart.symm '' closedBall 0 (1 / 2) := by
  obtain ⟨h1, h2⟩ := norm_mem_of_mem_closedBall hε hz
  have ht := mem_endChart_target H (h2.trans (by norm_num))
  rw [Nice.mem_disc_iff H (H.endChart.map_target ht) (by norm_num), H.endChart.right_inv ht,
    not_le]
  linarith

theorem smallDisc_subset_outer (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    right cap H '' (H.endChart.symm '' closedBall (3 / 4) (2 * ε)) ⊆ outer H := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨_, disc_notMem hε hz, rfl⟩

theorem ball_subset_closedBall_two (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    ball (3 / 4 : ℂ) ε ⊆ closedBall (3 / 4) (2 * ε) :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hε.1]))

theorem isOpen_capSide : IsOpen (capSide H) := by
  have h : capSide H = ((right cap H ''
      (H.endChart.symm '' ball 0 (1 / 2))ᶜ) : Set (GluedSurface cap H))ᶜ := by
    ext p
    refine not_congr ⟨?_, ?_⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨u, rfl⟩)
      · exact ⟨y, fun h => hy (image_mono ball_subset_closedBall h), rfl⟩
      · exact ⟨_, (Nice.halfCircle_spec H u).2.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact Nice.right_mem_outer_or_collar H hy
  rw [h]
  exact ((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball (by
    rw [H.endChart.symm_source, H.endChart_spec.2.2.1]
    exact ball_subset_ball (by norm_num))).isClosed_compl.isCompact.image_of_continuousOn
      ((right cap H).continuousOn.mono fun _ hy => mem_piece' cap H hy)).isClosed.isOpen_compl

theorem isClosed_keptSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) : IsClosed (keptSet H ε) := by
  refine (IsOpen.union ?_ ?_).isClosed_compl
  · rw [← iUnion_closedLower]
    exact isOpen_capSide.sdiff (isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((closedLower_spec H).1 i).isEmbedding.continuous).isClosed)
  · refine (right cap H).isOpen_image_of_subset_source
      (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz => ?_) ?_
    · exact mem_endChart_target H
        ((norm_mem_of_mem_closedBall hε (ball_subset_closedBall_two hε hz)).2.trans (by norm_num))
    · rintro _ ⟨z, hz, rfl⟩
      exact Nice.outside_subset_source H (disc_notMem hε (ball_subset_closedBall_two hε hz))

theorem range_collar_subset_keptSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    range (collar H) ⊆ keptSet H ε := by
  rintro _ ⟨u, rfl⟩ (h | h)
  · exact h.1 (.inr ⟨u, rfl⟩)
  · exact Nice.collar_notMem_outer H u
      (smallDisc_subset_outer hε (image_mono (image_mono (ball_subset_closedBall_two hε)) h))

theorem right_image_betaSet_subset_keptSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16))
    (hd : Disjoint (H.endChart.symm '' closedBall (3 / 4) (2 * ε)) (H.alphaSet ∪ H.betaSet)) :
    right cap H '' H.betaSet ⊆ keptSet H ε := by
  rintro _ ⟨y, hy, rfl⟩ (h | ⟨x, ⟨z, hz, rfl⟩, hxy⟩)
  · exact h.1 (.inl (right_mem_outer_of_notMem H (notMem_source_of_mem_betaSet H hy)))
  · have := (right cap H).injOn
      (Nice.outside_subset_source H (disc_notMem hε (ball_subset_closedBall_two hε hz)))
      (Nice.outside_subset_source H (notMem_disc H (notMem_source_of_mem_betaSet H hy)
        (closedBall_subset_ball (by norm_num)))) hxy
    exact disjoint_left.1 hd ⟨z, ball_subset_closedBall_two hε hz, this⟩ (.inr hy)

/-- **The circles are kept.** -/
theorem range_subset_keptSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16))
    (hd : Disjoint (H.endChart.symm '' closedBall (3 / 4) (2 * ε)) (H.alphaSet ∪ H.betaSet)) :
    circleSet (lowerCircle cap H) ⊆ keptSet H ε ∧
      right cap H '' H.betaSet ∪ range (collar H) ⊆ keptSet H ε := by
  refine ⟨?_, union_subset (right_image_betaSet_subset_keptSet hε hd)
    (range_collar_subset_keptSet hε)⟩
  rintro p hp (h | ⟨x, ⟨z, hz, rfl⟩, rfl⟩)
  · exact h.2 hp
  · exact disjoint_left.1 hd ⟨z, ball_subset_closedBall_two hε hz, rfl⟩
      (.inl ((right_mem_lower_iff cap H fun h => disc_notMem hε (ball_subset_closedBall_two hε hz)
        (image_mono ball_subset_closedBall h)).1 hp))

theorem sidePoint_notMem_keptSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    sidePoint H ∉ keptSet H ε :=
  not_not_intro (.inr ⟨_, ⟨3 / 4, mem_ball_self hε.1, rfl⟩, rfl⟩)

theorem gluedBasepoint_notMem_keptSet : gluedBasepoint cap H ∉ keptSet H ε :=
  not_not_intro (.inl (Nice.gluedBasepoint_mem H))

end FloerTheory.BorderedUniqueness.Extend

end

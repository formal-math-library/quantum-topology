import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Export.Surgery.FingerMove
import Canon.Lemmas.Topology.PermuteComponents
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMove

/-!
# Finger moves

The proofs push the line of a beta circle in a chart onto the graph of a finger, for systems of
curves given by the sets of their points; which circle is moved, and that the others are kept, is
left to the condition that the curves are unchanged near all points outside the chart.  The official
finger move names the circle that is moved and says what becomes of each circle.  They agree for all
systems whose beta circles are disjoint closed curves on a Hausdorff surface.

## Main results

* `Published2.Links.HeegaardDiagram.exists_fingerChart_iff`: the charts for a finger move agree.
* `Published2.Links.HeegaardDiagram.isFingered_iff`: the moves agree.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.HeegaardDiagram

open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H H' : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  {α β α' β' : Fin m → Circle → S} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {j : Fin m}

/-- A smooth chart is positive in the sense of the proofs exactly if it preserves the orientation at
all of its points in the official sense. -/
theorem isPositiveChart_iff : IsPositiveChart o e ↔ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S ∧
    ∀ x ∈ e.source,
      (Manifold.Orientation.ofOther o).PreservesAt (Manifold.Orientation.euclidean 2) e x := by
  refine and_congr Iff.rfl (forall₂_congr fun x _ => ?_)
  rw [Manifold.Orientation.preservesAt_iff_other]
  have h : (Manifold.Orientation.euclidean 2).toFun (e x) = euclideanOrientation 2 :=
    congrArg (fun p : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) => p.orient (e x))
      (Manifold.Orientation.toOther_euclidean 2)
  rw [h]
  rfl

/-- A finger chart of the proofs is a chart for the official finger move of one of the circles: the
line of the moved circle lies in one of the beta circles. -/
theorem exists_isFingerChart [T2Space S] (hα : ∀ i, range (α i) = H.alpha i)
    (hβ : ∀ i, range (β i) = H.beta i) (hc : ∀ i, Continuous (β i))
    (hd : Pairwise (Disjoint on H.beta)) (c : H.FingerChart o) :
    ∃ j, Export.IsFingerChart (Manifold.Orientation.ofOther o) α β (range H.base) j c.chart := by
  have hL : IsPreconnected (c.chart.symm '' {v | v 1 = 0}) := by
    refine (Convex.isPreconnected ?_).image _ c.continuous_symm.continuousOn
    intro v hv w hw a b _ _ _
    simp_all
  have hsub : c.chart.symm '' {v | v 1 = 0} ⊆ ⋃ i, H.beta i := by
    rintro _ ⟨v, hv, rfl⟩
    exact (c.beta_iff _ (c.symm_mem_source v)).2 (by rw [c.apply_symm]; exact hv)
  have h0 : c.chart.symm 0 ∈ c.chart.symm '' {v | v 1 = 0} := mem_image_of_mem _ (by simp)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub h0)
  have hsubj := hL.subset_of_subset_iUnion_of_isClosed
    (fun i => hβ i ▸ (isCompact_range (hc i)).isClosed) hd hsub ⟨_, h0, hj⟩
  refine ⟨j, (isPositiveChart_iff.1 c.isPositive).1, (isPositiveChart_iff.1 c.isPositive).2,
    c.target_eq, disjoint_right.2 (forall_mem_range.2 c.base_notMem), fun x hx => ?_,
    fun x hx i => ?_⟩
  · rw [← c.alpha_iff x hx, Manifold3.circleSet, alphaUnion, iUnion_congr hα]
  · rw [hβ]
    have key : c.chart x 1 = 0 → x ∈ H.beta j := fun h =>
      hsubj ⟨c.chart x, h, c.chart.left_inv hx⟩
    constructor
    · intro h
      have h1 := (c.beta_iff x hx).1 (mem_iUnion.2 ⟨i, h⟩)
      exact ⟨by_contra fun hij => disjoint_left.1 (hd hij) h (key h1), h1⟩
    · rintro ⟨rfl, h⟩
      exact key h

/-- A chart for the official finger move is a finger chart of the proofs. -/
theorem exists_fingerChart (hα : ∀ i, range (α i) = H.alpha i) (hβ : ∀ i, range (β i) = H.beta i)
    (he : Export.IsFingerChart (Manifold.Orientation.ofOther o) α β (range H.base) j e) :
    ∃ c : H.FingerChart o, c.chart = e := by
  refine ⟨⟨e, isPositiveChart_iff.2 ⟨he.mem_maximalAtlas, he.preservesAt⟩, he.target_eq,
    fun i hi => disjoint_left.1 he.disjoint hi (mem_range_self i), fun x hx => ?_, fun x hx => ?_⟩,
    rfl⟩
  · rw [← he.mem_alpha_iff x hx, Manifold3.circleSet, alphaUnion, iUnion_congr hα]
  · simp only [betaUnion, ← hβ, mem_iUnion, he.mem_beta_iff x hx, exists_eq_left]

/-- **Charts for a finger move.** On a Hausdorff surface with disjoint beta circles `β`, a chart
belongs to a finger chart of the proofs exactly if it is a chart for the official finger move of one
of the circles `β` across the circles `α` that avoids the base points. -/
theorem exists_fingerChart_iff [T2Space S] (hα : ∀ i, range (α i) = H.alpha i)
    (hβ : ∀ i, range (β i) = H.beta i) (hc : ∀ i, Continuous (β i))
    (hd : Pairwise (Disjoint on H.beta)) : (∃ c : H.FingerChart o, c.chart = e) ↔
      ∃ j, Export.IsFingerChart (Manifold.Orientation.ofOther o) α β (range H.base) j e := by
  constructor
  · rintro ⟨c, rfl⟩
    exact exists_isFingerChart hα hβ hc hd c
  · rintro ⟨j, he⟩
    exact exists_fingerChart hα hβ he

/-- A line that leaves every compact part of a finger chart, and lies in a compact set, comes near a
point outside the chart. -/
theorem exists_frequently_line (c : H.FingerChart o) {B : Set S} (hB : IsCompact B)
    (hline : ∀ x : ℝ, c.chart.symm !₂[x, 0] ∈ B) :
    ∃ z ∉ c.chart.source, ∃ᶠ y in 𝓝 z, ∃ x : ℝ, 2 ≤ x ∧ y = c.chart.symm !₂[x, 0] := by
  obtain ⟨z, -, hz⟩ := hB.exists_mapClusterPt (f := atTop) (u := fun x : ℝ => c.chart.symm !₂[x, 0])
    (tendsto_principal.2 (Eventually.of_forall hline))
  refine ⟨z, fun hs => ?_, frequently_iff.2 fun {U} hU => ?_⟩
  · have hU : c.chart.source ∩ c.chart ⁻¹' {v | v 0 < c.chart z 0 + 1} ∈ 𝓝 z :=
      (c.chart.isOpen_inter_preimage
        (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)).mem_nhds
        ⟨hs, mem_preimage.2 (lt_add_one (c.chart z 0))⟩
    obtain ⟨x, ⟨-, hx⟩, hx'⟩ :=
      ((hz.frequently hU).and_eventually (eventually_ge_atTop (c.chart z 0 + 1))).exists
    rw [mem_preimage, c.apply_symm] at hx
    exact hx'.not_gt hx
  · obtain ⟨x, hx, hx'⟩ := ((hz.frequently hU).and_eventually (eventually_ge_atTop 2)).exists
    exact ⟨_, hx, x, hx', rfl⟩

/-- The graph of the finger lies in the circle that was moved. -/
theorem image_graph_subset [T2Space S] {c : H.FingerChart o} (hf : c.IsFingered H')
    (hj : ∀ x ∈ c.chart.source, ∀ i, x ∈ H.beta i ↔ i = j ∧ c.chart x 1 = 0)
    (hc : IsCompact (H.beta j)) (hc' : ∀ i, IsClosed (H'.beta i))
    (hd' : Pairwise (Disjoint on H'.beta)) :
    c.chart.symm '' {q | q 1 = Export.fingerHeight (q 0)} ⊆ H'.beta j := by
  have hG : IsPreconnected (c.chart.symm '' {q | q 1 = Export.fingerHeight (q 0)}) := by
    have h : {q : EuclideanSpace ℝ (Fin 2) | q 1 = Export.fingerHeight (q 0)} =
        range fun x : ℝ => !₂[x, fingerProfile x] := by
      ext q
      constructor
      · intro hq
        exact ⟨q 0, by ext i; fin_cases i; exacts [rfl, hq.symm]⟩
      · rintro ⟨x, rfl⟩
        rfl
    rw [h]
    refine (isPreconnected_range ?_).image _ c.continuous_symm.continuousOn
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_id, contDiff_fingerProfile.continuous]
  have hsub : c.chart.symm '' {q | q 1 = Export.fingerHeight (q 0)} ⊆ ⋃ i, H'.beta i := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hf.beta_iff _ (c.symm_mem_source q)).2 (by rw [c.apply_symm]; exact hq)
  obtain ⟨z, hz, hzy⟩ := exists_frequently_line c hc fun x =>
    (hj _ (c.symm_mem_source _) j).2 ⟨rfl, by simp [c.apply_symm]⟩
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := (hzy.and_eventually (hf.eventually_beta_iff z hz)).exists
  refine hG.subset_of_subset_iUnion_of_isClosed hc' hd' hsub
    ⟨_, mem_image_of_mem _ ?_, (hy j).2 ((hj _ (c.symm_mem_source _) j).2 ⟨rfl, ?_⟩)⟩
  · exact (fingerProfile_eq_zero (x := x) (by nlinarith)).symm
  · simp [c.apply_symm]

/-- A system fingered in the sense of the proofs is the result of the official finger move. -/
theorem isFingerMove_of_isFingered [T2Space S] {c : H.FingerChart o} (hf : c.IsFingered H')
    (hc : ∀ i, IsCompact (H.beta i)) (hc' : ∀ i, IsClosed (H'.beta i))
    (hd' : Pairwise (Disjoint on H'.beta)) (hα : ∀ i, range (α i) = H.alpha i)
    (hβ : ∀ i, range (β i) = H.beta i) (hα' : ∀ i, range (α' i) = H'.alpha i)
    (hβ' : ∀ i, range (β' i) = H'.beta i)
    (he : Export.IsFingerChart (Manifold.Orientation.ofOther o) α β (range H.base) j c.chart) :
    Export.IsFingerMove (Manifold.Orientation.ofOther o) α β (range H.base) j c.chart α' β' := by
  have hj : ∀ x ∈ c.chart.source, ∀ i, x ∈ H.beta i ↔ i = j ∧ c.chart x 1 = 0 := fun x hx i => by
    rw [← hβ, he.mem_beta_iff x hx]
  have hG := image_graph_subset hf hj (hc j) hc' hd'
  have hout : ∀ x ∉ c.chart.source, ∀ i, x ∈ H'.beta i ↔ x ∈ H.beta i := fun x hx i =>
    (hf.eventually_beta_iff x hx).self_of_nhds i
  have hin : ∀ x ∈ c.chart.source, ∀ i, x ∈ H'.beta i →
      x ∈ c.chart.symm '' {q | q 1 = Export.fingerHeight (q 0)} := fun x hx i hi =>
    ⟨c.chart x, (hf.beta_iff x hx).1 (mem_iUnion.2 ⟨i, hi⟩), c.chart.left_inv hx⟩
  refine ⟨he, fun i => by rw [hα, hα', hf.alpha_eq], fun i hij => ?_, ?_⟩
  · rw [hβ, hβ']
    ext x
    by_cases hx : x ∈ c.chart.source
    · exact iff_of_false (fun h => disjoint_left.1 (hd' hij) h (hG (hin x hx i h)))
        fun h => hij ((hj x hx i).1 h).1
    · exact hout x hx i
  · rw [hβ, hβ']
    ext x
    by_cases hx : x ∈ c.chart.source
    · exact ⟨fun h => Or.inr (hin x hx j h), fun h => h.elim (fun h => absurd hx h.2) fun h => hG h⟩
    · rw [hout x hx j]
      refine ⟨fun h => Or.inl ⟨h, hx⟩, fun h => h.elim And.left ?_⟩
      rintro ⟨q, -, rfl⟩
      exact absurd (c.symm_mem_source q) hx

/-- The result of the official finger move is fingered in the sense of the proofs. -/
theorem isFingered_of_isFingerMove [T2Space S] {c : H.FingerChart o} (hb : H'.base = H.base)
    (hα : ∀ i, range (α i) = H.alpha i) (hβ : ∀ i, range (β i) = H.beta i)
    (hα' : ∀ i, range (α' i) = H'.alpha i) (hβ' : ∀ i, range (β' i) = H'.beta i)
    (he : Export.IsFingerMove (Manifold.Orientation.ofOther o) α β (range H.base) j c.chart α' β') :
    c.IsFingered H' := by
  have hj : ∀ x ∈ c.chart.source, ∀ i, x ∈ H.beta i ↔ i = j ∧ c.chart x 1 = 0 := fun x hx i => by
    rw [← hβ, he.mem_beta_iff x hx]
  have hne : ∀ i, i ≠ j → H'.beta i = H.beta i := fun i hi => by
    rw [← hβ, ← hβ', he.range_beta i hi]
  have hin : ∀ x ∈ c.chart.source,
      (x ∈ H'.beta j ↔ c.chart x 1 = fingerProfile (c.chart x 0)) := fun x hx => by
    rw [← hβ', he.range_moved]
    constructor
    · rintro (h | ⟨q, hq, rfl⟩)
      · exact absurd hx h.2
      · rw [c.apply_symm]
        exact hq
    · exact fun h => Or.inr ⟨c.chart x, h, c.chart.left_inv hx⟩
  refine ⟨funext fun i => by rw [← hα, ← hα', he.range_alpha], hb, fun x hx => ?_, fun z hz => ?_⟩
  · rw [← hin x hx]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, h⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    by_cases hij : i = j
    · exact hij ▸ hi
    · rw [hne i hij] at hi
      exact absurd ((hj x hx i).1 hi).1 hij
  · have hK : IsCompact (c.chart.symm '' Metric.closedBall 0 3) :=
      (isCompact_closedBall _ _).image c.continuous_symm
    have hzK : z ∉ c.chart.symm '' Metric.closedBall 0 3 := by
      rintro ⟨q, -, rfl⟩
      exact hz (c.symm_mem_source q)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy i
    by_cases hij : i = j
    · subst hij
      by_cases hys : y ∈ c.chart.source
      · rw [hin y hys, hj y hys i, and_iff_right rfl]
        have hn : 9 < c.chart y 0 ^ 2 + c.chart y 1 ^ 2 := by
          have h3 : 3 < ‖c.chart y‖ := not_le.1 fun h =>
            hy ⟨c.chart y, mem_closedBall_zero_iff.2 h, c.chart.left_inv hys⟩
          have h2 := EuclideanSpace.real_norm_sq_eq (c.chart y)
          rw [Fin.sum_univ_two] at h2
          nlinarith
        rcases le_or_gt (49 / 25) (c.chart y 0 ^ 2) with h | h
        · rw [fingerProfile_eq_zero h]
        · have h0 := (fingerProfile_mem_Icc (c.chart y 0)).1
          have h2 := fingerProfile_le_two (c.chart y 0)
          refine iff_of_false (fun h' => ?_) fun h' => ?_ <;> rw [h'] at hn <;> nlinarith
      · rw [← hβ', ← hβ, he.range_moved]
        refine ⟨fun h => h.elim And.left ?_, fun h => Or.inl ⟨h, hys⟩⟩
        rintro ⟨q, -, rfl⟩
        exact absurd (c.symm_mem_source q) hys
    · rw [hne i hij]

/-- **Finger moves.** Let `H` and `H'` be systems of curves on a Hausdorff surface, with the circles
`α`, `β` and `α'`, `β'`, the beta circles of each system being pairwise disjoint. In a chart `e` the
system `H'` is `H` fingered in the sense of the proofs exactly if it has the same base points and is
the result of the official finger move of one of the circles `β` in the chart `e`. -/
theorem isFingered_iff [T2Space S] (hα : ∀ i, range (α i) = H.alpha i)
    (hβ : ∀ i, range (β i) = H.beta i) (hα' : ∀ i, range (α' i) = H'.alpha i)
    (hβ' : ∀ i, range (β' i) = H'.beta i) (hc : ∀ i, Continuous (β i))
    (hc' : ∀ i, Continuous (β' i)) (hd : Pairwise (Disjoint on H.beta))
    (hd' : Pairwise (Disjoint on H'.beta)) :
    (∃ c : H.FingerChart o, c.chart = e ∧ c.IsFingered H') ↔ H'.base = H.base ∧
      ∃ j, Export.IsFingerMove (Manifold.Orientation.ofOther o) α β (range H.base) j e α' β' := by
  constructor
  · rintro ⟨c, rfl, hf⟩
    obtain ⟨j, hj⟩ := exists_isFingerChart hα hβ hc hd c
    exact ⟨hf.base_eq, j, isFingerMove_of_isFingered hf
      (fun i => hβ i ▸ isCompact_range (hc i))
      (fun i => hβ' i ▸ (isCompact_range (hc' i)).isClosed) hd' hα hβ hα' hβ' hj⟩
  · rintro ⟨hb, j, hj⟩
    obtain ⟨c, rfl⟩ := exists_fingerChart hα hβ hj.toIsFingerChart
    exact ⟨c, rfl, isFingered_of_isFingerMove hb hα hβ hα' hβ' hj⟩

end Published2.Links.HeegaardDiagram

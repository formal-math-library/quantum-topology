/-
Lines from disc to disc join the boxes of a flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.GenericDiscs
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortActions
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.SmallBoxes
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Insides
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Thin

/-!
# Lines that join boxes

On a connected manifold the discs of a flow whose orbits all come to discs are joined by lines. A
line along which a flattened one-form is not closed is kept when the field is changed in thin boxes.

## Main results

* `FurtherProofs.TautFoliation.RimField.FlowDiscs.HasHits.eqvGen`: lines join the discs
* `FurtherProofs.TautFoliation.IsFlattened.tendsto_of_isLine`: a line that is kept
* `FurtherProofs.TautFoliation.IsFlattened.isJoinedIn`: the boxes are joined
-/

noncomputable section

open Canon Canon.MorseDynamics Filter Function Set Topology
open FurtherProofs.TautFoliation.RimField FurtherProofs.TautFoliation.RimField.FlowBoxes
open scoped ContDiff Manifold

namespace FurtherProofs.TautFoliation

namespace RimField.FlowDiscs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {N : ℕ} {D : FlowDiscs M N} {i j : Fin N}

omit [CompactSpace M] in
/-- The orbits near one that comes to the inside of a disc come there, too. -/
theorem eventually_exists_flow_mem {x : M} {t : ℝ} (h : D.flow t x ∈ D.openDisc i) :
    ∀ᶠ y in 𝓝 x, ∃ s, D.flow s y ∈ D.openDisc i := by
  obtain ⟨u, hu, hu'⟩ := exists_between D.halfHeight_pos
  have h1 := eventually_flow_mem_openDisc h (u := u) (by rwa [abs_of_pos hu]) hu.ne'
  rw [← D.isFlow.map_add] at h1
  have hc : Continuous (D.flow (u + t)) :=
    D.isFlow.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [hc.continuousAt.eventually h1] with y ⟨a, _, _, hy⟩
  exact ⟨-a + (u + t), by rwa [D.isFlow.map_add]⟩

/-- Two discs that meet one orbit in their insides are joined by lines. -/
theorem eqvGen_of_flow_mem {x : M} {a b : ℝ} (ha : D.flow a x ∈ D.openDisc i)
    (hb : D.flow b x ∈ D.openDisc j) :
    Relation.EqvGen (fun k l => ∃ x t, D.IsLine k l x t) i j := by
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
    ((eventually_exists_flow_mem ha).and (eventually_exists_flow_mem hb))
  obtain ⟨y, hy, hgen⟩ := dense_setOf_mem_openDisc (D := D) |>.inter_open_nonempty V hVo ⟨x, hxV⟩
  obtain ⟨⟨s, hs⟩, t, ht⟩ := hV y hy
  rcases le_total s t with h | h
  · exact Relation.EqvGen.reflTransGen_le_eqvGen _ _ _
      (reflTransGen_of_flow_mem h hs ht fun u _ k => hgen u k)
  · exact .symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _
      (reflTransGen_of_flow_mem h ht hs fun u _ k => hgen u k))

/-- **Lines join the discs** of a flow on a connected manifold all whose orbits come to discs. -/
theorem HasHits.eqvGen [ConnectedSpace M] (h : D.HasHits) (i j : Fin N) :
    Relation.EqvGen (fun k l => ∃ x t, D.IsLine k l x t) i j := by
  set A : Set M := {x | ∃ k t, Relation.EqvGen (fun k l => ∃ x t, D.IsLine k l x t) i k ∧
    D.flow t x ∈ D.openDisc k}
  have hpoint : ∀ k, ∃ x, D.flow 0 x ∈ D.openDisc k := fun k =>
    ⟨D.planePoint k 0, by rw [D.isFlow.map_zero]; exact mem_openDisc_iff.2 ⟨0, by simp, rfl⟩⟩
  have hA : IsClopen A := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_), isOpen_iff_mem_nhds.2
      fun x ⟨k, t, hk, ht⟩ => (eventually_exists_flow_mem ht).mono fun y ⟨s, hs⟩ => ⟨k, s, hk, hs⟩⟩
    obtain ⟨t, -, k, hk⟩ := (h x).1
    filter_upwards [eventually_exists_flow_mem hk] with y ⟨s, hs⟩ ⟨l, u, hl, hu⟩
    exact hx ⟨k, t, hl.trans _ _ _ (eqvGen_of_flow_mem hu hs), hk⟩
  obtain ⟨x, hx⟩ := hpoint i
  obtain ⟨y, hy⟩ := hpoint j
  obtain ⟨k, t, hk, ht⟩ := (hA.eq_univ ⟨x, i, 0, .refl _, hx⟩).symm.subset (mem_univ y)
  exact hk.trans _ _ _ (eqvGen_of_flow_mem ht hy)

end RimField.FlowDiscs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {N : ℕ} {B : FlowBoxes M N} {i j : Fin N}
  {l l₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : ℝ}

omit [T2Space M] in
/-- Where a flattened one-form is not closed, a box is met within the unit cylinder of its model. -/
theorem IsFlattened.norm_coord_lt (h : IsFlattened B.toFlowDiscs l l₁ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s) {x : M} (hx : x ∈ (B.chart i).source)
    (h2 : |B.chart i x 2| ≤ B.halfHeight)
    (h1 : B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 ≤ 1 + s)
    (h0 : Manifold.extDeriv (𝓡 3) l₁ x ≠ 0) :
    B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 < 1 - s ∧ ‖(B.coord i x).1‖ < 1 := by
  have h3 : B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 < 1 - s := by
    by_contra! h3
    exact h0 (h.extDeriv_eq_zero i x hx h2 (abs_le.2 ⟨by linarith, by linarith⟩))
  refine ⟨h3, ?_⟩
  have h4 := B.normSq_coord i x
  rw [Complex.normSq_eq_norm_sq] at h4
  have h5 := B.isThreshold.sq_lt
  have h6 := B.isThreshold.one_lt
  have h7 := B.thickness_pos
  have h8 : B.radius ^ 2 * (B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2) < 1 := by nlinarith
  nlinarith [norm_nonneg (B.coord i x).1]

/-- **A line along which a flattened one-form is not closed** meets the same source and sink when
the field is changed in the boxes. -/
theorem IsFlattened.tendsto_of_isLine (h : IsFlattened B.toFlowDiscs l l₁ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s) {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField) {y : M} {τ : ℝ}
    (hy : B.IsLine i j y τ) (hne : ∀ u ∈ Icc (3 / 4 * B.halfHeight) (τ - 3 / 4 * B.halfHeight),
      Manifold.extDeriv (𝓡 3) l₁ (B.flow u y) ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (3 / 4 * B.halfHeight) B.halfHeight) :
    Tendsto (fun u => ψ u (B.flow (τ - t) y)) atBot (𝓝 (B.point i (0, 1))) ∧
      Tendsto (fun u => ψ u (B.flow (τ - t) y)) atTop (𝓝 (B.point j (0, -1))) := by
  have hδ := B.halfHeight_pos
  have hθ := B.thickness_pos
  obtain ⟨z, hz, rfl⟩ := FlowDiscs.mem_openDisc_iff.1 hy.1
  have hτ := FlowDiscs.two_mul_halfHeight_lt (by linarith) hy.2.1.ne' hy.2.2.1
  rw [abs_of_pos hy.2.1] at hτ
  have ht0 : 0 < t := by linarith [ht.1]
  set y := B.planePoint i z
  set a := 3 / 4 * B.halfHeight
  -- between the discs the line keeps off the core
  have hcore : ∀ u ∈ Icc a (τ - a), B.flow u y ∉ closure B.core := fun u hu hc => by
    obtain ⟨k, p, hp, hpx⟩ := B.exists_of_mem_closure_core hc
    have hpb := B.mem_box_of_level_le hp
    have hk := hpx ▸ B.point_mem_source k hpb
    have hlev : level (toPlane (B.coord k (B.flow u y))) ≤ 1 + 2 * B.thickness := by
      rwa [← hpx, B.coord_point k hpb]
    set q := B.chart k (B.flow u y)
    have h2 : (B.radius * q 0) * (B.radius * q 0) + (B.radius * q 1) * (B.radius * q 1) +
      (2 / B.halfHeight * q 2) ^ 2 ≤ 1 + 2 * B.thickness := hlev
    have h3 : q 0 ^ 2 + q 1 ^ 2 ≤ B.radius ^ 2 * (q 0 ^ 2 + q 1 ^ 2) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ B.isThreshold.one_lt.le)
    have h4 : |q 2| < a := by
      have h5 : (2 / B.halfHeight * q 2) ^ 2 < (3 / 2) ^ 2 := by nlinarith [sq_nonneg (q 0)]
      have h6 := abs_lt_of_sq_lt_sq h5 (by norm_num)
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hδ] at h6
      simp only [a]
      linarith
    refine hy.flow_notMem_insides (a := a) (by simp only [a]; linarith) hu ⟨k, hk, ?_, h4⟩
    have h5 := (h.norm_coord_lt hs hB hk (by simp only [a] at h4; linarith)
      (by linarith [sq_nonneg (2 / B.halfHeight * q 2)]) (hne u hu)).1
    linarith
  have hopen : ∀ u ∈ Icc a (τ - a), ∀ᶠ x in 𝓝 (B.flow u y), x ∉ B.core := fun u hu => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hcore u hu)] with x hx h
    exact hx (subset_closure h)
  have ha : a ∈ Icc a (τ - a) := ⟨le_rfl, by simp only [a]; linarith⟩
  have hτt : τ - t ∈ Icc a (τ - a) := ⟨by simp only [a]; linarith [ht.2], by linarith [ht.1]⟩
  have hheight : ∀ {k : Fin N} {x : M}, (B.coord k x).2 = 2 / B.halfHeight * B.chart k x 2 :=
    fun {k x} => rfl
  constructor
  · obtain ⟨h1, h2⟩ := FlowDiscs.chart_flow hy.1.1 (by linarith [hy.1.2.1])
      (by simp [hy.1.2.2, hδ.le]) (u := a) (by
        rw [hy.1.2.2, zero_add, abs_of_pos] <;> simp only [a] <;> linarith)
    have h3 : B.chart i (B.flow a y) 2 = a := by simp [h2, hy.1.2.2]
    have h4 : B.chart i (B.flow a y) 0 ^ 2 + B.chart i (B.flow a y) 1 ^ 2 < 1 := by
      rw [h2]
      simpa using hy.1.2.1
    have h5 := tendsto_source_of_norm_lt hψ i (h.norm_coord_lt hs hB h1
      (by rw [h3, abs_of_pos] <;> simp only [a] <;> linarith) (by linarith) (hne a ha)).2 (by
        have h6 : 2 / B.halfHeight * a = 3 / 2 := by
          simp only [a]
          field_simp
          norm_num
        rw [hheight, h3, h6]
        norm_num)
    rw [B.point_coord i h1] at h5
    have h6 := B.flow_eq hψ (x := B.flow a y) (s := τ - t - a) (by linarith [hτt.1])
      (fun σ hσ => by
        rw [← B.isFlow.map_add]
        exact fun h => hcore _ ⟨by linarith [hσ.1], by linarith [hσ.2, hτt.2]⟩ (subset_closure h))
      (hopen a ha) (by
        rw [← B.isFlow.map_add, sub_add_cancel]
        exact hopen _ hτt)
    rw [← B.isFlow.map_add, sub_add_cancel] at h6
    refine (h5.comp (tendsto_atBot_add_const_right atBot (τ - t - a) tendsto_id)).congr fun u => ?_
    rw [comp_apply, id, hψ.map_add, h6]
  · obtain ⟨h1, h2⟩ := FlowDiscs.chart_flow hy.2.2.1.1 (by linarith [hy.2.2.1.2.1])
      (by simp [hy.2.2.1.2.2, hδ.le]) (u := -t) (by
        rw [hy.2.2.1.2.2, zero_add, abs_neg, abs_of_pos ht0]
        exact ht.2)
    rw [← B.isFlow.map_add, neg_add_eq_sub] at h1 h2
    have h3 : B.chart j (B.flow (τ - t) y) 2 = -t := by simp [h2, hy.2.2.1.2.2]
    have h4 : B.chart j (B.flow (τ - t) y) 0 ^ 2 + B.chart j (B.flow (τ - t) y) 1 ^ 2 < 1 := by
      rw [h2]
      simpa using hy.2.2.1.2.1
    have h5 := tendsto_sink_of_norm_lt hψ j (h.norm_coord_lt hs hB h1
      (by rw [h3, abs_neg, abs_of_pos ht0]; exact ht.2) (by linarith)
      (hne _ hτt)).2 (by
        have h6 : 2 / B.halfHeight * t ≤ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
          linarith [ht.2]
        have h7 : 0 ≤ 2 / B.halfHeight * t := by positivity
        rw [hheight, h3, mul_neg]
        constructor <;> linarith)
    rwa [B.point_coord j h1] at h5

/-- **Lines along which a flattened one-form is not closed join the boxes**, each through a point of
a set that it meets under the disc where it ends. -/
theorem IsFlattened.isJoinedIn {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {B : FlowBoxes M.carrier N} {l l₁ : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsFlattened B.toFlowDiscs l l₁ s) (hs : s ≤ 1 / 2) (hB : 4 * B.thickness ≤ s)
    (hS : B.Settles) (hS' : B.reverse.Settles) (hhits : B.toFlowDiscs.HasHits)
    (hlines : ∀ i j x t, B.IsLine i j x t → ∃ y τ, B.IsLine i j y τ ∧
      ∀ u ∈ Icc (3 / 4 * B.halfHeight) (τ - 3 / 4 * B.halfHeight),
        Manifold.extDeriv (𝓡 3) l₁ (B.flow u y) ≠ 0) {P : Set M.carrier}
    (hP : ∀ i, ∀ x ∈ (B.chart i).source, B.chart i x 2 = 0 →
      B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 < 1 - s →
      (∀ t ∈ Icc (3 / 4 * B.halfHeight) B.halfHeight,
        Manifold.extDeriv (𝓡 3) l₁ (B.flow (-t) x) ≠ 0) →
        ∃ t ∈ Icc (3 / 4 * B.halfHeight) B.halfHeight, B.flow (-t) x ∈ P) :
    B.IsJoinedIn (toLinearZeroFlow hS hS') P := fun i j => by
  have hδ := B.halfHeight_pos
  refine Relation.EqvGen.mono (fun i j ⟨x, t, hx⟩ => ?_) _ _ (hhits.eqvGen i j)
  obtain ⟨y, τ, hy, hne⟩ := hlines i j x t hx
  obtain ⟨z, hz, hzy⟩ := FlowDiscs.mem_openDisc_iff.1 hy.1
  have hτ := FlowDiscs.two_mul_halfHeight_lt (D := B.toFlowDiscs) (i := i) (z := z) (by linarith)
    hy.2.1.ne' (hzy ▸ hy.2.2.1)
  rw [abs_of_pos hy.2.1] at hτ
  have hne' : ∀ t ∈ Icc (3 / 4 * B.halfHeight) B.halfHeight,
      Manifold.extDeriv (𝓡 3) l₁ (B.flow (-t) (B.flow τ y)) ≠ 0 := fun t ht => by
    rw [← B.isFlow.map_add, neg_add_eq_sub]
    exact hne _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hend : B.chart j (B.flow τ y) 0 ^ 2 + B.chart j (B.flow τ y) 1 ^ 2 < 1 - s := by
    obtain ⟨h1, h2⟩ := FlowDiscs.chart_flow hy.2.2.1.1 (by linarith [hy.2.2.1.2.1])
      (by simp [hy.2.2.1.2.2, hδ.le]) (u := -B.halfHeight) (by
        rw [hy.2.2.1.2.2, zero_add, abs_neg, abs_of_pos hδ])
    have h3 := (h.norm_coord_lt hs hB h1 (by simp [h2, hy.2.2.1.2.2, abs_of_pos hδ])
      (by rw [h2]; simpa using by linarith [hy.2.2.1.2.1, B.thickness_pos])
      (hne' _ ⟨by linarith, le_rfl⟩)).1
    rw [h2] at h3
    simpa using h3
  obtain ⟨t, ht, htP⟩ := hP j _ hy.2.2.1.1 hy.2.2.1.2.2 hend hne'
  rw [← B.isFlow.map_add, neg_add_eq_sub] at htP
  exact ⟨_, htP, h.tendsto_of_isLine hs hB (toLinearZeroFlow hS hS').isFlow hy hne ht⟩

end FurtherProofs.TautFoliation

end

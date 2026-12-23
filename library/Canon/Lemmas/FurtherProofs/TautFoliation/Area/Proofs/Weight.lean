/-
A function that grows along a flow through discs and separates the graphs of the changed flow.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.InnerParts
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Layers
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Branches
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Lines
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.OuterPieces

/-!
# The weight

Let a flow with boxes lie in the kernel of the differential of a one-form, and let this form be
flattened near the rims.  A function on the manifold with values in the unit interval is zero near
the lower graph of the changed flow and one near the upper graph.  Where the flattened form is not
closed it grows along the old flow, except on the orbits through the middle discs.

## Main results

* `FurtherProofs.TautFoliation.IsFlattened.exists_weight`: there is such a function.
-/

noncomputable section

open Set Filter Topology Complex
open Canon
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace IsModelWeight

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  {B : FlowBoxes M N} {s k : ℝ} {F : ℂ × ℝ → ℝ} (hF : IsModelWeight B.radius s k F)
include hF

theorem mem_box_of_lt {p : ℂ × ℝ} (hp : ‖p.1‖ + k < 1 ∧ p.2 ∈ Ioc (-2) k) :
    p ∈ box B.thickness := by
  have h3 := norm_nonneg p.1
  have h4 := hF.pos
  refine ⟨?_, hp.2.1.le, by linarith [hp.1, hp.2.2]⟩
  rw [normSq_eq_norm_sq]
  nlinarith [B.thickness_pos]

theorem mem_box {p : ℂ × ℝ} (hp : F p ≠ 0) : p ∈ box B.thickness :=
  hF.mem_box_of_lt ((hF.eventually_or p).resolve_left fun h => hp h.self_of_nhds)

variable [T2Space M]

/-- On the manifold the function vanishes off the lower halves of the boxes. -/
theorem eventually_onBoxes_or (x : M) : (∀ᶠ y in 𝓝 x, B.onBoxes F y = 0) ∨
    ∃ i p, B.point i p = x ∧ ‖p.1‖ + k < 1 ∧ p.2 ∈ Ioc (-2) k := by
  by_cases hx : x ∈ B.boxes
  · obtain ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    rcases hF.eventually_or p with h | h
    · exact .inl (FlowBoxes.eventually_onBoxes (x := B.point i p) (B.point_mem_source i hp)
        (by rwa [B.coord_point i hp]))
    · exact .inr ⟨i, p, rfl, h⟩
  · refine .inl ?_
    filter_upwards [FlowBoxes.isClosed_boxes.isOpen_compl.mem_nhds hx] with y hy using
      FlowBoxes.onBoxes_eq_zero (fun p => hF.mem_box) hy

variable {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField)
include hψ

/-- The function vanishes near the orbits that do not go to a sink. -/
theorem eventually_onBoxes_eq_zero {x : M} {j : Fin N} {q : ℂ × ℝ} (hq : q ∈ box B.thickness)
    (hq0 : 0 ≤ q.2) (hx : Tendsto (fun t => ψ t x) atTop (𝓝 (B.point j q))) :
    ∀ᶠ y in 𝓝 x, B.onBoxes F y = 0 := by
  rcases hF.eventually_onBoxes_or x with h | ⟨i, p, rfl, h1, h2⟩
  · exact h
  have h3 := FlowBoxes.tendsto_sink_of_add_lt hψ i (p := p) (by linarith [hF.pos]) h2.1.le
    (by linarith [h2.2])
  have h4 := congrArg Prod.snd (FlowBoxes.eq_of_point_eq hq (B.mem_box_axis (by norm_num))
    (tendsto_nhds_unique hx h3)).2
  linarith [show q.2 = -1 from h4]

/-- The function is one near the orbits in the inner parts that do not come from a source. -/
theorem eventually_onBoxes_eq_one {i j : Fin N} {p q : ℂ × ℝ} (hq : q ∈ box B.thickness)
    (hq0 : q.2 ≤ 0) (hx : Tendsto (fun t => ψ t (B.point i p)) atBot (𝓝 (B.point j q)))
    (hp : normSq p.1 ≤ B.radius ^ 2 * (1 - s)) (hp2 : p.2 ∈ Icc (-3 / 2) 2) :
    p.2 < 0 ∧ ∀ᶠ y in 𝓝 (B.point i p), B.onBoxes F y = 1 := by
  have h1 := hF.norm_add_lt p.1 hp
  have h2 := hF.pos
  have h3 : p.2 < -k := by
    by_contra! h3
    have h4 := FlowBoxes.tendsto_source_of_lt_add hψ i (p := p) (by linarith) hp2.2 (by linarith)
    have h5 := congrArg Prod.snd (FlowBoxes.eq_of_point_eq hq (B.mem_box_axis (by norm_num))
      (tendsto_nhds_unique hx h4)).2
    linarith [show q.2 = 1 from h5]
  have hb : p ∈ box B.thickness := by
    refine ⟨?_, by linarith [hp2.1], hp2.2⟩
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg p.1, B.thickness_pos]
  refine ⟨by linarith, FlowBoxes.eventually_onBoxes (B.point_mem_source i hb) ?_⟩
  rw [B.coord_point i hb]
  exact hF.eventually_eq_one p hp ⟨hp2.1, h3⟩

end IsModelWeight

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}
  {l l₀ : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s k : ℝ} {F : ℂ × ℝ → ℝ}

/-- A point of an inner part has coordinates in the model. -/
theorem exists_point_of_mem_innerParts {x : M.carrier} (hx : x ∈ B.innerParts s) : ∃ i p,
    B.point i p = x ∧ normSq p.1 ≤ B.radius ^ 2 * (1 - s) ∧ p.2 ∈ Icc (-3 / 2) (3 / 2) := by
  have hδ := B.halfHeight_pos
  obtain ⟨i, hi, h1, h2⟩ := mem_iUnion.1 hx
  refine ⟨i, B.coord i x, B.point_coord i hi, ?_, ?_⟩
  · rw [B.normSq_coord]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  · have h3 : |2 / B.halfHeight * B.chart i x 2| ≤ 3 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hδ]
      linarith
    exact ⟨by linarith [(abs_le.1 h3).1, show (B.coord i x).2 = 2 / B.halfHeight * B.chart i x 2
      from rfl], (abs_le.1 h3).2⟩

/-- On the orbits that come from a rim the form is closed until they meet an inner part, and from
there on the function is one. -/
theorem IsFlattened.eventually_or_of_rim (h : IsFlattened B.toFlowDiscs l l₀ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s)
    (hker : ∀ x (v : Space), Manifold.extDeriv (𝓡 3) l x ![B.field x, v] = 0)
    (hF : IsModelWeight B.radius s k F) {ψ : ℝ → M.carrier → M.carrier}
    (hψ : IsFlowOf ψ B.newField) {i : Fin N} {w : ℂ} (hw : ‖w‖ = 1) {x : M.carrier}
    (hx : Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (w, 0)))) :
    (∀ᶠ y in 𝓝 x, Manifold.extDeriv (𝓡 3) l₀ y = 0) ∨ ∀ᶠ y in 𝓝 x, B.onBoxes F y = 1 := by
  by_cases hno : ∀ t ≤ 0, ψ t x ∉ B.innerParts s
  · exact .inl (h.eventually_of_notMem_innerParts hs hB hker hψ hw hx hno)
  push Not at hno
  obtain ⟨T, hT, hin⟩ := hno
  obtain ⟨j, p, hpx, hp1, hp2⟩ := exists_point_of_mem_innerParts hin
  have hq := B.mem_box_rim hw
  have h1 : Tendsto (fun t => ψ t (B.point j p)) atBot (𝓝 (B.point i (w, 0))) := by
    rw [hpx]
    refine (hx.comp (tendsto_atBot_add_const_right atBot T tendsto_id)).congr fun t => ?_
    exact hψ.map_add t T x
  have h2 := (hF.eventually_onBoxes_eq_one hψ hq le_rfl h1 hp1 ⟨hp2.1, by linarith [hp2.2]⟩).1
  obtain ⟨q, hq1, hq2, hqx⟩ := FlowBoxes.exists_point_of_lower hψ j (p := p) (b := -3 / 2)
    (by linarith [hF.norm_add_lt _ hp1, hF.pos]) (by norm_num) ⟨hp2.1, h2.le⟩ (neg_nonneg.2 hT)
  rw [hpx, hψ.neg_apply] at hqx
  refine .inr (hqx ▸ (hF.eventually_onBoxes_eq_one hψ hq le_rfl (hqx ▸ hx) ?_
    ⟨hq2.1, by linarith [hq2.2]⟩).2)
  rw [normSq_eq_norm_sq] at hp1 ⊢
  exact (pow_le_pow_left₀ (norm_nonneg _) hq1 2).trans hp1

/-- Below the middle disc the function grows along the flow. -/
theorem IsModelWeight.differential_nonneg (hF : IsModelWeight B.radius s k F) {i : Fin N}
    {x : M.carrier} (hx : x ∈ (B.chart i).source) (h : (B.coord i x).2 < -k) :
    0 ≤ Manifold.differential (𝓡 3) (B.onBoxes F) x ![B.field x] := by
  rw [FlowBoxes.differential_onBoxes hF.contDiff hx]
  set p := B.coord i x
  have h1 : HasDerivAt (fun t => F (p.1, t)) (fderiv ℝ F p (0, 1)) p.2 :=
    HasFDerivAt.comp_hasDerivAt p.2 ((hF.contDiff.differentiable (by simp)) p).hasFDerivAt
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h2 := (hF.monotoneOn p.1).derivWithin_nonneg (x := p.2)
  rw [derivWithin_of_mem_nhds (Iic_mem_nhds h), h1.deriv] at h2
  have h3 : ((0 : ℂ), 2 / B.halfHeight) = (2 / B.halfHeight) • ((0 : ℂ), (1 : ℝ)) := by simp
  rw [h3, map_smul]
  exact mul_nonneg B.speed_pos.le h2

/-- Under the inner part of a disc the function grows properly at some height. -/
theorem IsModelWeight.exists_differential_pos (hF : IsModelWeight B.radius s k F) {i : Fin N}
    {x : M.carrier} (hx : x ∈ (B.chart i).source) (h2 : B.chart i x 2 = 0)
    (h : B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 ≤ 1 - s) (hs0 : 0 ≤ s) :
    ∃ t ∈ Ioo (3 / 4 * B.halfHeight) B.halfHeight, 0 < Manifold.differential (𝓡 3) (B.onBoxes F)
      (B.flow (-t) x) ![B.field (B.flow (-t) x)] := by
  have hδ := B.halfHeight_pos
  set w := (B.coord i x).1
  have hw : normSq w ≤ B.radius ^ 2 * (1 - s) := by
    rw [B.normSq_coord]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hd : ∀ u, HasDerivAt (fun t => F (w, t)) (fderiv ℝ F (w, u) (0, 1)) u := fun u =>
    HasFDerivAt.comp_hasDerivAt u ((hF.contDiff.differentiable (by simp)) (w, u)).hasFDerivAt
      ((hasDerivAt_const u w).prodMk (hasDerivAt_id u))
  obtain ⟨u, hu, h3⟩ := exists_hasDerivAt_eq_slope (fun t => F (w, t)) _
    (show (-2 : ℝ) < -3 / 2 by norm_num) (fun u _ => (hd u).continuousAt.continuousWithinAt)
    fun u _ => hd u
  have h4 : F (w, -2) = 0 := by
    rcases hF.eventually_or (w, -2) with h | h
    · exact h.self_of_nhds
    · exact absurd h.2.1 (lt_irrefl _)
  have h5 : F (w, -3 / 2) = 1 := (hF.eventually_eq_one (w, -3 / 2) hw ⟨le_rfl, by
    linarith [norm_nonneg w, hF.norm_add_lt w hw]⟩).self_of_nhds
  rw [h4, h5] at h3
  obtain ⟨h6, h7⟩ := FlowDiscs.chart_flow (u := B.halfHeight / 2 * u) hx (by linarith)
    (by simp [h2, hδ.le]) (by
      rw [h2, zero_add, abs_le]
      constructor <;> nlinarith [hu.1, hu.2])
  refine ⟨-(B.halfHeight / 2 * u), ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩, ?_⟩
  rw [neg_neg, FlowBoxes.differential_onBoxes hF.contDiff h6]
  have h8 : B.coord i (B.flow (B.halfHeight / 2 * u) x) = (w, u) := by
    rw [FlowBoxes.coord, h7]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [toModel, w, FlowBoxes.coord, h2]
    field_simp
  have h9 : ((0 : ℂ), 2 / B.halfHeight) = (2 / B.halfHeight) • ((0 : ℂ), (1 : ℝ)) := by simp
  rw [h8, h9, map_smul, h3]
  exact mul_pos B.speed_pos (by norm_num)

/-- **The weight**: a function that is zero near the lower graph of the changed flow and one near
the upper graph, and grows along the old flow where a flattened one-form is not closed, except on
the orbits through the middle discs. -/
theorem IsFlattened.exists_weight (h : IsFlattened B.toFlowDiscs l l₀ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s) (hS : B.Settles) (hS' : B.reverse.Settles) (hL : B.HasLines)
    (hL' : B.reverse.HasLines)
    (hker : ∀ x (v : Space), Manifold.extDeriv (𝓡 3) l x ![B.field x, v] = 0) :
    ∃ g : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g ∧ (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ (FlowBoxes.toLinearZeroFlow hS hS').lowGraph, ∀ᶠ y in 𝓝 x, g y = 0) ∧
      (∀ x ∈ (FlowBoxes.toLinearZeroFlow hS hS').highGraph, ∀ᶠ y in 𝓝 x, g y = 1) ∧
      (∀ p ∈ B.zerosOf 1, ∀ x,
        Tendsto (fun t => (FlowBoxes.toLinearZeroFlow hS hS').flow t x) atBot (𝓝 p) →
          ∀ᶠ y in 𝓝 x, g y = 1 ∨ ∀ v : Space, Manifold.extDeriv (𝓡 3) l₀ y ![B.newField y, v] = 0) ∧
      (∀ q ∈ B.zerosOf 2, ∀ x,
        Tendsto (fun t => (FlowBoxes.toLinearZeroFlow hS hS').flow t x) atTop (𝓝 q) →
          ∀ᶠ y in 𝓝 x, g y = 0 ∨ ∀ v : Space, Manifold.extDeriv (𝓡 3) l₀ y ![B.newField y, v] = 0) ∧
      (∀ x, (∀ t i w, ‖w‖ < 1 → (FlowBoxes.toLinearZeroFlow hS hS').flow t x ≠ B.point i (w, 0)) →
        (∀ v, Manifold.differential (𝓡 3) g x ![v] = 0) ∨ ∃ u : ℝ, 0 ≤ u ∧
          Manifold.extDeriv (𝓡 3) l₀ x = u • Manifold.extDeriv (𝓡 3) l x ∧
            0 ≤ u * Manifold.differential (𝓡 3) g x ![B.field x]) ∧
      ∀ i, ∀ x ∈ (B.chart i).source, B.chart i x 2 = 0 →
        B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 < 1 - s →
        (∀ t ∈ Icc (3 / 4 * B.halfHeight) B.halfHeight,
          Manifold.extDeriv (𝓡 3) l₀ (B.flow (-t) x) ≠ 0) →
          ∃ t ∈ Ioo (3 / 4 * B.halfHeight) B.halfHeight,
            0 < Manifold.differential (𝓡 3) g (B.flow (-t) x) ![B.field (B.flow (-t) x)] := by
  set H := FlowBoxes.toLinearZeroFlow hS hS'
  have hψ : IsFlowOf H.flow B.newField := H.isFlow
  have hH : H.HasBranchesToExtrema := FlowBoxes.hasBranchesToExtrema hS hS' hL hL'
  have hs0 : 0 < s := by linarith [B.thickness_pos]
  obtain ⟨k, F, hF⟩ := exists_isModelWeight B.isThreshold.one_lt
    (by linarith [B.isThreshold.sq_lt]) hs0 hs
  set a := B.onBoxes F
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ a := FlowBoxes.contMDiff_onBoxes hF.contDiff fun p => hF.mem_box
  have ha01 : ∀ x, a x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : ∃ i, x ∈ (B.chart i).source
    · obtain ⟨i, hi⟩ := hx
      rw [show a x = F (B.coord i x) from FlowBoxes.onBoxes_eq hi]
      exact hF.mem_Icc _
    · rw [show a x = 0 from Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun h => hx ⟨i, h⟩) _]
      norm_num
  have hlow : ∀ x ∈ H.lowGraph, ∀ᶠ y in 𝓝 x, a y = 0 := by
    rintro x (hx | ⟨q, hq, hx⟩)
    · obtain ⟨i, rfl⟩ := (B.finite_zerosOf 0).mem_toFinset.1 hx
      exact hF.eventually_onBoxes_eq_zero hψ (B.mem_box_axis (by norm_num)) (by norm_num)
        (LinearZeroFlow.tendsto_atTop_self hx)
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 ((B.finite_zerosOf 1).mem_toFinset.1 hq)
      exact hF.eventually_onBoxes_eq_zero hψ (B.mem_box_rim hw.1) le_rfl hx
  have hhigh : ∀ x ∈ H.highGraph, (∀ᶠ y in 𝓝 x, Manifold.extDeriv (𝓡 3) l₀ y = 0) ∨
      ∀ᶠ y in 𝓝 x, a y = 1 := by
    rintro x (hx | ⟨q, hq, hx⟩)
    · obtain ⟨i, rfl⟩ := (B.finite_zerosOf 3).mem_toFinset.1 hx
      exact .inr (hF.eventually_onBoxes_eq_one hψ (B.mem_box_axis (by norm_num)) (by norm_num)
        (LinearZeroFlow.tendsto_atBot_self hx) (by
          rw [normSq_zero]
          exact mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)).2
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 ((B.finite_zerosOf 2).mem_toFinset.1 hq)
      exact h.eventually_or_of_rim hs hB hker hF hψ hw.1 hx
  set U : Set M.carrier := interior {y | Manifold.extDeriv (𝓡 3) l₀ y = 0}
  have hU : U ⊆ {y | Manifold.extDeriv (𝓡 3) l₀ y = 0} := interior_subset
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (s := Uᶜ ∪ H.lowGraph) (t := H.highGraph \ interior {y | a y = 1})
    (isOpen_interior.isClosed_compl.union (LinearZeroFlow.isCompact_lowGraph hH).isClosed)
    ((LinearZeroFlow.isCompact_highGraph hH).isClosed.sdiff isOpen_interior) <| by
      rw [disjoint_left]
      rintro x (hx | hx) ⟨hx', hx1⟩
      · exact (hhigh x hx').elim (fun h => hx (mem_interior_iff_mem_nhds.2 h))
          fun h => hx1 (mem_interior_iff_mem_nhds.2 h)
      · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH) hx hx'
  have hg : ∀ x, Manifold.extDeriv (𝓡 3) l₀ x ≠ 0 →
      (fun y => 1 - (1 - a y) * (1 - χ y)) =ᶠ[𝓝 x] a := fun x hx => by
    filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ ∪ H.lowGraph from
      .inl fun h => hx (hU h)))] with y hy
    rw [hy]
    ring
  refine ⟨fun x => 1 - (1 - a x) * (1 - χ x), contMDiff_const.sub ((contMDiff_const.sub ha).mul
    (contMDiff_const.sub χ.contMDiff)), fun x => ?_, fun x hx => ?_, fun x hx => ?_,
    fun p hp x hx => ?_, fun q hq x hx => ?_, fun x hx => ?_, fun i x hx h2 hn hd => ?_⟩
  · have h1 := ha01 x
    have h2 := hχ x
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, mul_nonneg (sub_nonneg.2 h1.2)
      (sub_nonneg.2 h2.2)]
  · filter_upwards [hlow x hx, hχ0.filter_mono (nhds_le_nhdsSet
      (show x ∈ Uᶜ ∪ H.lowGraph from .inr hx))] with y h1 h2
    rw [h1, h2]
    ring
  · by_cases h1 : x ∈ interior {y | a y = 1}
    · filter_upwards [mem_interior_iff_mem_nhds.1 h1] with y h2
      rw [show a y = 1 from h2]
      ring
    · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet
        (show x ∈ H.highGraph \ interior {y | a y = 1} from ⟨hx, h1⟩))] with y h2
      rw [h2]
      ring
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hp
    by_cases hin : x ∈ B.innerParts s
    · obtain ⟨j, p, rfl, hp1, hp2⟩ := exists_point_of_mem_innerParts hin
      filter_upwards [(hF.eventually_onBoxes_eq_one hψ (B.mem_box_rim hw.1) le_rfl hx hp1
        ⟨hp2.1, by linarith [hp2.2]⟩).2] with y hy
      left
      rw [show a y = 1 from hy]
      ring
    · filter_upwards [(B.isClosed_innerParts hs0.le).isOpen_compl.mem_nhds hin] with y hy using
        .inr (h.extDeriv_newField hs hB hker hy)
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hq
    filter_upwards [hF.eventually_onBoxes_eq_zero hψ (B.mem_box_rim hw.1) le_rfl hx] with y hy
    by_cases h1 : Manifold.extDeriv (𝓡 3) l₀ y = 0
    · right
      simp [h1]
    · left
      exact (hg y h1).self_of_nhds.trans hy
  · by_cases h0 : Manifold.extDeriv (𝓡 3) l₀ x = 0
    · exact .inr ⟨0, le_rfl, by rw [h0, zero_smul], by rw [zero_mul]⟩
    rw [CechDeRham.differential_congr (hg x h0)]
    have hconst : ∀ c : ℝ, (∀ᶠ y in 𝓝 x, a y = c) →
        ∀ v, Manifold.differential (𝓡 3) a x ![v] = 0 := fun c hc v => by
      rw [CechDeRham.differential_congr (g := fun _ => c) hc, CechDeRham.differential_const]
      rfl
    rcases hF.eventually_onBoxes_or x with h1 | ⟨i, p, rfl, h1, h2⟩
    · exact .inl (hconst 0 h1)
    have h3 : p.2 < -k := by
      by_contra! h3
      obtain ⟨t, w, hw, h4⟩ := FlowBoxes.exists_middle hψ i (p := p)
        (by linarith [abs_le.2 ⟨h3, h2.2⟩])
      exact hx t i w hw h4
    have hb := hF.mem_box_of_lt ⟨h1, h2⟩
    have hi := B.point_mem_source i hb
    by_cases h4 : normSq p.1 < B.radius ^ 2 * (1 - s) ∧ -3 / 2 ≤ p.2
    · refine .inl (hconst 1 (FlowBoxes.eventually_onBoxes hi ?_))
      rw [B.coord_point i hb]
      exact hF.eventually_eq_one p h4.1.le ⟨h4.2, h3⟩
    obtain ⟨u, hu, h5⟩ := h.exists_smul (B.point i p) fun j hj h5 => by
      obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (B.disjoint hne) hj hi
      by_contra! h6
      refine h4 ⟨?_, ?_⟩
      · rw [← B.coord_point j hb, B.normSq_coord]
        exact mul_lt_mul_of_pos_left h6 (pow_pos B.radius_pos 2)
      · have h7 : 2 / B.halfHeight * B.chart j (B.point j p) 2 = p.2 :=
          congrArg Prod.snd (B.coord_point j hb)
        rw [← h7, div_mul_eq_mul_div, le_div_iff₀ B.halfHeight_pos]
        linarith [(abs_le.1 h5).1]
    exact .inr ⟨u, hu, h5, mul_nonneg hu (hF.differential_nonneg hi (by rwa [B.coord_point i hb]))⟩
  · obtain ⟨t, ht, h1⟩ := hF.exists_differential_pos hx h2 hn.le hs0.le
    refine ⟨t, ht, ?_⟩
    rwa [CechDeRham.differential_congr (hg _ (hd t (Ioo_subset_Icc_self ht)))]

end FurtherProofs.TautFoliation

end

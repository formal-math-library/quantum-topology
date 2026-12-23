/-
Passages of compact subsets of the edge through a side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Exits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FlowChart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SideTrace
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Generic

/-!
# Passages through a side

The passage of a set on the entering part of the edge is the set of the edge points where orbits
from it leave the side.  For a compact set the passage makes a compact set with the edge points
whose backward orbits stay in the side; where the set is a curve so is its passage, and if the set
misses the lines into the zeros of index one its passage keeps away from the traces of the discs
out of them.  So these sets together are traces in the sense of general position.

## Main definitions

* `Canon.Sutured.passage`

## Main results

* `Canon.Sutured.IsEdgeFlow.isCompact_backwardInside_union_passage`
* `Canon.Sutured.IsEdgeFlow.finite_passage`
* `Canon.Sutured.SideFlow.exists_traceChart_union_passage`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The points of the edge whose backward orbits reach `A` through the side. -/
def passage (h : N → ℝ) (φ : ℝ → N → N) (A : Set N) : Set N :=
  {x | h x = 0 ∧ ∃ t < 0, φ t x ∈ A ∧ ∀ u ∈ Icc t 0, 0 ≤ h (φ u x)}

variable {h s : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N} {A : Set N}

namespace IsEdgeFlow

/-- An orbit segment in the side runs inside the open side between its ends. -/
theorem pos_of_segment (hE : IsEdgeFlow h s X φ) {x : N} {a b : ℝ}
    (hin : ∀ u ∈ Icc a b, 0 ≤ h (φ u x)) {u : ℝ} (hu : u ∈ Ioo a b) : 0 < h (φ u x) := by
  refine (hin u (Ioo_subset_Icc_self hu)).lt_of_ne fun h0 => ?_
  rcases le_total (s (φ u x)) 0 with hs | hs
  · obtain ⟨r, hneg, hr⟩ := ((hE.eventually_neg_before h0.symm hs).and
      (Ioo_mem_nhdsLT (sub_neg.2 hu.1))).exists
    rw [← hE.isFlow.map_add] at hneg
    exact (hin _ ⟨by linarith [hr.1], by linarith [hr.2, hu.2]⟩).not_gt hneg
  · obtain ⟨r, hneg, hr⟩ := ((hE.eventually_neg_after h0.symm hs).and
      (Ioo_mem_nhdsGT (sub_pos.2 hu.2))).exists
    rw [← hE.isFlow.map_add] at hneg
    exact (hin _ ⟨by linarith [hr.1, hu.1], by linarith [hr.2]⟩).not_gt hneg

/-- An orbit segment in the side that ends on the edge ends where `0 < s`. -/
theorem pos_sign_of_segment (hE : IsEdgeFlow h s X φ) {x : N} (hx : h x = 0) {t : ℝ} (ht : t < 0)
    (hin : ∀ u ∈ Icc t 0, 0 ≤ h (φ u x)) : 0 < s x := by
  refine not_le.1 fun hs => ?_
  obtain ⟨u, hneg, hu⟩ := ((hE.eventually_neg_before hx hs).and (Ioo_mem_nhdsLT ht)).exists
  exact (hin u ⟨hu.1.le, hu.2.le⟩).not_gt hneg

/-- A passage and the points whose backward orbits stay in the side are disjoint. -/
theorem notMem_passage_of_backwardInside (hE : IsEdgeFlow h s X φ) (hA : ∀ y ∈ A, h y = 0) {x : N}
    (hx : x ∈ backwardInside h φ) : x ∉ passage h φ A := by
  rintro ⟨-, t, ht, htA, -⟩
  exact ((hE.pos_of_mem hx).2 t ht).ne' (hA _ htA)

/-- An orbit leaves the side at one point after it meets a given point. -/
theorem subsingleton_passage (hE : IsEdgeFlow h s X φ) {y : N} :
    (passage h φ {y}).Subsingleton := by
  rintro x ⟨hx, t, ht, hty, hin⟩ x' ⟨hx', t', ht', hty', hin'⟩
  rw [mem_singleton_iff] at hty hty'
  have key : ∀ {a b : N} {p q : ℝ}, h b = 0 → q < 0 → φ p a = y → φ q b = y →
      (∀ u ∈ Icc p 0, 0 ≤ h (φ u a)) → ¬ p < q := by
    intro a b p q hb hq hpa hqb hina hlt
    have hba : φ (p - q) a = b := by
      rw [show p - q = -q + p by ring, hE.isFlow.map_add, hpa, ← hqb, ← hE.isFlow.map_add,
        neg_add_cancel, hE.isFlow.map_zero]
    have := hE.pos_of_segment hina (u := p - q) ⟨by linarith, by linarith⟩
    rw [hba, hb] at this
    exact lt_irrefl _ this
  obtain rfl : t = t' := le_antisymm (not_lt.1 (key hx ht hty' hty hin'))
    (not_lt.1 (key hx' ht' hty hty' hin))
  have h1 := congrArg (φ (-t)) (hty.trans hty'.symm)
  rwa [← hE.isFlow.map_add, ← hE.isFlow.map_add, neg_add_cancel, hE.isFlow.map_zero,
    hE.isFlow.map_zero] at h1

/-- The passage of finitely many points is finite. -/
theorem finite_passage (hE : IsEdgeFlow h s X φ) (hA : A.Finite) : (passage h φ A).Finite :=
  (hA.biUnion fun y _ => (hE.subsingleton_passage (y := y)).finite).subset
    fun x ⟨hx, t, ht, htA, hin⟩ =>
      mem_iUnion₂.2 ⟨φ t x, htA, hx, t, ht, rfl, hin⟩

/-- A limit of passage points with bounded times is a passage point. -/
theorem mem_passage_of_mem_closure [CompactSpace N] [T2Space N] (hE : IsEdgeFlow h s X φ)
    (hA : IsClosed A) (hAs : ∀ y ∈ A, s y < 0) {x : N} (hx : x ∈ closure (passage h φ A)) {t₀ : ℝ}
    (hev : ∀ᶠ y in 𝓝 x, ∀ t < t₀, φ t y ∈ A → (∀ u ∈ Icc t 0, 0 ≤ h (φ u y)) → False) :
    x ∈ passage h φ A := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
  set C : Set (ℝ × N) := (Icc t₀ 0 ×ˢ univ) ∩
    ({p | h p.2 = 0} ∩ {p | 0 ≤ s p.2} ∩ (fun p : ℝ × N => φ p.1 p.2) ⁻¹' A ∩
      ⋂ r ∈ Icc (0 : ℝ) 1, {p : ℝ × N | 0 ≤ h (φ (r * p.1) p.2)}) with hC
  have hh := hE.side.contMDiff.continuous
  have hCc : IsCompact C := (isCompact_Icc.prod isCompact_univ).inter_right
    ((((isClosed_eq (hh.comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const (hE.contMDiff_sign.continuous.comp continuous_snd))).inter
        (hA.preimage hE.isFlow.continuous)).inter (isClosed_biInter fun r _ =>
          isClosed_le continuous_const (hh.comp (hE.isFlow.continuous.comp
            ((continuous_const.mul continuous_fst).prodMk continuous_snd)))))
  have hsub : U ∩ passage h φ A ⊆ Prod.snd '' C := by
    rintro y ⟨hyU, hy, t, ht, htA, hin⟩
    refine ⟨(t, y), ⟨⟨⟨not_lt.1 fun hlt => hU y hyU t hlt htA hin, ht.le⟩, trivial⟩,
      ⟨⟨hy, (hE.pos_sign_of_segment hy ht hin).le⟩, htA⟩, mem_iInter₂.2 fun r hr => hin _ ?_⟩, rfl⟩
    exact ⟨by nlinarith [hr.2], mul_nonpos_of_nonneg_of_nonpos hr.1 ht.le⟩
  obtain ⟨⟨t, y⟩, ⟨⟨⟨-, ht⟩, -⟩, ⟨⟨hy, hsy⟩, htA⟩, hin⟩, rfl⟩ :=
    (hCc.image continuous_snd).isClosed.closure_subset_iff.2 hsub (hUo.inter_closure ⟨hxU, hx⟩)
  have ht0 : t < 0 := ht.lt_of_ne fun e => by
    subst e
    have := hAs _ htA
    simp only [hE.isFlow.map_zero] at this
    exact this.not_ge hsy
  refine ⟨hy, t, ht0, htA, fun u hu => ?_⟩
  have := mem_iInter₂.1 hin (u / t) ⟨div_nonneg_of_nonpos hu.2 ht0.le,
    (div_le_one_of_neg ht0).2 hu.1⟩
  simpa [div_mul_cancel₀ u ht0.ne] using this

/-- The passage of a compact set on the entering part of the edge and the points whose backward
orbits stay in the side form a compact set. -/
theorem isCompact_backwardInside_union_passage [CompactSpace N] [T2Space N]
    (hE : IsEdgeFlow h s X φ) (hA : IsCompact A) (hAs : ∀ y ∈ A, s y < 0) :
    IsCompact (backwardInside h φ ∪ passage h φ A) := by
  refine hE.side.isCompact_zeros.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    (union_subset (fun x hx => hx.1) fun x hx => hx.1)
  rw [closure_union, hE.isCompact_backwardInside.isClosed.closure_eq] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  have hx0 : h x = 0 := closure_minimal (fun y hy => hy.1)
    (isClosed_eq hE.side.contMDiff.continuous continuous_const) hx
  refine or_iff_not_imp_left.2 fun hb => ?_
  obtain ⟨t₀, ht₀, hneg⟩ : ∃ t ≤ (0 : ℝ), h (φ t x) < 0 := by
    by_contra! hall
    exact hb ⟨hx0, hall⟩
  refine hE.mem_passage_of_mem_closure hA.isClosed hAs hx (t₀ := t₀) ?_
  filter_upwards [(hE.side.contMDiff.continuous.comp
    (hE.continuous_time t₀)).continuousAt.eventually (gt_mem_nhds hneg)] with y hy t ht _ hin
  exact (hin t₀ ⟨ht.le, ht₀⟩).not_gt hy

/-- Near a passage point the orbits cross the edge once near the time of the passage and are in
the open side afterwards. -/
theorem exists_window (hE : IsEdgeFlow h s X φ) {x : N} (hx : h x = 0) {t : ℝ} (ht : t < 0)
    (hin : ∀ u ∈ Icc t 0, 0 ≤ h (φ u x)) (hy : h (φ t x) = 0) (hys : s (φ t x) < 0) :
    ∃ δ > 0, t + δ < 0 ∧ ∀ᶠ z in 𝓝 x, h (φ (t - δ) z) < 0 ∧
      StrictMonoOn (fun u => h (φ u z)) (Icc (t - δ) (t + δ)) ∧
      (h z = 0 → ∀ u ∈ Ico (t + δ) 0, 0 < h (φ u z)) := by
  obtain ⟨c, -, hr⟩ := hE.rate_edge
  set R : ℝ × N → ℝ := fun q => rateAlong X h (φ q.1 q.2) with hR
  have hRc : Continuous R :=
    (contMDiff_rateAlong hE.side.contMDiff hE.contMDiff_field).continuous.comp hE.isFlow.continuous
  have hpos : 0 < R (t, x) := by
    show 0 < rateAlong X h (φ t x)
    rw [(hr _ hy).2, neg_pos]
    exact mul_neg_of_pos_of_neg (hr _ hy).1 hys
  have hneg : R (0, x) < 0 := by
    show rateAlong X h (φ 0 x) < 0
    rw [hE.isFlow.map_zero, (hr x hx).2, neg_lt_zero]
    exact mul_pos (hr x hx).1 (hE.pos_sign_of_segment hx ht hin)
  have hevp : ∀ᶠ w in 𝓝 (t, x), 0 < R w := hRc.continuousAt.eventually (lt_mem_nhds hpos)
  have hevn : ∀ᶠ w in 𝓝 ((0 : ℝ), x), R w < 0 := hRc.continuousAt.eventually (gt_mem_nhds hneg)
  rw [nhds_prod_eq] at hevp hevn
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hevp
  obtain ⟨p', hp', q', hq', hpq'⟩ := eventually_prod_iff.1 hevn
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hp
  obtain ⟨η', hη', hball'⟩ := Metric.eventually_nhds_iff.1 hp'
  set δ := min (min η η') (-t) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min (lt_min hη hη') (neg_pos.2 ht))
  have hb1 : δ < η := by linarith [min_le_left (min η η') (-t), min_le_left η η']
  have hb2 : δ < η' := by linarith [min_le_left (min η η') (-t), min_le_right η η']
  have hb3 : δ < -t := by linarith [min_le_right (min η η') (-t)]
  have hd := fun (z : N) u => hE.hasDerivAt_height z u
  have hmono : ∀ z, q z → StrictMonoOn (fun u => h (φ u z)) (Icc (t - δ) (t + δ)) := fun z hz =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u _ => (hd z u).continuousAt.continuousWithinAt) fun u hu => by
      rw [interior_Icc] at hu
      rw [(hd z u).deriv]
      exact hpq (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])) hz
  have hanti : ∀ z, q' z → StrictAntiOn (fun u => h (φ u z)) (Icc (-δ) 0) := fun z hz =>
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u _ => (hd z u).continuousAt.continuousWithinAt) fun u hu => by
      rw [interior_Icc] at hu
      rw [(hd z u).deriv]
      exact hpq' (hball' (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;>
        linarith [hu.1, hu.2])) hz
  have hh := hE.side.contMDiff.continuous
  have hstart : h (φ (t - δ) x) < 0 := by
    have := hmono x hq.self_of_nhds ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (show t - δ < t by linarith)
    simpa only [hy] using this
  have hmid : ∀ᶠ z in 𝓝 x, ∀ u ∈ Icc (t + δ) (-δ), 0 < h (φ u z) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      (hh.comp (hE.isFlow.continuous.comp (continuous_snd.prodMk continuous_fst))).continuousAt
        |>.eventually (lt_mem_nhds (hE.pos_of_segment hin ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  refine ⟨δ, hδ0, by linarith, ?_⟩
  filter_upwards [(hh.comp (hE.continuous_time (t - δ))).continuousAt.eventually
    (gt_mem_nhds hstart), hq, hq', hmid] with z hz1 hz hz' hzm
  refine ⟨hz1, hmono z hz, fun hz0 u hu => ?_⟩
  rcases le_or_gt u (-δ) with hle | hlt
  · exact hzm u ⟨hu.1, hle⟩
  · simpa [hE.isFlow.map_zero, hz0] using
      hanti z hz' ⟨hlt.le, hu.2.le⟩ ⟨by linarith, le_rfl⟩ hu.2

/-- **The passage of a curve is a curve.**  Where a set on the entering part of the edge is the
trace of a chart, near the passage of that point its passage and the points whose backward orbits
stay in the side are the trace of a chart. -/
theorem exists_traceChart_passage [CompactSpace N] [T2Space N] (hE : IsEdgeFlow h s X φ)
    (hA : ∀ y ∈ A, h y = 0) (hAs : ∀ y ∈ A, s y < 0) {x : N} (hx : h x = 0) {t : ℝ} (ht : t < 0)
    (hin : ∀ u ∈ Icc t 0, 0 ≤ h (φ u x)) (htA : φ t x ∈ A)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (hc : IsTraceChart h A c)
    (hcy : φ t x ∈ c.source) :
    ∃ e, IsTraceChart h (backwardInside h φ ∪ passage h φ A) e ∧ x ∈ e.source := by
  set y := φ t x with hy
  have hφ := hE.isFlow
  -- the chart moved to be centred
  set c' := c.transHomeomorph (Homeomorph.addRight (-c y)) with hc'
  have hcv : ∀ z, c' z = c z - c y := fun z => (sub_eq_add_neg _ _).symm
  have hca : c' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := by
    refine c'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact ((contDiff_id.add contDiff_const).contMDiff).comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hc.mem_atlas)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).comp
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun _ hu => hu
  have hc0 := (hc.mem_iff y hcy).1 htA
  have hh0 : ∀ z ∈ c'.source, c' z 0 = h z ∧ c' z 1 = c z 1 := fun z hz => by
    simp [hcv, hc.height z hz, hc0.1, hc0.2]
  have hrate : (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) c' y (X y)) 0 ≠ 0 := by
    let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) y π.differentiableAt.mdifferentiableAt
      ((MorseDynamics.mdifferentiable_chart hca).mdifferentiableAt hcy) (X y)
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (π ∘ c') y = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y :=
      Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (c'.open_source.mem_nhds hcy)
        fun z hz => (hh0 z hz).1)
    rw [h2, mfderiv_eq_fderiv (f := π), π.fderiv] at h1
    obtain ⟨k, -, hk⟩ := hE.rate_edge
    intro h0
    have h3 : rateAlong X h y = 0 := h1.trans h0
    rw [(hk y (hA y htA)).2] at h3
    exact (mul_ne_zero (hk y (hA y htA)).1.ne' (hAs y htA).ne) (neg_eq_zero.1 h3)
  obtain ⟨e, he, hxe', hex', hvert, hread⟩ :=
    exists_flowChart hφ hca hcy (by simp [hcv]) hrate (-t)
  have hback : φ (-t) y = x := by rw [hy, ← hφ.map_add, neg_add_cancel, hφ.map_zero]
  rw [hback] at hxe' hex'
  obtain ⟨δ, hδ, htδ, hwin⟩ := hE.exists_window hx ht hin (hA y htA) (hAs y htA)
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hwin
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun l => EuclideanSpace.proj l
  set g : N → ℝ := fun z => e z 1 with hg
  have hgs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g e.source :=
    (π 1).contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
  set U := (e.source ∩ (fun z => e z 2) ⁻¹' Ioo (-δ) δ) ∩ (V ∩ (backwardInside h φ)ᶜ) with hU
  have hUo : IsOpen U :=
    (((π 2).continuous.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source
      isOpen_Ioo).inter (hVo.inter hE.isCompact_backwardInside.isClosed.isOpen_compl)
  have hxU : x ∈ U := ⟨⟨hxe', by simp [hex', hδ]⟩, hxV, fun hb =>
    hE.notMem_passage_of_backwardInside hA hb ⟨hx, t, ht, htA, hin⟩⟩
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x :=
    (hgs.contMDiffAt (e.open_source.mem_nhds hxe')).mdifferentiableAt (by simp)
  have hed := MorseDynamics.mdifferentiable_chart he
  have hgapply : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v) =
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) e x v) 1 := fun v => by
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) x (π 1).differentiableAt.mdifferentiableAt
      (hed.mdifferentiableAt hxe') v
    rw [mfderiv_eq_fderiv (f := π 1), (π 1).fderiv] at h1
    exact h1
  have hgne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := (hed.mfderiv_bijective hxe').2 (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    have h1 := hgapply v
    rw [h0, hv] at h1
    exact zero_ne_one' ℝ (h1.trans (by simp))
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (h z, g z)) x) := by
    have hhd := (hE.side.contMDiff x).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hXg : rateAlong X g x = 0 := by
      refine (hgapply (X x)).trans ?_
      rw [hvert x hxe']
      simp
    have hXh : rateAlong X h x ≠ 0 := by
      obtain ⟨k, -, hk⟩ := hE.rate_edge
      rw [(hk x hx).2, neg_ne_zero]
      exact mul_ne_zero (hk x hx).1.ne' (hE.pos_sign_of_segment hx ht hin).ne'
    intro w
    obtain ⟨v, hv⟩ := surjective_mfderiv_pair hgd hhd hgne (v := X x) hXg hXh
      ((show ℝ × ℝ from w).2, (show ℝ × ℝ from w).1)
    refine ⟨v, (mfderiv_pair_apply hhd hgd v).trans ?_⟩
    have h' := (mfderiv_pair_apply hgd hhd v).symm.trans hv
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  obtain ⟨e₁, he₁, hxe₁, hsub, -, hev⟩ := exists_chart_two_functions hUo hxU
    hE.side.contMDiff.contMDiffOn (hgs.mono fun z hz => hz.1.1) hsurj
  refine ⟨e₁, ⟨he₁, fun z hz => (hev z hz).1, fun z hz => ?_⟩, hxe₁⟩
  obtain ⟨⟨hze, hz2⟩, hzV, hzb⟩ := hsub hz
  obtain ⟨hw1, hw2, hw3⟩ := hV z hzV
  obtain ⟨w, hw, hw0, hwz, -, hwg⟩ := hread z hze
  set τ := t - e z 2 with hτ
  have hτw : φ τ z = w := by
    conv_lhs => rw [← hwz]
    rw [← hφ.map_add, show τ + (-t + e z 2) = 0 by ring, hφ.map_zero]
  have hτI : τ ∈ Icc (t - δ) (t + δ) := ⟨by linarith [hz2.2], by linarith [hz2.1]⟩
  have hhw : h w = 0 := (hh0 w hw).1.symm.trans hw0
  have hwA : w ∈ A ↔ e z 1 = 0 := by
    rw [hc.mem_iff w hw, hc.height w hw, hwg, (hh0 w hw).2]
    simp [hhw]
  rw [(hev z hz).1, (hev z hz).2, mem_union, or_iff_right hzb]
  show z ∈ passage h φ A ↔ h z = 0 ∧ e z 1 = 0
  rw [← hwA]
  refine ⟨fun ⟨hz0, u, hu, huA, huin⟩ => ⟨hz0, ?_⟩, fun ⟨hz0, hwA⟩ => ⟨hz0, τ, ?_, ?_, ?_⟩⟩
  · have h1 : t - δ < u := not_le.1 fun hle =>
      (huin (t - δ) ⟨hle, by linarith⟩).not_gt hw1
    have h2 : u ≤ t + δ := not_lt.1 fun hlt => (hw3 hz0 u ⟨hlt.le, hu⟩).ne' (hA _ huA)
    rwa [← hτw, ← hw2.injOn ⟨h1.le, h2⟩ hτI
      (show h (φ u z) = h (φ τ z) by rw [hτw, hhw, hA _ huA])]
  · linarith [hτI.2]
  · rwa [hτw]
  · intro u hu
    rcases le_or_gt u (t + δ) with hle | hlt
    · have := hw2.monotoneOn hτI ⟨hτI.1.trans hu.1, hle⟩ hu.1
      simpa only [hτw, hhw] using this
    · rcases hu.2.lt_or_eq with hu0 | rfl
      · exact (hw3 hz0 u ⟨hlt.le, hu0⟩).le
      · rw [hφ.map_zero, hz0]

end IsEdgeFlow

namespace SideFlow

variable [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} (F : SideFlow o h s)

/-- The passage of a compact set from which every orbit leaves or rises above the level zero
keeps away from a point with backward orbit in the side that was below the level zero. -/
theorem notMem_closure_passage (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) (hA : IsCompact A)
    (hA0 : ∀ y ∈ A, h y = 0) (hAs : ∀ y ∈ A, s y < 0)
    (hup : ∀ y ∈ A, ∃ t, 0 ≤ t ∧ (h (φ t y) < 0 ∨ 0 < F.height (φ t y))) {x : N}
    (hx : x ∈ backwardInside h φ) {S : ℝ} (hS : S ≤ 0) (hxS : F.height (φ S x) < 0) :
    x ∉ closure (passage h φ A) := by
  have hE := F.isEdgeFlow hh hs hφ
  obtain ⟨n, hn⟩ := hA.elim_directed_cover
    (fun n : ℕ => ⋃ t ∈ Icc (0 : ℝ) n, {y | h (φ t y) < 0 ∨ 0 < F.height (φ t y)})
    (fun n => isOpen_biUnion fun t _ =>
      (isOpen_lt (hh.contMDiff.continuous.comp (hE.continuous_time t)) continuous_const).union
        (isOpen_lt continuous_const (F.contMDiff_height.continuous.comp (hE.continuous_time t))))
    (fun y hy => by
      obtain ⟨t, ht, hty⟩ := hup y hy
      exact mem_iUnion.2 ⟨⌈t⌉₊, mem_biUnion ⟨ht, Nat.le_ceil t⟩ hty⟩)
    (Monotone.directed_le fun a b hab => biUnion_subset_biUnion_left
      (Icc_subset_Icc_right (Nat.cast_le.2 hab)))
  refine fun hcl => hE.notMem_passage_of_backwardInside hA0 hx
    (hE.mem_passage_of_mem_closure hA.isClosed hAs hcl (t₀ := S - n) ?_)
  filter_upwards [(F.contMDiff_height.continuous.comp
    (hE.continuous_time S)).continuousAt.eventually (gt_mem_nhds hxS)] with y hy t ht htA hin
  obtain ⟨r, ⟨hr0, hrn⟩, hr⟩ := mem_iUnion₂.1 (hn htA)
  simp only [mem_ofPred_eq, ← hE.isFlow.map_add] at hr
  have hmem : r + t ∈ Icc t 0 := ⟨by linarith, by linarith⟩
  rcases hr with hr | hr
  · exact (hin _ hmem).not_gt hr
  · have hle : F.height (φ (r + t) y) ≤ F.height (φ S y) :=
      F.monotoneOn_height hφ (convex_Icc t 0) hin hmem ⟨by linarith, hS⟩ (by linarith)
    exact hy.not_ge (hr.le.trans hle)

/-- **Traces through a side.**  For a compact set on the entering part of the edge off the lines
into the zeros of index one, off the ends of the lines out of the zeros of index two and the
passages of the points at which it is no trace of a chart, the points whose backward orbits stay
in the side and the passage of the set are the trace of a chart. -/
theorem exists_traceChart_union_passage (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) (hA : IsCompact A)
    (hA0 : ∀ y ∈ A, h y = 0) (hAs : ∀ y ∈ A, s y < 0)
    (hAl : Disjoint A (⋃ i, exitTrace h (fun t => φ (-t)) (F.low i))) {E : Set N}
    (hchart : ∀ y ∈ A, y ∉ E → ∃ c, IsTraceChart h A c ∧ y ∈ c.source) {x : N}
    (hx : x ∈ backwardInside h φ ∪ passage h φ A)
    (hxQ : x ∉ (⋃ j, exitTrace h φ (F.high j)) ∪ passage h φ E) :
    ∃ e, IsTraceChart h (backwardInside h φ ∪ passage h φ A) e ∧ x ∈ e.source := by
  have hE := F.isEdgeFlow hh hs hφ
  rcases hx with hx | ⟨hx0, t, ht, htA, hin⟩
  swap
  · obtain ⟨c, hc, hcy⟩ :=
      hchart _ htA fun hE' => hxQ (Or.inr ⟨hx0, t, ht, hE', hin⟩)
    exact hE.exists_traceChart_passage hA0 hAs hx0 ht hin htA hc hcy
  obtain ⟨i, hxi, e, he, hxe, -, h0, hmem⟩ :=
    F.exists_chart_of_backwardInside hh hs hφ hx fun h => hxQ (Or.inl h)
  obtain ⟨S, hS, hxS⟩ := ((eventually_le_atBot (0 : ℝ)).and
    (((F.contMDiff_height.continuous.tendsto _).comp hxi.2.2).eventually
      (gt_mem_nhds (F.low_zero i).2.2))).exists
  have hup : ∀ y ∈ A, ∃ t, 0 ≤ t ∧ (h (φ t y) < 0 ∨ 0 < F.height (φ t y)) := by
    intro y hy
    by_cases hleave : ∃ t, 0 ≤ t ∧ h (φ t y) < 0
    · exact hleave.imp fun t ht => ⟨ht.1, Or.inl ht.2⟩
    push Not at hleave
    obtain ⟨j, hj, -⟩ := F.exists_chart_of_forwardInside hh hs hφ
      (show y ∈ backwardInside h fun t => φ (-t) from
        ⟨hA0 y hy, fun t ht => hleave (-t) (neg_nonneg.2 ht)⟩)
      (disjoint_left.1 hAl hy)
    obtain ⟨u, hu, huj⟩ := ((eventually_le_atBot (0 : ℝ)).and
      (((F.contMDiff_height.continuous.tendsto _).comp hj.2.2).eventually
        (lt_mem_nhds (F.high_zero j).2.2))).exists
    exact ⟨-u, neg_nonneg.2 hu, Or.inr huj⟩
  have hxc := F.notMem_closure_passage hh hs hφ hA hA0 hAs hup hx hS hxS
  have hO : IsOpen (closure (passage h φ A))ᶜ := isClosed_closure.isOpen_compl
  refine ⟨e.restr (closure (passage h φ A))ᶜ,
    ⟨restr_mem_maximalAtlas _ he hO, fun y hy => ?_, fun y hy => ?_⟩, ?_⟩
  all_goals simp only [OpenPartialHomeomorph.restr_source, hO.interior_eq] at *
  · exact h0 y hy.1
  · rw [mem_union, or_iff_left fun hp => hy.2 (subset_closure hp)]
    exact (hmem y hy.1).1
  · exact ⟨hxe, hxc⟩

end SideFlow

end FurtherProofs.RationalSurgery.Canon.Sutured

end

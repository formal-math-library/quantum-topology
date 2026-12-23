/-
The existence of heights above the leaves of a foliation with a flow atlas.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.Height
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.Measure
import Canon.Lemmas.Topology.Pseudogroup.Transversal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# The existence of heights

Finitely many charts of a flow atlas cover a compact space.  Each of them gives a segment of a line
a length that depends only on the leaves through the end points.  The height of a point above a leaf
is the sum of these lengths, with weights that are smooth functions of the leaf coordinates.

The lengths come from one measure on the line, which the changes of charts distort by at most a
constant factor.  So the lengths of a short segment in two charts are comparable, and the heights
depend on the leaf in a Lipschitz way.

## Main results

* `FurtherProofs.TautFoliation.exists_isHeight`: heights exist.
-/

open Asymptotics Filter MeasureTheory Set Topology.Pseudogroup
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Continuous functions have primitives, for a common measure, that finitely many increasing local
homeomorphisms change by at most a constant factor. -/
private theorem exists_primitives {ι : Type*} {G : Set (OpenPartialHomeomorph ℝ ℝ)}
    (hG : G.Finite) {b : ι → ℝ → ℝ} (hb : ∀ i, Continuous (b i)) (h0 : ∀ i t, 0 ≤ b i t)
    (h1 : ∀ i t, b i t ≤ 1) :
    ∃ B : ι → ℝ → ℝ, (∀ i, Continuous (B i)) ∧ (∀ i, Monotone (B i)) ∧
      (∀ i t, (∀ᶠ s in 𝓝 t, b i s = 0) → ∀ᶠ s in 𝓝 t, B i s = B i t) ∧
      (∀ i t, 0 < b i t → ∃ U ∈ 𝓝 t, StrictMonoOn (B i) U) ∧
      ∀ g ∈ G, ∀ i j, ∀ t ∈ g.source, (∃ U ∈ 𝓝 t, MonotoneOn g U) → 0 < b j t →
        (fun p => B i (g p.1) - B i (g p.2)) =O[𝓝 t ×ˢ 𝓝 t] fun p => B j p.1 - B j p.2 := by
  have : NullSingletonClass (volume : Measure ℝ).toFinite :=
    ⟨fun x => toFinite_absolutelyContinuous _ (measure_singleton x)⟩
  obtain ⟨μ, hμ, hμ', hle, C, hC⟩ := exists_forall_image_le hG.toFinset
    (volume : Measure ℝ).toFinite
  have := ((absolutelyContinuous_toFinite (volume : Measure ℝ)).trans
    (Measure.absolutelyContinuous_of_le hle)).isOpenPosMeasure
  have hint : ∀ i s t, IntervalIntegrable (b i) μ s t := fun i s t => (hb i).intervalIntegrable _ _
  have hsub : ∀ i s t, (∫ x in 0..t, b i x ∂μ) - ∫ x in 0..s, b i x ∂μ = ∫ x in s..t, b i x ∂μ :=
    fun i s t => intervalIntegral.integral_interval_sub_left (hint ..) (hint ..)
  have hmono : ∀ i, Monotone fun t => ∫ x in 0..t, b i x ∂μ := fun i s t hst => by
    rw [← sub_nonneg, hsub]
    exact intervalIntegral.integral_nonneg hst fun x _ => h0 i x
  have hconst : ∀ β s t, s ≤ t → ∫ _ in s..t, β ∂μ = β * μ.real (Ioc s t) := fun β s t hst => by
    rw [intervalIntegral.integral_const', Ioc_eq_empty_of_le hst, smul_eq_mul, measureReal_empty,
      sub_zero, mul_comm]
  -- near a point where the function is positive the integrals are not small
  have hge : ∀ i t, 0 < b i t → ∃ ε > 0, ∀ s ∈ Metric.ball t ε, ∀ s' ∈ Metric.ball t ε, s ≤ s' →
      b i t / 2 * μ.real (Ioc s s') ≤ ∫ x in s..s', b i x ∂μ := fun i t ht => by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1
      ((hb i).continuousAt.eventually (lt_mem_nhds (half_lt_self ht)))
    refine ⟨ε, hε, fun s hs s' hs' hss => ?_⟩
    rw [← hconst _ _ _ hss]
    exact intervalIntegral.integral_mono_on hss intervalIntegrable_const (hint i s s') fun x hx =>
      (h x ((convex_ball t ε).ordConnected.out hs hs' hx)).le
  refine ⟨fun i t => ∫ x in 0..t, b i x ∂μ,
    fun i => intervalIntegral.continuous_primitive (hint i) 0, hmono, fun i t ht => ?_,
    fun i t ht => ?_, fun g hg i j t ht ⟨V, hV, hgV⟩ hj => ?_⟩
  · obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 ht
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    rw [← sub_eq_zero, hsub, ← intervalIntegral.integral_zero (a := t) (b := s) (μ := μ)]
    exact intervalIntegral.integral_congr fun x hx =>
      h x ((convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hs hx)
  · obtain ⟨ε, hε, h⟩ := hge i t ht
    refine ⟨_, Metric.ball_mem_nhds t hε, fun s hs s' hs' hss => ?_⟩
    rw [← sub_pos, hsub]
    refine (mul_pos (half_pos ht) ?_).trans_le (h s hs s' hs' hss.le)
    exact ENNReal.toReal_pos ((isOpen_Ioo.measure_pos μ (nonempty_Ioo.2 hss)).trans_le
      (measure_mono Ioo_subset_Ioc_self)).ne' (measure_ne_top _ _)
  · obtain ⟨ε, hε, h⟩ := hge j t hj
    obtain ⟨δ, hδ, h'⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (g.open_source.mem_nhds ht))
    have key : ∀ s ∈ Metric.ball t ε ∩ Metric.ball t δ, ∀ s' ∈ Metric.ball t ε ∩ Metric.ball t δ,
        s ≤ s' → |(∫ x in 0..g s, b i x ∂μ) - ∫ x in 0..g s', b i x ∂μ| ≤
          C * (2 / b j t) * |(∫ x in 0..s, b j x ∂μ) - ∫ x in 0..s', b j x ∂μ| :=
      fun s hs s' hs' hss => by
      have hIcc : Icc s s' ⊆ V ∩ g.source :=
        ((convex_ball t δ).ordConnected.out hs.2 hs'.2).trans h'
      have hgs := hgV (h' hs.2).1 (h' hs'.2).1 hss
      rw [abs_sub_comm, abs_sub_comm (∫ x in 0..s, _ ∂μ), hsub, hsub,
        abs_of_nonneg (intervalIntegral.integral_nonneg hgs fun x _ => h0 i x),
        abs_of_nonneg (intervalIntegral.integral_nonneg hss fun x _ => h0 j x)]
      calc ∫ x in g s..g s', b i x ∂μ ≤ ∫ _ in g s..g s', 1 ∂μ :=
            intervalIntegral.integral_mono_on hgs (hint ..) intervalIntegrable_const
              fun x _ => h1 i x
        _ = μ.real (Ioc (g s) (g s')) := by rw [hconst _ _ _ hgs, one_mul]
        _ ≤ μ.real (g '' Ioc s s') := measureReal_mono (intermediate_value_Ioc hss
            (g.continuousOn.mono fun x hx => (hIcc hx).2))
        _ ≤ C * μ.real (Ioc s s') := by
            rw [measureReal_def, measureReal_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
            exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
              (hC g (hG.mem_toFinset.2 hg) _ fun x hx => (hIcc (Ioc_subset_Icc_self hx)).2)
        _ ≤ C * (2 / b j t) * ∫ x in s..s', b j x ∂μ := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ C.2
            rw [div_mul_eq_mul_div, le_div_iff₀ hj]
            linarith [h s hs.1 s' hs'.1 hss]
    have hW := inter_mem (Metric.ball_mem_nhds t hε) (Metric.ball_mem_nhds t hδ)
    refine .of_bound (C * (2 / b j t)) (mem_of_superset (prod_mem_prod hW hW) fun p hp => ?_)
    rcases le_total p.1 p.2 with hp' | hp'
    · exact key _ hp.1 _ hp.2 hp'
    · rw [mem_ofPred_eq, norm_sub_rev, norm_sub_rev (∫ x in 0..p.1, b j x ∂μ)]
      exact key _ hp.2 _ hp.1 hp'

variable {M : Type*} [TopologicalSpace M] {F : CodimensionFoliation 3 1 M}
  {S : Set (OpenPartialHomeomorph M (Plane × Line))}

/-- The coordinate of the line. -/
private def lineCoord : Line ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

private theorem continuousAt_snd (φ : OpenPartialHomeomorph M (Plane × Line)) {x : M}
    (hx : x ∈ φ.source) : ContinuousAt (fun x => (φ x).2 0) x :=
  lineCoord.continuous.continuousAt.comp (φ.continuousAt hx).snd

/-- The change between two charts of a flow atlas. -/
theorem IsFlowAtlas.exists_transition (hS : IsFlowAtlas F S)
    {φ ψ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hψ : ψ ∈ S) {y : M}
    (hy : y ∈ φ.source) (hy' : y ∈ ψ.source) :
    ∃ (τ : Plane → Plane) (g : OpenPartialHomeomorph ℝ ℝ), (φ y).2 0 ∈ g.source ∧
      (∃ U ∈ 𝓝 ((φ y).2 0), StrictMonoOn g U) ∧ ∀ᶠ x in 𝓝 y, (ψ x).1 = τ (φ x).1 ∧
        (ψ x).2 0 = g ((φ x).2 0) ∧ ContDiffAt ℝ ∞ τ (φ x).1 := by
  have hmem : ∀ x ∈ φ.source, x ∈ ψ.source → φ x ∈ (φ.symm.trans ψ).source := fun x hx hx' =>
    ⟨φ.map_source hx, show φ.symm (φ x) ∈ ψ.source by rwa [φ.left_inv hx]⟩
  obtain ⟨τ, g, -, -, ⟨U, hU, hg⟩, he⟩ := hS.eventually_eq φ hφ ψ hψ _ (hmem y hy hy')
  obtain ⟨k, hk, hke⟩ := eventually_snd_transition (hS.subset hφ) (hS.subset hψ) hy hy'
  have hφe := φ.continuousAt hy
  have hsource : ∀ᶠ x in 𝓝 y, x ∈ φ.source ∧ x ∈ ψ.source :=
    inter_mem (φ.open_source.mem_nhds hy) (ψ.open_source.mem_nhds hy')
  have happ : ∀ x ∈ φ.source, φ.symm.trans ψ (φ x) = ψ x := fun x hx => congrArg ψ (φ.left_inv hx)
  -- the homeomorphism `k` is the increasing map `g`
  have hgk : ∀ᶠ s in 𝓝 (φ y).2, g s = k s := by
    have h1 : ∀ᶠ p in 𝓝 (φ y), g p.2 = k p.2 := by
      rw [← φ.map_nhds_eq hy, eventually_map]
      filter_upwards [hφe.eventually he, hke, hsource] with x h2 h3 h4
      rw [← h3, ← happ x h4.1, h2]
    exact ((Continuous.prodMk_right (φ y).1).tendsto (φ y).2).eventually h1
  have hl : ∀ s : Line, lineCoord.symm (s 0) = s := lineCoord.symm_apply_apply
  refine ⟨τ, lineCoord.symm.transOpenPartialHomeomorph (k.transHomeomorph lineCoord),
    show lineCoord.symm _ ∈ k.source by rwa [hl], ?_, ?_⟩
  · refine ⟨lineCoord.symm ⁻¹' (U ∩ {s | g s = k s}), ?_, fun s hs t ht hst => ?_⟩
    · exact lineCoord.symm.continuous.continuousAt.preimage_mem_nhds
        ((hl (φ y).2).symm ▸ inter_mem hU hgk)
    · have := hg _ hs.1 _ ht.1 hst
      rwa [show g _ = _ from hs.2, show g _ = _ from ht.2] at this
  · filter_upwards [hφe.eventually he, hφe.eventually he.eventually_nhds, hke, hsource]
      with x h1 h2 h3 h4
    rw [happ x h4.1] at h1
    refine ⟨congrArg Prod.fst h1, ?_, ?_⟩
    · rw [h3]
      exact congrArg (fun s => k s 0) (hl _).symm
    obtain ⟨τ', g', h5, -, -, h6⟩ := hS.eventually_eq φ hφ ψ hψ _ (hmem x h4.1 h4.2)
    refine h5.congr_of_eventuallyEq (((Continuous.prodMk_left (φ x).2).tendsto (φ x).1).eventually
      (h2.and h6) |>.mono fun u hu => congrArg Prod.fst (hu.1.symm.trans hu.2))

/-- Over a compact set the changes between two charts are finitely many. -/
private theorem IsFlowAtlas.exists_finite_transitions (hS : IsFlowAtlas F S)
    {φ ψ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hψ : ψ ∈ S) {K : Set M}
    (hK : IsCompact K) (hφK : K ⊆ φ.source) (hψK : K ⊆ ψ.source) :
    ∃ G : Set (OpenPartialHomeomorph ℝ ℝ), G.Finite ∧ ∀ y ∈ K, ∃ g ∈ G, (φ y).2 0 ∈ g.source ∧
      (∃ U ∈ 𝓝 ((φ y).2 0), MonotoneOn g U) ∧ ∀ᶠ x in 𝓝 y, (ψ x).2 0 = g ((φ x).2 0) := by
  choose τ g hg hU hτ using fun (y : M) (hy : y ∈ K) =>
    hS.exists_transition hφ hψ (hφK hy) (hψK hy)
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover' (fun y hy => {x | (φ x).2 0 ∈ (g y hy).source ∧
      (∃ U ∈ 𝓝 ((φ x).2 0), MonotoneOn (g y hy) U) ∧
      ∀ᶠ x' in 𝓝 x, (ψ x').2 0 = g y hy ((φ x').2 0)}) fun y hy => by
    have hc := continuousAt_snd φ (hφK hy)
    obtain ⟨U, hU, h⟩ := hU y hy
    filter_upwards [hc.preimage_mem_nhds ((g y hy).open_source.mem_nhds (hg y hy)),
      hc.eventually (eventually_mem_nhds_iff.2 hU), (hτ y hy).eventually_nhds] with x h1 h2 h3
    exact ⟨h1, ⟨U, h2, h.monotoneOn⟩, h3.mono fun _ h => h.2.1⟩
  refine ⟨(fun y : K => g y y.2) '' T, T.finite_toSet.image _, fun y hy => ?_⟩
  obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 (hT hy)
  exact ⟨_, mem_image_of_mem _ hx, h⟩

/-- Cut-off functions in a chart, supported near a point. -/
private theorem exists_cutoffs [T2Space M] (φ : OpenPartialHomeomorph M (Plane × Line)) {i : M}
    (hi : i ∈ φ.source) {P : Set M} (hP : P.Finite) :
    ∃ (a : Plane → ℝ) (b : ℝ → ℝ) (K : Set M), (ContDiff ℝ ∞ a ∧ (∀ q, 0 ≤ a q) ∧
      a =ᶠ[𝓝 (φ i).1] 1) ∧ (Continuous b ∧ (∀ t, 0 ≤ b t) ∧ (∀ t, b t ≤ 1) ∧ b ((φ i).2 0) = 1) ∧
      (IsCompact K ∧ K ⊆ φ.source ∧ K ∩ P ⊆ {i}) ∧ ∀ x ∈ φ.source, x ∉ K →
        a =ᶠ[𝓝 (φ x).1] 0 ∨ b =ᶠ[𝓝 ((φ x).2 0)] 0 := by
  have hW : φ.target ∩ φ.symm ⁻¹' (P \ {i})ᶜ ∈ 𝓝 ((φ i).1, (φ i).2) :=
    inter_mem (φ.open_target.mem_nhds (φ.map_source hi)) <|
      (φ.continuousAt_symm (φ.map_source hi)).preimage_mem_nhds <| by
        rw [φ.left_inv hi]
        exact hP.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let a : ContDiffBump (φ i).1 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨b, hbV, hbc, hb, hb01, hb1⟩ := exists_contDiff_tsupport_subset (n := 0)
    (show lineCoord.symm ⁻¹' V ∈ 𝓝 ((φ i).2 0) from
      lineCoord.symm.continuous.continuousAt.preimage_mem_nhds
        ((lineCoord.symm_apply_apply (φ i).2).symm ▸ hV))
  have hK : tsupport a ×ˢ (lineCoord ⁻¹' tsupport b) ⊆ φ.target ∩ φ.symm ⁻¹' (P \ {i})ᶜ :=
    (Set.prod_mono (a.tsupport_eq.trans_subset hrU) fun s hs => by
      simpa using hbV hs).trans hUV
  refine ⟨a, b, φ.symm '' (tsupport a ×ˢ (lineCoord ⁻¹' tsupport b)),
    ⟨a.contDiff, fun _ => a.nonneg, a.eventuallyEq_one⟩,
    ⟨hb.continuous, fun t => (hb01 ⟨t, rfl⟩).1, fun t => (hb01 ⟨t, rfl⟩).2, hb1⟩, ⟨?_, ?_, ?_⟩,
    fun x hx hxK => ?_⟩
  · exact (a.hasCompactSupport.isCompact.prod
      (lineCoord.isCompact_preimage.2 hbc.isCompact)).image_of_continuousOn
        (φ.continuousOn_symm.mono fun z hz => (hK hz).1)
  · rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hK hz).1
  · rintro _ ⟨⟨z, hz, rfl⟩, hp⟩
    exact of_not_not fun h => (hK hz).2 ⟨hp, h⟩
  · rw [← notMem_tsupport_iff_eventuallyEq, ← notMem_tsupport_iff_eventuallyEq, ← not_and_or]
    exact fun h => hxK ⟨φ x, h, φ.left_inv hx⟩

/-- Let `c x` be combinations of smooth functions with coefficients that rise together.  Then the
differential of `c x` at `u x` is Lipschitz in `u x` and the value `c x (u x)`. -/
private theorem isBigO_fderiv_sum {ι : Type*} {J : Finset ι} {y : M} {u : M → Plane}
    {w : ι → Plane → ℝ} {β : ι → M → ℝ} {c : M → Plane → ℝ}
    (hc : ∀ x q, c x q = ∑ i ∈ J, w i q * (β i x - β i y)) (hu : ContinuousAt u y)
    (hw : ∀ i ∈ J, ContDiffAt ℝ ∞ (w i) (u y)) (hw0 : ∀ i q, 0 ≤ w i q)
    (hβ : ∀ i ∈ J, ContinuousAt (β i) y) {j : ι} (hj : j ∈ J) (hwj : 0 < w j (u y))
    (hmono : ∀ᶠ p in 𝓝 y ×ˢ 𝓝 y, (∀ i ∈ J, β i p.1 ≤ β i p.2) ∨ ∀ i ∈ J, β i p.2 ≤ β i p.1)
    (hC : ∀ i ∈ J, (fun p => β i p.1 - β i p.2) =O[𝓝 y ×ˢ 𝓝 y] fun p => β j p.1 - β j p.2) :
    (fun p => fderiv ℝ (c p.1) (u p.1) - fderiv ℝ (c p.2) (u p.2)) =O[𝓝 y ×ˢ 𝓝 y]
      fun p => ‖u p.1 - u p.2‖ + |c p.1 (u p.1) - c p.2 (u p.2)| := by
  set T : M × M → ℝ := fun p => ‖u p.1 - u p.2‖ + |c p.1 (u p.1) - c p.2 (u p.2)|
  have huu : Tendsto (fun p : M × M => (u p.1, u p.2)) (𝓝 y ×ˢ 𝓝 y) (𝓝 (u y, u y)) :=
    nhds_prod_eq (x := u y) (y := u y) ▸ hu.tendsto.prodMap hu.tendsto
  have huT : (fun p => u p.1 - u p.2) =O[𝓝 y ×ˢ 𝓝 y] T := .of_norm_le fun p =>
    le_add_of_nonneg_right (abs_nonneg _)
  have hβ1 : ∀ i ∈ J, (fun p : M × M => β i p.2 - β i y) =O[𝓝 y ×ˢ 𝓝 y] fun _ => (1 : ℝ) :=
    fun i hi => (((hβ i hi).sub continuousAt_const).tendsto.comp tendsto_snd).isBigO_one ℝ
  -- the coefficients are Lipschitz
  have hβT : (fun p => β j p.1 - β j p.2) =O[𝓝 y ×ˢ 𝓝 y] T := by
    have h1 : (fun p => ∑ i ∈ J, w i (u p.1) * (β i p.1 - β i p.2)) =O[𝓝 y ×ˢ 𝓝 y] T := by
      have h2 : (fun p => ∑ i ∈ J, (w i (u p.1) - w i (u p.2)) * (β i p.2 - β i y))
          =O[𝓝 y ×ˢ 𝓝 y] T := .fun_sum fun i hi => by
        simpa using ((((hw i hi).hasStrictFDerivAt (by simp)).isBigO_sub.comp_tendsto huu).trans
          huT).mul (hβ1 i hi)
      have h3 : (fun p => c p.1 (u p.1) - c p.2 (u p.2)) =O[𝓝 y ×ˢ 𝓝 y] T :=
        .of_norm_le fun p => le_add_of_nonneg_left (norm_nonneg _)
      refine (h3.sub h2).congr_left fun p => ?_
      rw [hc, hc, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine .trans (.of_bound (2 / w j (u y)) ?_) h1
    filter_upwards [hmono, (((hw j hj).continuousAt.comp hu).tendsto.comp tendsto_fst).eventually
      (lt_mem_nhds (half_lt_self hwj))] with p hp h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hwj]
    have h5 : w j (u p.1) * |β j p.1 - β j p.2| ≤ |∑ i ∈ J, w i (u p.1) * (β i p.1 - β i p.2)| := by
      rcases hp with hp | hp
      · rw [abs_sub_comm, ← abs_neg (∑ i ∈ J, _), ← Finset.sum_neg_distrib]
        simp only [← mul_neg, neg_sub]
        rw [abs_of_nonneg (sub_nonneg.2 (hp j hj))]
        exact (Finset.single_le_sum (f := fun i => w i (u p.1) * (β i p.2 - β i p.1)) (fun i hi =>
          mul_nonneg (hw0 i _) (sub_nonneg.2 (hp i hi))) hj).trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.2 (hp j hj))]
        exact (Finset.single_le_sum (f := fun i => w i (u p.1) * (β i p.1 - β i p.2)) (fun i hi =>
          mul_nonneg (hw0 i _) (sub_nonneg.2 (hp i hi))) hj).trans (le_abs_self _)
    change w j (u y) / 2 < w j (u p.1) at h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (β j p.1 - β j p.2)]
  have hd : ∀ i ∈ J, ContDiffAt ℝ 1 (fderiv ℝ (w i)) (u y) := fun i hi =>
    (hw i hi).fderiv_right (by decide)
  have hT : (fun p => ∑ i ∈ J, ((β i p.1 - β i p.2) • fderiv ℝ (w i) (u p.1) +
      (β i p.2 - β i y) • (fderiv ℝ (w i) (u p.1) - fderiv ℝ (w i) (u p.2))))
        =O[𝓝 y ×ˢ 𝓝 y] T := .fun_sum fun i hi => by
    refine .add ?_ ?_
    · simpa using ((hC i hi).trans hβT).smul
        ((((hd i hi).continuousAt.comp hu).tendsto.comp tendsto_fst).isBigO_one ℝ)
    · simpa using (hβ1 i hi).smul
        ((((hd i hi).hasStrictFDerivAt one_ne_zero).isBigO_sub.comp_tendsto huu).trans huT)
  have hcd : ∀ᶠ x in 𝓝 y, fderiv ℝ (c x) (u x) =
      ∑ i ∈ J, (β i x - β i y) • fderiv ℝ (w i) (u x) := by
    have h : ∀ᶠ x in 𝓝 y, ∀ i ∈ J, DifferentiableAt ℝ (w i) (u x) := (Finset.eventually_all _).2
      fun i hi => hu.eventually ((((hw i hi).of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).eventually
        (by decide)).mono fun q h => h.differentiableAt one_ne_zero)
    filter_upwards [h] with x h
    rw [show c x = _ from funext (hc x), fderiv_fun_sum fun i hi => (h i hi).mul_const _]
    exact Finset.sum_congr rfl fun i hi => fderiv_mul_const (h i hi) _
  refine hT.congr' ?_ .rfl
  filter_upwards [prod_mem_prod hcd hcd] with p hp
  rw [show fderiv ℝ _ _ = _ from hp.1, show fderiv ℝ _ _ = _ from hp.2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by module

/-- Heights exist.  Near finitely many given points they are lengths, which are additive. -/
theorem exists_isHeight [T2Space M] [CompactSpace M] (hS : IsFlowAtlas F S) {P : Set M}
    (hP : P.Finite) : ∃ f, IsHeight S f ∧
      ∀ p ∈ P, ∀ᶠ y in 𝓝 p, ∀ᶠ x in 𝓝 y, f p x = f p y + f y x := by
  classical
  choose φ hφS hφ using hS.exists_mem_source
  choose a b K ha hb hK hab using fun i => exists_cutoffs (φ i) (hφ i) hP
  have hac : ∀ i x, x ∈ (φ i).source → ContinuousAt (fun x => a i (φ i x).1) x := fun i x hx =>
    (ha i).1.continuous.continuousAt.comp ((φ i).continuousAt hx).fst
  -- finitely many charts cover the space
  obtain ⟨I, -, hI⟩ := isCompact_univ.elim_nhds_subcover (fun i => {x | x ∈ (φ i).source ∧
      0 < a i (φ i x).1 ∧ 0 < b i ((φ i x).2 0)}) fun i _ => by
    filter_upwards [(φ i).open_source.mem_nhds (hφ i),
      (hac i i (hφ i)).eventually (lt_mem_nhds (one_pos.trans_eq (ha i).2.2.self_of_nhds.symm)),
      ((hb i).1.continuousAt.comp (continuousAt_snd _ (hφ i))).eventually
        (lt_mem_nhds (one_pos.trans_eq (hb i).2.2.2.symm))] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  choose G hG hGK using fun i j => hS.exists_finite_transitions (hφS i) (hφS j)
    ((hK i).1.inter (hK j).1) (inter_subset_left.trans (hK i).2.1)
    (inter_subset_right.trans (hK j).2.1)
  obtain ⟨B, hBc, hBm, hB0, hBs, hBG⟩ := exists_primitives
    (I.finite_toSet.biUnion fun i _ => I.finite_toSet.biUnion fun j _ => hG i j)
    (fun i => (hb i).1) (fun i => (hb i).2.1) fun i => (hb i).2.2.1
  let J : M → Finset M := fun y => {i ∈ I | y ∈ K i}
  let β : M → M → ℝ := fun i x => B i ((φ i x).2 0)
  have hJ : ∀ {y i}, i ∈ J y → i ∈ I ∧ y ∈ K i := Finset.mem_filter.1
  have hJφ : ∀ {y i}, i ∈ J y → y ∈ (φ i).source := fun hi => (hK _).2.1 (hJ hi).2
  have hJy : ∀ y, ∃ j ∈ J y, 0 < a j (φ j y).1 ∧ 0 < b j ((φ j y).2 0) := fun y => by
    obtain ⟨j, hj, h1, h2, h3⟩ := mem_iUnion₂.1 (hI (mem_univ y))
    refine ⟨j, Finset.mem_filter.2 ⟨hj, of_not_not fun h => ?_⟩, h2, h3⟩
    exact (hab j y h1 h).elim (fun h => h2.ne' h.self_of_nhds) fun h => h3.ne' h.self_of_nhds
  have hsrc : ∀ y, ∀ᶠ x in 𝓝 y, ∀ i ∈ J y, x ∈ (φ i).source := fun y =>
    (Finset.eventually_all _).2 fun i hi => (φ i).open_source.mem_nhds (hJφ hi)
  -- the difference of the heights above two leaves
  have hf : ∀ y, ∀ᶠ x in 𝓝 y, ∀ᶠ x' in 𝓝 x, ∑ i ∈ J y, a i (φ i x').1 * (β i x' - β i y) =
      ∑ i ∈ J y, a i (φ i x').1 * (β i x - β i y) +
        ∑ i ∈ J x, a i (φ i x').1 * (β i x' - β i x) := fun y => by
    have hsub : ∀ᶠ x in 𝓝 y, ∀ i ∈ I, y ∉ K i → x ∉ K i := (Finset.eventually_all _).2 fun i _ =>
      eventually_imp_distrib_left.2 fun h => (hK i).1.isClosed.isOpen_compl.mem_nhds h
    filter_upwards [hsub, hsrc y] with x h1 h2
    have h3 : ∀ᶠ x' in 𝓝 x, ∀ i ∈ J y, i ∉ J x → a i (φ i x').1 * (β i x' - β i x) = 0 :=
      (Finset.eventually_all _).2 fun i hi => eventually_imp_distrib_left.2 fun hix => by
        rcases hab i x (h2 i hi) fun h => hix (Finset.mem_filter.2 ⟨(hJ hi).1, h⟩) with h | h
        · filter_upwards [((φ i).continuousAt (h2 i hi)).fst.eventually h] with x' h'
          rw [h', Pi.zero_apply, zero_mul]
        · filter_upwards [(continuousAt_snd _ (h2 i hi)).eventually (hB0 i _ h)] with x' h'
          rw [sub_eq_zero.2 h', mul_zero]
    filter_upwards [h3] with x' h3
    rw [Finset.sum_subset (fun i hi => Finset.mem_filter.2 ⟨(hJ hi).1,
      of_not_not fun h => h1 i (hJ hi).1 h (hJ hi).2⟩) h3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the charts that cover the space in terms of another chart
  have htr : ∀ ψ ∈ S, ∀ y ∈ ψ.source, ∃ τ : M → Plane → Plane, ∃ U ∈ 𝓝 y, ∀ i ∈ J y,
      (∀ x ∈ U, (φ i x).1 = τ i (ψ x).1 ∧ ContDiffAt ℝ ∞ (τ i) (ψ x).1) ∧
      ∀ x ∈ U, ∀ x' ∈ U, (ψ x).2 0 ≤ (ψ x').2 0 ↔ (φ i x).2 0 ≤ (φ i x').2 0 :=
    fun ψ hψ y hy => by
    have : Nonempty (OpenPartialHomeomorph ℝ ℝ) := ⟨.refl ℝ⟩
    choose! τ g hg hV hτ using fun i (hi : i ∈ J y) =>
      hS.exists_transition hψ (hφS i) hy (hJφ hi)
    choose! V hV using hV
    refine ⟨τ, _, (Finset.eventually_all _).2 fun i hi => (hτ i hi).and
      ((continuousAt_snd ψ hy).preimage_mem_nhds (hV i hi).1), fun i hi => ⟨fun x hx =>
        ⟨(hx i hi).1.1, (hx i hi).1.2.2⟩, fun x hx x' hx' => ?_⟩⟩
    rw [(hx i hi).1.2.1, (hx' i hi).1.2.1]
    exact ((hV i hi).2.le_iff_le (hx i hi).2 (hx' i hi).2).symm
  refine ⟨fun y x => ∑ i ∈ J y, a i (φ i x).1 * (β i x - β i y), ⟨fun y => ?_, fun ψ hψ y hy => ?_,
    fun ψ hψ y hy => ?_, fun ψ hψ y hy => ?_⟩, fun p hp => ?_⟩
  · filter_upwards [hsrc y] with x hx
    exact tendsto_finsetSum _ fun i hi => (hac i x (hx i hi)).mul
      (((hBc i).continuousAt.comp (continuousAt_snd _ (hx i hi))).sub continuousAt_const)
  · obtain ⟨τ, U, hU, h⟩ := htr ψ hψ y hy
    have hyU := mem_of_mem_nhds hU
    filter_upwards [hU] with x hx hxy
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 : (φ i x).2 0 = (φ i y).2 0 := le_antisymm (((h i hi).2 x hx y hyU).1 (hxy ▸ le_rfl))
      (((h i hi).2 y hyU x hx).1 (hxy ▸ le_rfl))
    rw [show β i x = β i y from congrArg (B i) h1, sub_self, mul_zero]
  · obtain ⟨τ, U, hU, h⟩ := htr ψ hψ y hy
    obtain ⟨j, hj, h1, h2⟩ := hJy y
    obtain ⟨V, hV, h3⟩ := hBs j _ h2
    refine ⟨_, inter_mem hU (inter_mem ((continuousAt_snd _ (hJφ hj)).preimage_mem_nhds hV)
      ((hac j y (hJφ hj)).eventually (lt_mem_nhds h1))), fun x hx x' hx' h4 h5 => ?_⟩
    have h6 : ∀ i ∈ J y, (φ i x).2 0 < (φ i x').2 0 := fun i hi =>
      (lt_iff_lt_of_le_iff_le ((h i hi).2 x' hx'.1 x hx.1)).1 h5
    have h7 : ∀ i ∈ J y, (φ i x).1 = (φ i x').1 := fun i hi => by
      rw [((h i hi).1 x hx.1).1, ((h i hi).1 x' hx'.1).1, h4]
    refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
    · rw [h7 i hi]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hBm i (h6 i hi).le) _) ((ha i).2.1 _)
    · rw [h7 j hj]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (h3 hx.2.1 hx'.2.1 (h6 j hj)) _) hx'.2.2
  · obtain ⟨τ, U, hU, h⟩ := htr ψ hψ y hy
    obtain ⟨j, hj, h1, h2⟩ := hJy y
    have hyU := mem_of_mem_nhds hU
    have hw : ∀ i ∈ J y, ∀ x ∈ U, ContDiffAt ℝ ∞ (a i ∘ τ i) (ψ x).1 := fun i hi x hx =>
      (ha i).1.contDiffAt.comp _ ((h i hi).1 x hx).2
    obtain ⟨C, hC⟩ := (isBigO_fderiv_sum (J := J y) (w := fun i => a i ∘ τ i) (β := β)
      (fun _ _ => rfl) (ψ.continuousAt hy).fst (fun i hi => hw i hi y hyU) (fun i q => (ha i).2.1 _)
      (fun i hi => (hBc i).continuousAt.comp (continuousAt_snd _ (hJφ hi))) hj
      (by rwa [Function.comp_apply, ← ((h j hj).1 y hyU).1])
      (mem_of_superset (prod_mem_prod hU hU) fun p hp => (le_total ((ψ p.1).2 0) _).imp
        (fun h3 i hi => hBm i (((h i hi).2 _ hp.1 _ hp.2).1 h3))
        fun h3 i hi => hBm i (((h i hi).2 _ hp.2 _ hp.1).1 h3)) fun i hi => by
      obtain ⟨g, hg, h3, h4, h5⟩ := hGK j i y ⟨(hJ hj).2, (hJ hi).2⟩
      have h6 := continuousAt_snd _ (hJφ hj)
      refine ((hBG g (mem_biUnion (hJ hj).1 (mem_biUnion (hJ hi).1 hg)) i j _ h3 h4
        h2).comp_tendsto (h6.tendsto.prodMap h6.tendsto)).congr' ?_ .rfl
      filter_upwards [prod_mem_prod h5 h5] with p hp
      exact congrArg₂ (fun s t => B i s - B i t) hp.1.symm hp.2.symm).bound
    obtain ⟨V, hV, hC⟩ := eventually_prod_self_iff'.1 hC
    have hfc : ∀ x ∈ U, ∀ x', ∑ i ∈ J y, a i (φ i x).1 * (β i x' - β i y) =
        ∑ i ∈ J y, (a i ∘ τ i) (ψ x).1 * (β i x' - β i y) := fun x hx x' =>
      Finset.sum_congr rfl fun i hi => by rw [((h i hi).1 x hx).1, Function.comp_apply]
    refine ⟨fun x u => ∑ i ∈ J y, (a i ∘ τ i) u * (β i x - β i y), C, _,
      inter_mem (inter_mem hU hV) ((hf y).and (eventually_mem_nhds_iff.2 hU)),
      fun x hx => ⟨.sum fun i hi => (hw i hi x hx.1.1).mul contDiffAt_const, ?_⟩,
      fun x hx x' hx' => ?_⟩
    · filter_upwards [hx.2.1, hx.2.2] with x' h3 h4
      rw [h3, hfc x' h4]
    · rw [hfc x hx.1.1, hfc x' hx'.1.1]
      exact (hC x hx.1.2 x' hx'.1.2).trans_eq (congrArg _ (Real.norm_of_nonneg (by positivity)))
  · have h1 : ∀ᶠ x in 𝓝 p, ∀ i ∈ J p, a i (φ i x).1 = 1 :=
      (Finset.eventually_all _).2 fun i hi => by
        obtain rfl : p = i := (hK i).2.2 ⟨(hJ hi).2, hp⟩
        exact ((φ p).continuousAt (hφ p)).fst.eventually (ha p).2.2
    filter_upwards [hf p, h1.eventually_nhds] with y h2 h3
    filter_upwards [h2, h3] with x h4 h5
    rw [h4]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i hi => by rw [h5 i hi, h3.self_of_nhds i hi])

end FurtherProofs.TautFoliation

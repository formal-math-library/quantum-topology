/-
Finitely many curves made transverse to traces on the edge of a side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FunctionChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.EdgePush
import Canon.Lemmas.FurtherProofs.RationalSurgery.Skein.TwoCores.Generic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Have

/-!
# Curves in general position to the traces

Traces are a compact subset of the edge of a side which near each of its points, up to finitely
many, is the second coordinate line of a chart whose first coordinate is the height.  Small moves
along the edge inside a given open set, with any property that survives small pushes there, take
finitely many smooth curves off the exceptional points, then make them cross the traces
transversally: a translation cut off in a chart works unless its length is a critical value of the
coordinate along the curves.

## Main definitions

* `Canon.Sutured.IsTraceChart`, `Canon.Sutured.CrossesTrace`

## Main results

* `Canon.Sutured.exists_edgeMove_notMem`, `Canon.Sutured.exists_edgeMove_crosses`
* `Canon.Sutured.exists_edgeMove_generic`
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A chart whose first coordinate is `h` and in which `T` is the line where the first two
coordinates vanish. -/
structure IsTraceChart (h : N → ℝ) (T : Set N)
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) : Prop where
  mem_atlas : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N
  height : ∀ y ∈ e.source, e y 0 = h y
  mem_iff : ∀ y ∈ e.source, y ∈ T ↔ e y 0 = 0 ∧ e y 1 = 0

/-- Where the curve `a` is in `T` at the time `u`, it crosses `T` transversally in a chart of the
traces. -/
def CrossesTrace (h : N → ℝ) (T : Set N) (a : ℝ → N) (u : ℝ) : Prop :=
  a u ∈ T → ∃ e, IsTraceChart h T e ∧ a u ∈ e.source ∧ deriv (fun t => e (a t) 1) u ≠ 0

omit [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
/-- A compact set that a continuous family of maps takes into an open set at one parameter is
taken there at all parameters nearby. -/
theorem eventually_forall_mem {V X : Type*} [TopologicalSpace V] [TopologicalSpace X]
    {τ : V × X → N} (hτ : Continuous τ) {K : Set X} (hK : IsCompact K) {U : Set N}
    (hU : IsOpen U) {v₀ : V} (h0 : ∀ x ∈ K, τ (v₀, x) ∈ U) :
    ∀ᶠ v in 𝓝 v₀, ∀ x ∈ K, τ (v, x) ∈ U :=
  hK.eventually_forall_of_forall_eventually fun x hx =>
    (hU.preimage hτ).mem_nhds (h0 x hx)

variable (o : Manifold.Orientation (𝓡 3) N) {h s : N → ℝ} {ι : Type*} [Finite ι]
  {a : ι → ℝ → N} (ha : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (a k)) {J : Set ℝ} (hJ : IsCompact J)
  {O : Set N} (hO : IsOpen O) {R : (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) → Prop}
  (hR₀ : R (Diffeomorph.refl (𝓡 3) N ∞))
  (hR : ∀ Ψ, R Ψ → ∀ τ, IsPushFamily o h s O τ → ∀ᶠ v in 𝓝 0, v 0 = 0 → R (Ψ.trans (τ v)))

include ha hJ hO hR₀ hR in
/-- A move along the edge takes finitely many curves off finitely many points of the edge at
which the height is regular and `s` is not zero. -/
theorem exists_edgeMove_notMem (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hs : Continuous s)
    {Q : Set N} (hQ : Q.Finite)
    (hQe : ∀ q ∈ Q, q ∈ O ∧ s q ≠ 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h q ≠ 0) :
    ∃ Ψ, IsEdgeMove o h s Ψ ∧ R Ψ ∧ ∀ k, ∀ u ∈ J, Ψ (a k u) ∉ Q := by
  induction Q, hQ using Set.Finite.induction_on with
  | empty =>
    refine ⟨Diffeomorph.refl (𝓡 3) N ∞, ⟨?_, fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
      fun _ _ => Eventually.of_forall fun _ => rfl⟩, hR₀, fun _ _ _ => notMem_empty _⟩
    exact o.preserves_of_diffeomorph_family (fun _ => Diffeomorph.refl (𝓡 3) N ∞) contMDiff_snd
      rfl 1
  | @insert q Q _ hQ ih =>
    obtain ⟨Ψ, hΨ, hRΨ, hmiss⟩ := ih fun p hp => hQe p (mem_insert_of_mem q hp)
    obtain ⟨hqO', hsq, hdq⟩ := hQe q (mem_insert q Q)
    obtain ⟨e, he, hqe, -, -, h0⟩ := exists_chart_function hh hdq
    set O' := O ∩ (e.source ∩ {y | 0 < s q * s y}) with hO'def
    have hOo : IsOpen O' :=
      hO.inter (e.open_source.inter (isOpen_lt continuous_const (by fun_prop)))
    have hqO : q ∈ O' := ⟨hqO', hqe, mul_self_pos.2 hsq⟩
    obtain ⟨L, hL, hqL, hLO⟩ := exists_compact_subset hOo hqO
    obtain ⟨τ, hτ, -, htrans⟩ := exists_edgePush o he h0 hL hOo hLO
      (fun y hy => hy.2.1) ((lt_or_gt_of_ne hsq).symm.imp
        (fun hp y hy => (mul_pos_iff_of_pos_left hp).1 hy.2.2) fun hn y hy =>
        neg_of_mul_pos_right hy.2.2 hn.le)
    have hsm := hτ.contMDiff
    have hτ0 := hτ.zero
    have hc : ∀ k, Continuous fun z : EuclideanSpace ℝ (Fin 3) × ℝ => τ z.1 (Ψ (a k z.2)) :=
      fun k => hsm.continuous.comp (continuous_fst.prodMk
        (Ψ.continuous.comp ((ha k).continuous.comp continuous_snd)))
    have ev1 : ∀ᶠ v in 𝓝 0, ∀ k, ∀ u ∈ J, τ v (Ψ (a k u)) ∉ Q :=
      eventually_all.2 fun k => eventually_forall_mem (hc k) hJ hQ.isClosed.isOpen_compl
        fun u hu => by simpa [hτ0] using hmiss k u hu
    have ev2 : ∀ᶠ v in 𝓝 0, ∀ y ∈ (interior L)ᶜ, τ v y ∈ ({q} : Set N)ᶜ :=
      eventually_forall_mem (τ := fun z : EuclideanSpace ℝ (Fin 3) × N => τ z.1 z.2)
        hsm.continuous isOpen_interior.isClosed_compl.isCompact isClosed_singleton.isOpen_compl
        fun y hy hyq => hy (by
          simp only [mem_singleton_iff, hτ0] at hyq
          rw [hyq]; exact hqL)
    let j : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, w.1, w.2]
    have hj : Tendsto j (𝓝 0) (𝓝 0) := by
      have hc : Continuous j := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (by fun_prop)
      have h0 : j 0 = 0 := PiLp.ext fun i => by fin_cases i <;> simp [j]
      simpa [h0] using hc.tendsto 0
    obtain ⟨w₀, hw₀, hw₀o, h0w₀⟩ :=
      eventually_nhds_iff.1 (hj.eventually (ev1.and (ev2.and (htrans.and
        (hR Ψ hRΨ τ (hτ.mono fun y hy => hy.1))))))
    have hD : ∀ k, IsOpen ((Ψ ∘ a k) ⁻¹' e.source) := fun k =>
      e.open_source.preimage (Ψ.continuous.comp (ha k).continuous)
    have hf : ∀ k, ContDiffOn ℝ 1
        (fun u => (e q 1 - e (Ψ (a k u)) 1, e q 2 - e (Ψ (a k u)) 2))
        ((Ψ ∘ a k) ⁻¹' e.source) := fun k => by
      have h1 : ContDiffOn ℝ ∞ (fun u => e (Ψ (a k u))) ((Ψ ∘ a k) ⁻¹' e.source) :=
        contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas he).comp
          (Ψ.contMDiff.comp (ha k)).contMDiffOn fun u hu => hu)
      have h2 : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun u => e q i - e (Ψ (a k u)) i)
          ((Ψ ∘ a k) ⁻¹' e.source) := fun i =>
        contDiffOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h1)
      exact ((h2 1).prodMk (h2 2)).of_le (by simp)
    obtain ⟨w, hwO, hw⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn hD hf
      (by simp)).inter_open_nonempty w₀ hw₀o ⟨0, h0w₀⟩
    obtain ⟨h1, h2, h3, h4⟩ := hw₀ w hwO
    refine ⟨Ψ.trans (τ (j w)), hΨ.trans (hτ.move _ (by simp [j])), h4 (by simp [j]),
      fun k u hu => ?_⟩
    show τ (j w) (Ψ (a k u)) ∉ insert q Q
    rintro (hq | hq)
    · by_cases hy : Ψ (a k u) ∈ interior L
      · have hye : Ψ (a k u) ∈ e.source := (hLO (interior_subset hy)).2.1
        have heq := h3 _ (interior_subset hy)
        rw [hq] at heq
        exact hw (mem_iUnion.2 ⟨k, u, hye, by simp [heq, j]⟩)
      · exact h2 _ hy hq
    · exact h1 k u hu hq

include ha hJ hO hR₀ hR in
/-- A move along the edge makes finitely many curves that miss the exceptional points cross the
traces transversally, still missing them. -/
theorem exists_edgeMove_crosses (hs : Continuous s) {T Q : Set N} (hT : IsCompact T)
    (hQ : IsClosed Q) (hTs : ∀ x ∈ T, s x ≠ 0)
    (hTO : T ⊆ O) (hchart : ∀ x ∈ T, x ∉ Q → ∃ e, IsTraceChart h T e ∧ x ∈ e.source)
    (hmiss : ∀ k, ∀ u ∈ J, a k u ∉ Q) :
    ∃ Ψ, IsEdgeMove o h s Ψ ∧ R Ψ ∧ ∀ k, ∀ u ∈ J, Ψ (a k u) ∉ Q ∧ CrossesTrace h T (Ψ ∘ a k) u := by
  have hA : IsCompact (⋃ k, a k '' J) :=
    isCompact_iUnion fun k => hJ.image (ha k).continuous
  obtain ⟨C, hC, hQC, hCA⟩ := exists_compact_between hQ.isCompact hA.isClosed.isOpen_compl
    fun q hq hq' => by
      obtain ⟨k, u, hu, hku⟩ := mem_iUnion.1 hq'
      exact hmiss k u hu (hku ▸ hq)
  have hT' : IsCompact (T \ interior C) := hT.diff isOpen_interior
  have hnhds : ∀ x : ↥(T \ interior C), ∃ (e : OpenPartialHomeomorph N
      (EuclideanSpace ℝ (Fin 3))) (L D : Set N), IsTraceChart h T e ∧ IsCompact L ∧
      IsCompact D ∧ x.1 ∈ interior D ∧ D ⊆ interior L ∧
        L ⊆ O ∩ (e.source ∩ {y | 0 < s x.1 * s y}) := by
    rintro ⟨x, hxT, hxC⟩
    obtain ⟨e, he, hxe⟩ := hchart x hxT fun hxQ => hxC (hQC hxQ)
    obtain ⟨L, hL, hxL, hLO⟩ := exists_compact_subset
      (hO.inter (e.open_source.inter
        (isOpen_lt continuous_const (by fun_prop : Continuous fun y => s x * s y))))
      (⟨hTO hxT, hxe, mul_self_pos.2 (hTs x hxT)⟩ : x ∈ O ∩ (e.source ∩ {y | 0 < s x * s y}))
    obtain ⟨D, hD, hxD, hDL⟩ := exists_compact_subset isOpen_interior hxL
    exact ⟨e, L, D, he, hL, hD, hxD, hDL, hLO⟩
  choose e L D he hL hD hxD hDL hLO using hnhds
  obtain ⟨t, ht⟩ := hT'.elim_finite_subcover (fun x => interior (D x)) (fun _ => isOpen_interior)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxD ⟨x, hx⟩⟩
  suffices ∃ Ψ, IsEdgeMove o h s Ψ ∧ R Ψ ∧ (∀ k, ∀ u ∈ J, Ψ (a k u) ∉ C) ∧
      ∀ x ∈ t, ∀ k, ∀ u ∈ J, Ψ (a k u) ∈ D x → CrossesTrace h T (Ψ ∘ a k) u by
    obtain ⟨Ψ, hΨ, hRΨ, hmissC, hcross⟩ := this
    refine ⟨Ψ, hΨ, hRΨ, fun k u hu => ⟨fun hq => hmissC k u hu (interior_subset (hQC hq)),
      fun hmem => ?_⟩⟩
    obtain ⟨x, hxt, hx⟩ :=
      mem_iUnion₂.1 (ht ⟨hmem, fun hc => hmissC k u hu (interior_subset hc)⟩)
    exact hcross x hxt k u hu (interior_subset hx) hmem
  clear ht
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡 3) N ∞,
      ⟨o.preserves_of_diffeomorph_family (fun _ => Diffeomorph.refl (𝓡 3) N ∞) contMDiff_snd rfl 1,
        fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
        fun _ _ => Eventually.of_forall fun _ => rfl⟩, hR₀,
      fun k u hu hc => hCA hc (mem_iUnion.2 ⟨k, mem_image_of_mem _ hu⟩), by simp⟩
  | @insert x t _ ih =>
    obtain ⟨Ψ, hΨ, hRΨ, hmissC, hcross⟩ := ih
    obtain ⟨τ, hτ, hsrc, htrans⟩ := exists_edgePush o (he x).mem_atlas (he x).height
      (hL x) (hO.inter ((e x).open_source.inter (isOpen_lt continuous_const
        (by fun_prop : Continuous fun y => s x.1 * s y)))) (hLO x)
      (fun y hy => hy.2.1) ((lt_or_gt_of_ne (hTs x.1 x.2.1)).symm.imp
        (fun hp y hy => (mul_pos_iff_of_pos_left hp).1 hy.2.2) fun hn y hy =>
        neg_of_mul_pos_right hy.2.2 hn.le)
    have hsm := hτ.contMDiff
    have hτ0 := hτ.zero
    have hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun u => Ψ (a k u) := fun k =>
      Ψ.contMDiff.comp (ha k)
    have hf : ∀ k, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 3) ∞
        fun z : EuclideanSpace ℝ (Fin 3) × ℝ => τ z.1 (Ψ (a k z.2)) := fun k =>
      hsm.comp ((contDiff_fst.contMDiff).prodMk ((hγ k).comp contDiff_snd.contMDiff))
    have ev1 : ∀ᶠ v in 𝓝 0, ∀ k, ∀ u ∈ J, τ v (Ψ (a k u)) ∉ C :=
      eventually_all.2 fun k => eventually_forall_mem (hf k).continuous hJ hC.isClosed.isOpen_compl
        fun u hu => by simpa [hτ0] using hmissC k u hu
    have ev2 : ∀ᶠ v in 𝓝 0, ∀ y ∈ (interior (L x))ᶜ, τ v y ∈ (D x)ᶜ :=
      eventually_forall_mem (τ := fun z : EuclideanSpace ℝ (Fin 3) × N => τ z.1 z.2)
        hsm.continuous isOpen_interior.isClosed_compl.isCompact (hD x).isClosed.isOpen_compl
        fun y hy hyD => hy (hDL x (by simpa [hτ0] using hyD))
    have ev3 : ∀ᶠ v in 𝓝 0, ∀ y ∈ t, ∀ k, ∀ u ∈ J,
        τ v (Ψ (a k u)) ∈ D y → CrossesTrace h T (τ v ∘ Ψ ∘ a k) u := by
      refine (Finset.eventually_all t).2 fun y hy => eventually_all.2 fun k =>
        hJ.eventually_forall_of_forall_eventually fun u hu => ?_
      by_cases hmem : Ψ (a k u) ∈ D y ∩ T
      · obtain ⟨c, hc, hcu, hd⟩ := hcross y hy k u hu hmem.1 hmem.2
        set G : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun z => c (τ z.1 (Ψ (a k z.2))) 1 with hG
        set U := (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => τ z.1 (Ψ (a k z.2))) ⁻¹' c.source with hU
        have hUo : IsOpen U := c.open_source.preimage (hf k).continuous
        have huU : ((0 : EuclideanSpace ℝ (Fin 3)), u) ∈ U := by
          show τ 0 (Ψ (a k u)) ∈ c.source
          rw [hτ0]; exact hcu
        have hGs : ContDiffOn ℝ ∞ G U :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn
            (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).comp
              (hf k).contMDiffOn fun z hz => hz))
        have hder : ∀ z ∈ U, deriv (fun t => G (z.1, t)) z.2 = fderiv ℝ G z (0, 1) :=
          fun z hz => by
            have h1 : HasDerivAt (fun t : ℝ => (z.1, t)) ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))
                z.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
            exact ((((hGs.differentiableOn (by simp)).differentiableAt
              (hUo.mem_nhds hz)).hasFDerivAt (x := z)).comp_hasDerivAt z.2 h1).deriv
        have hcont : ContinuousAt (fun z => fderiv ℝ G z (0, 1)) (0, u) :=
          (((hGs.continuousOn_fderiv_of_isOpen hUo (by simp)).continuousAt (hUo.mem_nhds huU))
            |>.clm_apply continuousAt_const)
        have hne : fderiv ℝ G (0, u) (0, 1) ≠ 0 := by
          rw [← hder _ huU]
          simpa [hG, hτ0, Function.comp_def] using hd
        filter_upwards [hUo.mem_nhds huU, hcont.eventually_ne hne] with z hz hz' _ _
        exact ⟨c, hc, hz, by rwa [← hder z hz] at hz'⟩
      · have hcl : IsClosed (D y ∩ T) := (hD y).isClosed.inter hT.isClosed
        filter_upwards [(hcl.isOpen_compl.preimage (hf k).continuous).mem_nhds
          (x := ((0 : EuclideanSpace ℝ (Fin 3)), u)) (by simpa [hτ0] using hmem)]
          with z hz hzD hzT
        exact absurd ⟨hzD, hzT⟩ hz
    let g : ι → ℝ → ℝ := fun k u => e x (Ψ (a k u)) 1
    let U : ι → Set ℝ := fun k => (fun u => Ψ (a k u)) ⁻¹' interior (L x)
    have hgs : ∀ k, DifferentiableOn ℝ (g k) (U k) := fun k =>
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn
        (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas (he x).mem_atlas).comp
          (hγ k).contMDiffOn fun u hu => (hLO x (interior_subset hu)).2.1))).differentiableOn
        (by simp))
    have hUo : ∀ k, IsOpen (U k) := fun k => isOpen_interior.preimage (hγ k).continuous
    have hnull : volume (⋃ k, (fun u => -g k u) '' {u ∈ U k | deriv (g k) u = 0}) = 0 := by
      refine measure_iUnion_null fun k => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (f' := fun _ => 0) (fun u hu => ?_) fun u _ => by simp
      have h1 : HasDerivAt (fun u => -g k u) 0 u := by
        have h := ((hgs k).differentiableAt ((hUo k).mem_nhds hu.1)).hasDerivAt.neg
        rw [hu.2, neg_zero] at h
        exact h
      refine HasFDerivAt.hasFDerivWithinAt ?_
      have h2 : (0 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 0 := by simp
      rw [h2]
      exact h1.hasFDerivAt
    let d : ℝ → EuclideanSpace ℝ (Fin 3) := fun w => w • EuclideanSpace.single (1 : Fin 3) 1
    have hline : Tendsto d (𝓝 0) (𝓝 0) := by
      have hc : Continuous d := continuous_id.smul continuous_const
      simpa [d] using hc.tendsto 0
    obtain ⟨w, hw, hwg⟩ := not_subset.1 fun hsub => (Measure.measure_pos_of_mem_nhds volume
      (hline.eventually (ev1.and (ev2.and (ev3.and (htrans.and
        (hR Ψ hRΨ τ (hτ.mono fun y hy => hy.1)))))))).ne'
      (measure_mono_null hsub hnull)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hw
    refine ⟨Ψ.trans (τ (d w)), hΨ.trans (hτ.move _ (by simp [d])), h5 (by simp [d]), h1, ?_⟩
    refine Finset.forall_mem_insert _ _ _ |>.2 ⟨fun k u hu hmem hT' => ?_, h3⟩
    have hu' : u ∈ U k := by
      by_contra hn
      exact h2 _ hn hmem
    have hval : (fun t => e x (τ (d w) (Ψ (a k t))) 1) =ᶠ[𝓝 u]
        fun t => g k t + w := by
      filter_upwards [(hUo k).mem_nhds hu'] with t ht
      rw [h4 _ (interior_subset ht)]
      simp [g, d]
    have hsrc' := hsrc (d w) _ (hLO x (interior_subset hu')).2.1
    refine ⟨e x, he x, hsrc', ?_⟩
    show deriv (fun t => e x (τ (d w) (Ψ (a k t))) 1) u ≠ 0
    rw [hval.deriv_eq, deriv_add_const]
    intro hzero
    refine hwg (mem_iUnion.2 ⟨k, u, ⟨hu', hzero⟩, ?_⟩)
    have h5 := ((he x).mem_iff _ hsrc').1 hT'
    have h6 := hval.eq_of_nhds
    simp only [h5.2] at h6
    linarith

include ha hJ hO hR₀ hR in
/-- A move along the edge makes finitely many curves cross the traces transversally and miss
their exceptional points, and takes finitely many points off the traces. -/
theorem exists_edgeMove_generic (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hs : Continuous s)
    {T Q : Set N} (hT : IsCompact T) (hQ : Q.Finite) (hTs : ∀ x ∈ T, s x ≠ 0)
    (hQe : ∀ q ∈ Q, q ∈ O ∧ s q ≠ 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h q ≠ 0) (hTO : T ⊆ O)
    (hchart : ∀ x ∈ T, x ∉ Q → ∃ e, IsTraceChart h T e ∧ x ∈ e.source)
    (hne : J.Nonempty) {P : Set N} (hP : P.Finite) :
    ∃ Ψ, IsEdgeMove o h s Ψ ∧ R Ψ ∧ (∀ k, ∀ u ∈ J, Ψ (a k u) ∉ Q ∧ CrossesTrace h T (Ψ ∘ a k) u) ∧
      ∀ p ∈ P, Ψ p ∉ T := by
  have := hP.to_subtype
  -- a point is a constant curve, which crosses nothing
  let b : ι ⊕ P → ℝ → N := Sum.elim a fun p _ => p.1
  have hb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (b k) := by
    rintro (k | p)
    exacts [ha k, contMDiff_const]
  obtain ⟨Ψ₁, hΨ₁, hR₁, hmiss⟩ := exists_edgeMove_notMem o hb hJ hO hR₀ hR hh hs hQ hQe
  obtain ⟨Ψ₂, hΨ₂, hR₂, hcross⟩ := exists_edgeMove_crosses o (a := fun k => Ψ₁ ∘ b k)
    (fun k => Ψ₁.contMDiff.comp (hb k)) hJ hO (R := fun Θ => R (Ψ₁.trans Θ))
    (by rwa [show Ψ₁.trans (Diffeomorph.refl (𝓡 3) N ∞) = Ψ₁ from Diffeomorph.ext fun _ => rfl])
    (fun Θ hΘ τ hτ => (hR _ hΘ τ hτ).mono fun v hv h0 => by
      rw [show Ψ₁.trans (Θ.trans (τ v)) = (Ψ₁.trans Θ).trans (τ v) from
        Diffeomorph.ext fun _ => rfl]
      exact hv h0)
    hs hT hQ.isClosed hTs hTO hchart hmiss
  refine ⟨Ψ₁.trans Ψ₂, hΨ₁.trans hΨ₂, hR₂, fun k => hcross (.inl k), fun p hp hpT => ?_⟩
  obtain ⟨u, hu⟩ := hne
  obtain ⟨e, -, -, hd⟩ := (hcross (.inr ⟨p, hp⟩) u hu).2 hpT
  exact hd (by simp [b])

end FurtherProofs.RationalSurgery.Canon.Sutured

end

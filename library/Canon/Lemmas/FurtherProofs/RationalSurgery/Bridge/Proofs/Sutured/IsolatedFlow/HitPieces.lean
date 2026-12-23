/-
Where the orbits from a hypersurface meet finitely many curves.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FlowSlab
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Generic

/-!
# Feet of curves on a hypersurface

The points of a compact part of a hypersurface across a field whose orbits reach one of finitely
many curves within a given time lie on finitely many smooth curves, the feet of the given ones.
Where one of these crosses a trace transversally, a chart has the trace and the curve as the two
coordinate lines of the hypersurface.

## Main results

* `Canon.Sutured.exists_hitPieces`
* `Canon.Sutured.exists_crossedTraceChart`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **Feet of curves.**  Finitely many smooth time functions move the curves so that every orbit
from `K` that meets one of them within the time `τ` starts at a moved point, and near it the moved
curve is in the hypersurface. -/
theorem exists_hitPieces [T2Space N] {Z : N → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → N → N}
    (hψ : IsFlowOf ψ Z) {h : N → ℝ} {W S : Set N} {ε : ℝ} {time : N → ℝ}
    (hB : IsFlowSlab ψ h W ε S time) {K : Set N} (hK : IsCompact K) (hKW : K ⊆ W)
    (hK0 : ∀ z ∈ K, h z = 0) {ι : Type} [Finite ι] {a : ι → ℝ → N}
    (ha : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (a k)) {J : Set ℝ} (hJ : IsCompact J) (τ : ℝ) :
    ∃ (ι' : Type) (_ : Finite ι') (k : ι' → ι) (θ : ι' → ℝ → ℝ) (V : ι' → Set ℝ),
      (∀ l, ContDiff ℝ ∞ (θ l) ∧ IsOpen (V l) ∧ ∀ w ∈ V l,
        ψ (-θ l w) (a (k l) w) ∈ W ∧ h (ψ (-θ l w) (a (k l) w)) = 0) ∧
      ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) τ, ∀ j, ∀ u ∈ J, ψ t z = a j u →
        ∃ l, k l = j ∧ u ∈ V l ∧ θ l u = t := by
  classical
  set H : ι → Set (ℝ × ℝ) := fun j =>
    (Icc 0 τ ×ˢ J) ∩ (fun p : ℝ × ℝ => ψ (-p.1) (a j p.2)) ⁻¹' K with hH
  have hcont : ∀ j, Continuous fun p : ℝ × ℝ => ψ (-p.1) (a j p.2) := fun j =>
    hψ.continuous.comp (continuous_fst.neg.prodMk ((ha j).continuous.comp continuous_snd))
  have hHc : ∀ j, IsCompact (H j) := fun j =>
    (isCompact_Icc.prod hJ).inter_right (hK.isClosed.preimage (hcont j))
  -- the foot of a curve near a hit
  have hloc : ∀ p : Σ j, H j, ∃ (θ : ℝ → ℝ) (V : Set ℝ), ContDiff ℝ ∞ θ ∧ IsOpen V ∧
      p.2.1.2 ∈ V ∧ (∀ w ∈ V, ψ (-θ w) (a p.1 w) ∈ W ∧ h (ψ (-θ w) (a p.1 w)) = 0) ∧
      ∀ q : ℝ × ℝ, |q.1 - p.2.1.1| < ε → q.2 ∈ V → ψ (-q.1) (a p.1 q.2) ∈ K → θ q.2 = q.1 := by
    rintro ⟨j, ⟨⟨t, u⟩, ⟨htu, hz⟩⟩⟩
    set f : ℝ → N := fun w => ψ (-t) (a j w) with hf
    have hfs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f := (hψ.contMDiff_time (-t)).comp (ha j)
    have hfu : f u ∈ S := by
      have h1 := (hB.flow_mem _ (hKW hz) (hK0 _ hz) 0 (by simpa using hB.pos)).1
      rwa [hψ.map_zero] at h1
    have hDo : IsOpen (f ⁻¹' S) := hB.isOpen.preimage hfs.continuous
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hDo u hfu
    let χ : ContDiffBump u := ⟨r / 4, r / 2, by linarith, by linarith⟩
    have hg : ContDiffOn ℝ ∞ (fun w => time (f w)) (f ⁻¹' S) :=
      contMDiffOn_iff_contDiffOn.1 (hB.contMDiffOn.comp hfs.contMDiffOn fun w hw => hw)
    refine ⟨fun w => t + χ w * time (f w), Metric.ball u (r / 4),
      contDiff_const.add (contDiff_iff_contDiffAt.2 fun w => ?_), Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith), fun w hw => ?_, fun q hq hqV hqK => ?_⟩
    · by_cases hw : w ∈ f ⁻¹' S
      · exact χ.contDiffAt.mul (hg.contDiffAt (hDo.mem_nhds hw))
      · have hnot : w ∈ (tsupport χ)ᶜ := fun hs => by
          rw [χ.tsupport_eq] at hs
          exact hw (hball (Metric.closedBall_subset_ball (by show r / 2 < r; linarith) hs))
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with v hv
        simp [image_eq_zero_of_notMem_tsupport hv]
    all_goals
      have hone : ∀ w ∈ Metric.ball u (r / 4), χ w = 1 ∧ f w ∈ S := fun w hw =>
        ⟨χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw),
          hball (Metric.ball_subset_ball (by linarith) hw)⟩
    · obtain ⟨h1, h2⟩ := hone w hw
      simp only [h1, one_mul]
      rw [neg_add_rev, hψ.map_add]
      exact hB.foot_mem h2
    · obtain ⟨h1, -⟩ := hone q.2 hqV
      have h3 : f q.2 = ψ (q.1 - t) (ψ (-q.1) (a j q.2)) := by
        show ψ (-t) (a j q.2) = _
        rw [← hψ.map_add, show q.1 - t + -q.1 = -t by ring]
      simp only [h1, one_mul, h3, (hB.flow_mem _ (hKW hqK) (hK0 _ hqK) _ hq).2]
      ring
  choose θ V hθ hVo hmem hfoot huniq using hloc
  have hcov : ∀ j, H j ⊆ ⋃ p : H j,
      {q : ℝ × ℝ | |q.1 - p.1.1| < ε ∧ q.2 ∈ V ⟨j, p⟩} := fun j q hq =>
    mem_iUnion.2 ⟨⟨q, hq⟩, by simp [hB.pos, hmem ⟨j, ⟨q, hq⟩⟩]⟩
  have hbox : ∀ j (p : H j), IsOpen {q : ℝ × ℝ | |q.1 - p.1.1| < ε ∧ q.2 ∈ V ⟨j, p⟩} :=
    fun j p => (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      ((hVo ⟨j, p⟩).preimage continuous_snd)
  choose s hs using fun j => (hHc j).elim_finite_subcover _ (hbox j) (hcov j)
  refine ⟨Σ j, ↥(s j), inferInstance, fun l => l.1, fun l => θ ⟨l.1, l.2.1⟩,
    fun l => V ⟨l.1, l.2.1⟩, fun l => ⟨hθ _, hVo _, hfoot _⟩, fun z hz t ht j u hu he => ?_⟩
  have hback : ψ (-t) (a j u) = z := by rw [← he, ← hψ.map_add, neg_add_cancel, hψ.map_zero]
  obtain ⟨p, hp, hpt, hpu⟩ : ∃ p ∈ s j, |t - p.1.1| < ε ∧ u ∈ V ⟨j, p⟩ := by
    have h1 := hs j (show (t, u) ∈ H j from ⟨⟨ht, hu⟩, show ψ (-t) (a j u) ∈ K by rwa [hback]⟩)
    obtain ⟨p, hp, h2⟩ := mem_iUnion₂.1 h1
    exact ⟨p, hp, h2⟩
  exact ⟨⟨j, ⟨p, hp⟩⟩, rfl, hpu, huniq ⟨j, p⟩ (t, u) hpt hpu (by rwa [hback])⟩

/-- **A trace crossed by a curve.**  Where a curve in the hypersurface crosses the trace
transversally, a chart centred there has as coordinate lines of the hypersurface the trace and a
piece of the curve. -/
theorem exists_crossedTraceChart {h : N → ℝ} {T : Set N}
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (hc : IsTraceChart h T c)
    {β : ℝ → N} (hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ β) {v : ℝ} (hv : β v ∈ c.source)
    (hvT : β v ∈ T) (hd : deriv (fun w => c (β w) 1) v ≠ 0)
    (hβ0 : ∀ᶠ w in 𝓝 v, h (β w) = 0) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, β v ∈ e.source ∧ e (β v) = 0 ∧
      ∀ z ∈ e.source, e z 0 = h z ∧
        (h z = 0 → (z ∈ T → e z 1 = 0) ∧ (e z 2 = 0 → β (v + e z 1) = z)) := by
  set q : ℝ → E3 := fun w => c (β w) with hq
  set π : Fin 3 → E3 →L[ℝ] ℝ := fun k => EuclideanSpace.proj k with hπ
  have hDo : IsOpen (β ⁻¹' c.source) := c.open_source.preimage hβ.continuous
  have hqs : ContDiffOn ℝ ∞ q (β ⁻¹' c.source) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).comp
      hβ.contMDiffOn fun w hw => hw)
  have hq1 : ContDiffOn ℝ ∞ (fun w => q w 1) (β ⁻¹' c.source) :=
    (π 1).contDiff.comp_contDiffOn hqs
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((hq1.continuousOn_deriv_of_isOpen hDo (by simp)).continuousAt
      (hDo.mem_nhds hv)).eventually_ne hd).and ((hDo.eventually_mem hv).and hβ0))
  have hinj : InjOn (fun w => q w 1) (Metric.ball v r) := by
    have hcont : ContinuousOn (fun w => q w 1) (Metric.ball v r) :=
      hq1.continuousOn.mono fun w hw => (hball w hw).2.1
    intro a ha b hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hsub : Icc a b ⊆ Metric.ball v r :=
      (convex_ball v r).ordConnected.out ha hb
    obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hlt (hcont.mono hsub) hab
    exact (hball x (hsub (Ioo_subset_Icc_self hx))).1 hx0
  let L : E3 →L[ℝ] E3 := (π 0).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (π 2).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  set M : E3 → E3 := fun p => q (v + p 1) + L p with hM
  set U : Set E3 := (fun p : E3 => v + p 1) ⁻¹' Metric.ball v r with hU
  have hUo : IsOpen U := Metric.isOpen_ball.preimage (continuous_const.add (π 1).continuous)
  have hMs : ContDiffOn ℝ ∞ M U :=
    ((hqs.mono fun w hw => (hball w hw).2.1).comp
      (contDiff_const.add (π 1).contDiff).contDiffOn fun p hp => hp).add L.contDiff.contDiffOn
  have h0U : (0 : E3) ∈ U := by simp [U, hr]
  have hqd : HasDerivAt q (deriv q v) v :=
    ((hqs.differentiableOn (by simp)).differentiableAt (hDo.mem_nhds hv)).hasDerivAt
  have hh0 : ∀ w ∈ Metric.ball v r, q w 0 = 0 := fun w hw =>
    (hc.height _ (hball w hw).2.1).trans (hball w hw).2.2
  have hcomp : ∀ k, HasDerivAt (fun w => q w k) (deriv q v k) v := fun k =>
    (π k).hasFDerivAt.comp_hasDerivAt v hqd
  have hd0 : deriv q v 0 = 0 :=
    (hcomp 0).unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds v hr) hh0))
  have hd1 : deriv q v 1 ≠ 0 := by rwa [← (hcomp 1).deriv]
  have hMd : HasFDerivAt M
      (((ContinuousLinearMap.toSpanSingleton ℝ (deriv q v)).comp (π 1)) + L) 0 := by
    refine HasFDerivAt.add ?_ L.hasFDerivAt
    have h1 : HasFDerivAt (fun p : E3 => v + p 1) (π 1) 0 := (π 1).hasFDerivAt.const_add v
    have h2 : HasFDerivAt q (ContinuousLinearMap.toSpanSingleton ℝ (deriv q v))
        ((fun p : E3 => v + p 1) 0) := by simpa using hqd.hasFDerivAt
    exact h2.comp (0 : E3) h1
  have hb : Bijective (fderiv ℝ M 0) := by
    rw [hMd.fderiv]
    have hinj' : Injective (((ContinuousLinearMap.toSpanSingleton ℝ (deriv q v)).comp (π 1)) + L) :=
      by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      have e : ∀ k, p 1 * deriv q v k + L p k = 0 := fun k => by
        simpa [π] using congrArg (fun z : E3 => z k) hp
      have e0 := e 0
      have e1 := e 1
      have e2 := e 2
      simp [L, π, hd0] at e0 e1 e2
      have h1 : p 1 = 0 := e1.resolve_right hd1
      rw [h1, zero_mul, zero_add] at e2
      ext k
      fin_cases k <;> simp [e0, h1, e2]
    exact ⟨hinj', (LinearMap.injective_iff_surjective
      (f := ((((ContinuousLinearMap.toSpanSingleton ℝ (deriv q v)).comp (π 1)) + L :
        E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3))).1 hinj'⟩
  obtain ⟨d, h0d, hdU, hdM, hd1', hd2⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv (J := 𝓘(ℝ, E3)) hUo h0U
      hMs.contMDiffOn hb
  set e := c.trans d.symm with he
  have hval : ∀ z ∈ e.source, d.symm (c z) ∈ d.source ∧ e z = d.symm (c z) ∧
      c z = q (v + d.symm (c z) 1) + L (d.symm (c z)) := fun z hz => by
    have h1 := d.map_target hz.2
    exact ⟨h1, rfl, ((d.right_inv hz.2).symm.trans (hdM _ h1))⟩
  have hM0 : c (β v) = d 0 := by simp [hdM 0 h0d, M, q]
  have hat : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact hd2.comp ((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).mono fun z hz => hz.1)
        fun z hz => hz.2
    · exact ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).comp
        (hd1'.mono (s := d.source) (t := e.target) fun p hp => hp.1) fun p hp => hp.2).mono
          fun p hp => hp
  refine ⟨e, hat, ⟨hv, by show c (β v) ∈ d.target; rw [hM0]; exact d.map_source h0d⟩,
    by show d.symm (c (β v)) = 0; rw [hM0, d.left_inv h0d], fun z hz => ?_⟩
  obtain ⟨hp, hez, hcz⟩ := hval z hz
  rw [hez]
  set p := d.symm (c z) with hpdef
  have hpU : v + p 1 ∈ Metric.ball v r := (hdU hp).1
  have hc0 : h z = p 0 := by
    rw [← hc.height z hz.1, hcz]
    simp [L, π, hh0 _ hpU]
  have hc1 : c z 1 = q (v + p 1) 1 := by rw [hcz]; simp [L, π]
  refine ⟨hc0.symm, fun hz0 => ⟨fun hT => ?_, fun h2 => ?_⟩⟩
  · have h1 : q (v + p 1) 1 = q v 1 := by
      rw [← hc1, ((hc.mem_iff z hz.1).1 hT).2]
      exact ((hc.mem_iff _ hv).1 hvT).2.symm
    have := hinj hpU (Metric.mem_ball_self hr) h1
    linarith
  · have hLp : L p = 0 := PiLp.ext fun k => by
      fin_cases k <;> simp [L, π, h2, ← hc0, hz0]
    rw [hLp, add_zero] at hcz
    exact (c.injOn hz.1 (hball _ hpU).2.1 hcz).symm

end FurtherProofs.RationalSurgery.Canon.Sutured

end

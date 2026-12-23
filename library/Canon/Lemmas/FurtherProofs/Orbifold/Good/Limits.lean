/-
Instantons tend to critical connections at both ends of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Exponential
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.FurtherNotions.InstantonFloer.Instanton

/-!
# Instantons have limits

An instanton of the perturbed Chern-Simons function has little energy far out, so it tends to
critical connections at both ends of the cylinder.  Terms which vanish near the critical connections
vanish on the slices far out.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.exists_norm_sub_le`: the critical
  connections.
* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.exists_mem_withLimits`: the limits.
* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.exists_toFun_eq_zero`: terms which vanish far
  out.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (norm_tailForm_le timeSlice)

/-- Integrals over unit intervals far out are small. -/
private theorem exists_intervalIntegral_le {f : ℝ → ℝ} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, ∀ t, a ≤ t → ∫ s in t..(t + 1), f s ≤ ε := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hf.integrableOn tendsto_id
  have h2 := (intervalIntegral_tendsto_integral_Ioi 0 hf.integrableOn
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub h1
  rw [sub_self] at h2
  refine (eventually_atTop.1 (h2.eventually_le_const hε)).imp fun a ha t ht => ?_
  exact (intervalIntegral.integral_interval_sub_left hf.intervalIntegrable
    hf.intervalIntegrable).symm.trans_le (ha t ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

section Slice

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S Q : SliceTerm F} {A : ℝ × N → FormSpace}

/-- **Instantons tend to critical connections** at both ends, exponentially and in one gauge at each
end. -/
theorem SliceTerm.IsInstanton.exists_norm_sub_le (hS : S.IsRegular) (hA : S.IsInstanton A) :
    ∃ δ > 0, ∃ K > 0, ∃ R, ∀ σ, σ * σ = 1 → ∃ x : S.CriticalClass, ∃ u ∈ F.cylinder.gaugeGroup,
      ∀ t, R ≤ t → ∀ y, ‖F.cylinder.gaugeTransform u A (σ * t, y) - liftForm (x.out.1 y)‖ ≤
        K * Real.exp (-δ * t) := by
  obtain ⟨ε, hε, δ, hδ, C, hC, r, h⟩ := SliceTerm.exists_norm_sub_le_of_calmEnd hS
  obtain ⟨a, ha⟩ := exists_intervalIntegral_le hA.integrable hε
  obtain ⟨b, hb⟩ := exists_intervalIntegral_le hA.integrable.comp_neg hε
  refine ⟨δ, hδ, C * Real.exp (δ * max a b), by positivity, max a b + r, fun σ hσ => ?_⟩
  obtain ⟨x, u, hu, hux⟩ := h A σ (max a b) hσ (hA.mono (subset_univ _)) fun t ht => by
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · simpa using ha t ((le_max_left _ _).trans ht)
    · simpa using hb t ((le_max_right _ _).trans ht)
  refine ⟨x, u, hu, fun t ht y => (hux t ht y).2.trans_eq ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- **Terms which vanish near the critical connections** vanish far out. -/
theorem SliceTerm.IsInstanton.exists_toFun_eq_zero (hS : S.IsRegular) (hA : S.IsInstanton A)
    (hQ : S.IsDirection Q) : ∃ R, ∀ t, R ≤ |t| → Q.toFun (timeSlice A t) = 0 := by
  obtain ⟨δ, hδ, K, hK, R, h⟩ := hA.exists_norm_sub_le hS
  obtain ⟨r, hr, hQr⟩ := hQ.exists_toFun_eq_zero
  have h1 : Tendsto (fun t => K * Real.exp (-(δ * t))) atTop (𝓝 (K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul K
  rw [mul_zero] at h1
  obtain ⟨R', hR'⟩ := eventually_atTop.1 (h1.eventually_le_const hr)
  refine ⟨max R R', fun t ht => ?_⟩
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ σ * |t| = t := by
    rcases le_total 0 t with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h, neg_one_mul, neg_neg]⟩
  obtain ⟨x, u, hu, hux⟩ := h σ hσ
  have hu' : (fun y => u (t, y)) ∈ F.gaugeGroup := QuaternionBundle.slice_mem_gaugeGroup hu t
  have hAt := hA.isConnection.isConnectionPath_timeSlice.isConnection t
  have h2 := hQr x.out.1 (F.gaugeTransform (fun y => u (t, y)) (timeSlice A t)) x.out.2
    (hAt.gaugeTransform hu') fun y => by
      have h3 := (hux |t| ((le_max_left _ _).trans ht) y).trans
        ((congrArg (fun s => K * Real.exp s) (neg_mul _ _)).trans_le
          (hR' |t| ((le_max_right _ _).trans ht)))
      rw [hσt] at h3
      rw [← timeSlice_gaugeTransform hu.1]
      exact (norm_tailForm_le (F.cylinder.gaugeTransform u A (t, y) - liftForm _)).trans h3
  refine funext fun y => PiLp.ext fun i => ?_
  have h3 := Q.toFun_gaugeTransform hAt hu' y i
  have h4 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu' y
  rw [h2, Pi.zero_apply, PiLp.zero_apply, eq_comm, mul_eq_zero_iff_right h4,
    mul_eq_zero_iff_left (inv_ne_zero h4)] at h3
  exact h3

end Slice

variable {N : SliceDatum I} [ConnectedSpace N.Slice] {A : ℝ × N.Slice → FormSpace}

/-- **Instantons have limits** at both ends. -/
theorem SliceTerm.IsInstanton.exists_mem_withLimits (hN : N.term.IsRegular)
    (hA : N.term.IsInstanton A) : ∃ s s', A ∈ N.cylinder.withLimits (SliceDatum.limits s s') := by
  obtain ⟨δ, hδ, K, hK, R, h⟩ := hA.exists_norm_sub_le hN
  choose x u hu hux using h
  have h1 : (1 : ℝ) * 1 = 1 := by norm_num
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  set W := N.cylinder
  refine ⟨x (-1) h2, x 1 h1, ?_⟩
  obtain ⟨B, hB, hB'⟩ := exists_isConnection_eq (Φ := W.toEnd) W.isEndSystem
    (b := fun
      | .inl _ => (x (-1) h2).out.1
      | .inr _ => (x 1 h1).out.1) (by
        rintro (k | k)
        exacts [(x (-1) h2).out.2.1, (x 1 h1).out.2.1])
  set w : ℝ × N.Slice → ℍ[ℝ] := fun p => if 0 < p.1 then u 1 h1 p else u (-1) h2 p
  -- the time and the gauge transformation far out
  have key (p : ℝ × N.Slice) (hp : 1 < W.time p) : ∃ σ hσ, p.1 = σ * (W.time p + 1) ∧
      w =ᶠ[𝓝 p] u σ hσ ∧ B p = liftForm ((x σ hσ).out.1 p.2) := by
    obtain ⟨k, q, hq, rfl⟩ := W.isEndSystem.exists_map_eq (x := p) (zero_lt_one.trans hp)
    have hτ := W.isEndSystem.apply_map k q hq
    rcases k with k | k
    · have hτ' : W.time (q.1 + -1, q.2) = -1 * q.1 := hτ
      have hp' : 1 < -1 * q.1 := hp.trans_eq hτ
      refine ⟨-1, h2, ?_, ?_, hB' (.inl k) q.1 q.2 hp'⟩
      · show q.1 + -1 = -1 * (W.time (q.1 + -1, q.2) + 1)
        rw [hτ']
        ring
      · have h3 : q.1 + -1 < 0 := by linarith
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h3] with p hp
        exact if_neg (not_lt.2 hp.le)
    · have hτ' : W.time (q.1 + 1, q.2) = 1 * q.1 := hτ
      have hp' : 1 < 1 * q.1 := hp.trans_eq hτ
      refine ⟨1, h1, ?_, ?_, hB' (.inr k) q.1 q.2 hp'⟩
      · show q.1 + 1 = 1 * (W.time (q.1 + 1, q.2) + 1)
        rw [hτ']
        ring
      · have h3 : 0 < q.1 + 1 := by linarith
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h3] with p hp
        exact if_pos hp
  -- the distance far out
  set t := max 1 R
  have ht1 : 1 ≤ t := le_max_left _ _
  have hd (p : ℝ × N.Slice) (hp : t < W.time p) :
      (N.bundle.cylinder.IsSmoothAt w p ∧ ‖w p‖ = 1) ∧
        ‖N.bundle.cylinder.gaugeTransform w A p - B p‖ ≤ K * Real.exp (-δ * W.time p) := by
    obtain ⟨σ, hσ, hpσ, hw, hBp⟩ := key p (ht1.trans_lt hp)
    refine ⟨⟨((hu σ hσ).1.isSmoothAt p).congr_of_eventuallyEq hw,
      hw.eq_of_nhds ▸ (hu σ hσ).2 p⟩, ?_⟩
    have h3 := hux σ hσ (W.time p + 1) (by linarith [le_max_right 1 R]) p.2
    rw [← hpσ] at h3
    rw [QuaternionBundle.gaugeTransform_congr hw, hBp]
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le)
    linarith
  refine mem_withLimits_of_far (Φ := W.toEnd) (B := B) (R := 1) (t := t) (C := K) (w := w)
    W.isEndSystem hA.isConnection ?_ (fun p hp => ⟨(hd p hp).1, (hd p hp).2.trans ?_⟩) ?_
  · rintro (k | k)
    · exact ⟨(x (-1) h2).out, Quotient.out_eq _, hB' (.inl k)⟩
    · exact ⟨(x 1 h1).out, Quotient.out_eq _, hB' (.inr k)⟩
  · refine mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2 ?_)
    nlinarith [show t < W.time p from hp]
  · have hτ : Measurable W.time := W.isEndSystem.contMDiff.continuous.measurable
    have h3 : MemLp (fun p => K * Real.exp (-δ * W.time p)) 2 N.frame.cylinder.volume := by
      refine MemLp.const_mul ((memLp_two_iff_integrable_sq
        (by fun_prop : Measurable _).aestronglyMeasurable).2 ?_) K
      refine (W.isEndSystem.integrable_exp (mul_pos two_pos hδ)).congr (.of_forall fun p => ?_)
      beta_reduce
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h4 (σ : ℝ) (hσ : σ * σ = 1) := ((hA.isConnection.gaugeTransform (hu σ hσ)).1.sub
      hB.1).stronglyMeasurable
    have h5 : StronglyMeasurable fun p : ℝ × N.Slice => if 0 < p.1 then
        (N.bundle.cylinder.gaugeTransform (u 1 h1) A - B) p
        else (N.bundle.cylinder.gaugeTransform (u (-1) h2) A - B) p :=
      .ite (measurableSet_lt measurable_const measurable_fst) (h4 1 h1) (h4 (-1) h2)
    have h6 := ae_restrict_mem (μ := N.frame.cylinder.volume)
      (measurableSet_lt (measurable_const (a := t)) hτ)
    refine (h3.restrict _).of_le (h5.aestronglyMeasurable.congr (h6.mono fun p hp => ?_))
      (h6.mono fun p hp => (hd p hp).2.trans (le_abs_self _))
    obtain ⟨σ, hσ, hpσ, hw, -⟩ := key p (ht1.trans_lt hp)
    have hp' : 1 < W.time p := ht1.trans_lt hp
    beta_reduce
    rw [QuaternionBundle.gaugeTransform_congr hw]
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · exact if_pos (by linarith)
    · exact if_neg (by linarith)

end FurtherProofs.Orbifold

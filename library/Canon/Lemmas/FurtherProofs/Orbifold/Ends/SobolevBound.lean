/-
Sections with three derivatives in square mean over a four-orbifold with ends are bounded.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SobolevBound

/-!
# Sup bounds over an orbifold with ends

On a four-orbifold with finitely many cylindrical ends the derivatives of a one-form up to the order
`m` are bounded by those up to the order `m + k` in `L²`, for `k ≥ 3`.  On an end this is the bound
on one strip, moved in time.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_orderSize_le_eLpNorm`: sup bounds.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_tendstoUniformly`: sequences of one-forms
  which converge in `L²_k` converge uniformly.
-/

open scoped ENNReal NNReal Quaternion Manifold Topology
open MeasureTheory Set Module Filter
open FurtherProofs.InstantonKnot (isClosed_strip isCompact_strip mem_strip strip
  strip_subset_interior translate)
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sup bounds on strips** of a cylinder, with one constant for all of them. -/
private theorem exists_orderSize_le_strip (F : MetricBundle T V) {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ b : ℝ × N → PiLp 2 fun _ : Fin 4 => V, F.cylinder.forms.IsSmooth b → ∀ p : ℝ × N,
      F.cylinder.forms.orderSize m b p ≤ C * eLpNorm (F.cylinder.forms.orderSize (m + k) b) 2
        (T.cylinder.volume.restrict (strip N 1 p.1)) := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient I N
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, fun b _ p => (hN.false p.2).elim⟩
  have hE : finrank ℝ (ℝ × E) = 4 := T.cylinder.finrank_eq
  obtain ⟨C, hC⟩ := F.cylinder.forms.exists_orderSize_le_eLpNorm_of_lt
    (isCompact_strip (N := N) (r := 0) (s := 0)) (strip_subset_interior one_pos) (k := k)
      (by omega) m
  refine ⟨C, fun b hb p => ?_⟩
  have hI := F.isIdentification_translate p.1
  have hb' : F.cylinder.forms.IsSmooth (b ∘ translate N p.1) := MetricBundle.isSmooth_iff.2
    fun q => (hI.forms.isSmoothAt_comp_iff (mem_univ q)).2 (hb.isSmoothAt _)
  have h1 := hC _ hb' (0, p.2) (by simp [mem_strip])
  have h2 (k : ℕ) : F.cylinder.forms.orderSize k (b ∘ translate N p.1) =
      fun q => F.cylinder.forms.orderSize k b (q.1 + p.1, q.2) :=
    funext fun q => hI.forms.orderSize_comp k (mem_univ q) (hb.isSmoothAt _)
  rw [h2, h2, T.eLpNorm_strip_add (F.cylinder.forms.orderSize (m + k) b)] at h1
  simpa only [zero_add] using h1

end Strip

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {k : ℕ}

/-- **Sup bounds** late on an end. -/
private theorem exists_orderSize_map_le {e : F.End J} {τ : M → ℝ} (hτ : IsSmoothFunction I τ)
    (hτe : ∀ p ∈ e.toEnd.map.source, τ (e.toEnd.map p) = e.toEnd.sign * p.1) (hk : 3 ≤ k) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ w : M → FormSpace, F.forms.IsSmooth w → ∀ p ∈ e.toEnd.map.source,
      3 < e.toEnd.sign * p.1 → F.forms.orderSize m w (e.toEnd.map p) ≤
        C * eLpNorm (F.forms.orderSize (m + k) w) 2 T.volume := by
  obtain ⟨C, hC⟩ := exists_orderSize_le_strip e.bundle.toMetricBundle hk m
  refine ⟨C, fun w hw p hp hp3 => ?_⟩
  set b : ℝ × e.toEnd.Slice → FormSpace := e.toEnd.pull fun x => (1 - stepCutoff 1 (τ x)) • w x
  have hφ : IsSmoothFunction I fun x => 1 - stepCutoff 1 (τ x) :=
    (contDiff_const.sub (contDiff_stepCutoff 1)).contMDiff.comp hτ
  have hb : e.bundle.cylinder.forms.IsSmooth b :=
    MetricFrame.End.isSmooth_pull e.isIdentification.forms (hw.smul hφ) one_pos fun p hp h => by
      rw [hτe p hp, stepCutoff_eq_one h, sub_self, zero_smul]
  have hbw {p : ℝ × e.toEnd.Slice} (hp : 2 < e.toEnd.sign * p.1) : b =ᶠ[𝓝 p] w ∘ e.toEnd.map := by
    have h1 : Continuous fun q : ℝ × e.toEnd.Slice => e.toEnd.sign * q.1 := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage h1).mem_nhds hp] with q hq
    have hq' := (e.toEnd.mem_source_map q).2 (two_pos.trans hq)
    refine (MetricFrame.End.pull_apply _ hq').trans ?_
    rw [Function.comp_apply, hτe q hq', stepCutoff_eq_zero (le_of_eq_of_le (by norm_num)
      (le_of_lt hq)), sub_zero, one_smul]
  have h1 (k : ℕ) {p : ℝ × e.toEnd.Slice} (hp : 2 < e.toEnd.sign * p.1) :
      e.bundle.cylinder.forms.orderSize k b p = F.forms.orderSize k w (e.toEnd.map p) :=
    (MetricBundle.orderSize_congr_of_eventuallyEq k (hbw hp)).trans
      (e.isIdentification.forms.orderSize_comp k ((e.toEnd.mem_source_map p).2 (two_pos.trans hp))
        (hw.isSmoothAt _))
  have hlate {q : ℝ × e.toEnd.Slice} (hq : q ∈ strip e.toEnd.Slice 1 p.1) :
      2 < e.toEnd.sign * q.1 := by
    have h3 : |e.toEnd.sign * (q.1 - p.1)| ≤ 1 := by
      rw [abs_mul, e.toEnd.abs_sign, one_mul]
      exact mem_strip.1 hq
    have h4 := (abs_le.1 h3).1
    linarith
  rw [← h1 m (by linarith)]
  refine (hC b hb p).trans (mul_le_mul' le_rfl ?_)
  have h2 := e.toEnd.isIdentification.map_restrict
  have hg : Measurable (F.forms.orderSize (m + k) w) := MetricBundle.measurable_orderSize _ hw
  calc _ = eLpNorm (F.forms.orderSize (m + k) w ∘ e.toEnd.map) 2
          (e.toEnd.frame.cylinder.volume.restrict (strip e.toEnd.Slice 1 p.1)) :=
        eLpNorm_congr_ae ((ae_restrict_iff' isClosed_strip.measurableSet).2
          (ae_of_all _ fun q hq => h1 _ (hlate hq)))
    _ ≤ eLpNorm (F.forms.orderSize (m + k) w ∘ e.toEnd.map) 2
          (e.toEnd.frame.cylinder.volume.restrict e.toEnd.map.source) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (fun q hq =>
          (e.toEnd.mem_source_map q).2 (two_pos.trans (hlate hq))) le_rfl)
    _ = eLpNorm (F.forms.orderSize (m + k) w) 2 (T.volume.restrict e.toEnd.map.target) := by
        rw [← h2, eLpNorm_map_measure hg.aestronglyMeasurable e.toEnd.isIdentification.aemeasurable]
    _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Sup bounds** over an orbifold with cylindrical ends, by three derivatives more in square
mean. -/
theorem QuaternionBundle.Ends.exists_orderSize_le_eLpNorm {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) (hk : 3 ≤ k) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ w : M → FormSpace, F.forms.IsSmooth w → ∀ x,
      F.forms.orderSize m w x ≤ C * eLpNorm (F.forms.orderSize (m + k) w) 2 T.volume := by
  have : Fintype κ := Fintype.ofFinite κ
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun w _ x => (hM.false x).elim⟩
  have hE : finrank ℝ E = 4 := T.finrank_eq
  obtain ⟨C₀, hC₀⟩ := F.forms.exists_orderSize_le_eLpNorm_of_lt (W.isEndSystem.isCompact_le 3)
    (K' := univ) (by simp) (k := k) (by omega) m
  choose C hC using fun j => exists_orderSize_map_le (e := W.toEnd j) W.isEndSystem.contMDiff
    (W.isEndSystem.apply_map j) hk m
  refine ⟨C₀ + ∑ j, C j, fun w hw x => ?_⟩
  rw [ENNReal.coe_add, add_mul]
  rcases le_or_gt (W.time x) 3 with hx | hx
  · exact ((hC₀ w hw x hx).trans_eq (by rw [Measure.restrict_univ])).trans le_self_add
  obtain ⟨j, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((by norm_num : (0 : ℝ) < 3).trans hx)
  refine ((hC j w hw p hp (W.isEndSystem.apply_map j p hp ▸ hx)).trans
    (mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl)).trans le_add_self
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

/-- **Sequences of one-forms which converge in `L²_k` converge uniformly**, for `k ≥ 3`. -/
theorem QuaternionBundle.Ends.exists_tendstoUniformly {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) (hk : 3 ≤ k) {v : ℕ → M → FormSpace}
    (hv : ∀ n, F.forms.IsSmooth (v n)) (h : Tendsto (fun n : ℕ × ℕ =>
      ∫⁻ x, F.forms.orderSize k (v n.1 - v n.2) x ^ 2 ∂T.volume) atTop (𝓝 0)) :
    ∃ v₀, TendstoUniformly v v₀ atTop := by
  obtain ⟨C, hC⟩ := W.exists_orderSize_le_eLpNorm hk 0
  simp only [MetricBundle.orderSize_zero, zero_add] at hC
  have h1 : Tendsto (fun n : ℕ × ℕ => C * eLpNorm (F.forms.orderSize k (v n.1 - v n.2)) 2 T.volume)
      atTop (𝓝 0) := by
    have h2 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h
    rw [ENNReal.zero_rpow_of_pos one_half_pos] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := C) h2 (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have h2 : UniformCauchySeqOn v atTop univ := fun u hu => by
    obtain ⟨r, hr, hru⟩ := mem_uniformity_edist.1 hu
    rw [prod_atTop_atTop_eq]
    filter_upwards [h1.eventually_lt_const hr] with n hn x _
    refine hru ?_
    rw [edist_eq_enorm_sub]
    exact (hC _ ((hv n.1).sub (hv n.2)) x).trans_lt hn
  exact ⟨fun x => limUnder atTop fun n => v n x, tendstoUniformlyOn_univ.1
    (h2.tendstoUniformlyOn_of_tendsto fun x hx => (h2.cauchySeq hx).tendsto_limUnder)⟩

end FurtherProofs.Orbifold

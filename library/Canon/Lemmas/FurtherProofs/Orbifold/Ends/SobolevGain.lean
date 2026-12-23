/-
The linearised equation gains one derivative on four-orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator

/-!
# One derivative more over an orbifold with ends

On a four-orbifold with finitely many cylindrical ends the derivatives of a one-form up to the order
`m + 1` are bounded in `L²` by those up to the order `m` and by the derivatives up to the order `m`
of its divergence and of the self-dual part of its exterior derivative.  On the compact part this is
the elliptic estimate, and on an end it is that on one strip, moved in time.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_eLpNorm_orderSize_succ_le`
-/

open scoped ENNReal NNReal Quaternion Manifold Topology
open MeasureTheory Set
open FurtherProofs.InstantonKnot (isClosed_strip isCompact_strip isDiracSymbol_valueSymbol
  mem_strip strip strip_subset_interior translate valueSymbol)
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The square of the norm in `L²`. -/
theorem eLpNorm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ≥0∞) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) two_ne_zero

/-- Tiles of length four at the natural numbers overlap at most five times. -/
private theorem tsum_setLIntegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}
    (hs : Measurable s) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∑' j : ℕ, ∫⁻ x in {x | |s x - j| ≤ 2}, f x ∂μ ≤ 5 * ∫⁻ x, f x ∂μ := by
  have hm (j : ℕ) : MeasurableSet {x | |s x - j| ≤ 2} :=
    measurableSet_le (hs.sub_const (j : ℝ)).norm measurable_const
  simp only [← lintegral_indicator (hm _)]
  rw [← lintegral_tsum fun j => hf.indicator (hm j), ← lintegral_const_mul'' _ hf]
  refine lintegral_mono fun x => ?_
  set m := ⌈s x - 2⌉₊
  rw [tsum_eq_sum (s := Finset.Icc m (m + 4)) fun j hj => indicator_of_notMem (fun h => hj ?_) _]
  · refine (Finset.sum_le_card_nsmul _ _ (f x) fun j _ => indicator_le_self _ _ x).trans_eq ?_
    rw [Nat.card_Icc, show m + 4 + 1 - m = 5 by lia, nsmul_eq_mul, Nat.cast_ofNat]
  · obtain ⟨h1, h2⟩ := abs_le.1 (show |s x - j| ≤ 2 from h)
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩
    have h3 := Nat.le_ceil (s x - 2)
    have h4 : (j : ℝ) ≤ m + 4 := by linarith
    exact_mod_cast h4

/-- The first-order equation carries smooth forms to smooth sections. -/
private theorem isSmooth_sum_valueSymbol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {w : X → PiLp 2 fun _ : Fin 4 => V} (hw : F.forms.IsSmooth w) :
    F.values.IsSmooth fun x => ∑ i, valueSymbol V i (F.forms.deriv i w x) := by
  have h1 := (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).isSmooth
    (MetricBundle.isSmooth_gradient hw)
  have h2 : (fun x => ∑ i, valueSymbol V i (F.forms.deriv i w x)) =
      fun x => InstantonKnot.symbolMap (valueSymbol V) (F.forms.gradient w x) := by
    funext x
    rw [InstantonKnot.symbolMap_apply]
    rfl
  rw [h2]
  exact h1

section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **One derivative more on strips** of a cylinder, with one constant for all of them. -/
private theorem exists_eLpNorm_strip_le (F : MetricBundle T V) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ b : ℝ × N → PiLp 2 fun _ : Fin 4 => V, F.cylinder.forms.IsSmooth b → ∀ s : ℝ,
      eLpNorm (F.cylinder.forms.orderSize (m + 1) b) 2 (T.cylinder.volume.restrict (strip N 1 s)) ≤
        C * (eLpNorm (F.cylinder.forms.orderSize m b) 2
            (T.cylinder.volume.restrict (strip N 2 s)) +
          eLpNorm (F.cylinder.values.orderSize m fun p =>
            ∑ i, valueSymbol V i (F.cylinder.forms.deriv i b p)) 2
              (T.cylinder.volume.restrict (strip N 2 s))) := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient I N
  obtain ⟨C, hC⟩ := F.cylinder.isParallelSymbol_valueSymbol.exists_eLpNorm_orderSize_succ_le
    isDiracSymbol_valueSymbol (isCompact_strip (N := N) (r := 1) (s := 0))
      (strip_subset_interior (s := 0) (r' := 2) (by norm_num)) m
  refine ⟨C, fun b hb s => ?_⟩
  have hI := F.isIdentification_translate s
  have hb' : F.cylinder.forms.IsSmooth (b ∘ translate N s) := MetricBundle.isSmooth_iff.2 fun p =>
    (hI.forms.isSmoothAt_comp_iff (mem_univ p)).2 (hb.isSmoothAt _)
  have hD := isSmooth_sum_valueSymbol hb
  have h1 := hC _ hb'
  have h2 (k : ℕ) : F.cylinder.forms.orderSize k (b ∘ translate N s) =
      fun q => F.cylinder.forms.orderSize k b (q.1 + s, q.2) :=
    funext fun p => hI.forms.orderSize_comp k (mem_univ p) (hb.isSmoothAt _)
  have h3 : (F.cylinder.values.orderSize m fun p =>
      ∑ i, valueSymbol V i (F.cylinder.forms.deriv i (b ∘ translate N s) p)) =
      fun q => F.cylinder.values.orderSize m (fun p =>
        ∑ i, valueSymbol V i (F.cylinder.forms.deriv i b p)) (q.1 + s, q.2) := by
    have h4 : (fun p => ∑ i, valueSymbol V i (F.cylinder.forms.deriv i (b ∘ translate N s) p)) =
        (fun p => ∑ i, valueSymbol V i (F.cylinder.forms.deriv i b p)) ∘ translate N s :=
      funext fun p => Finset.sum_congr rfl fun i _ =>
        congrArg _ (hI.forms.deriv_comp (mem_univ p) (hb.isDiffAt _) i)
    rw [h4]
    exact funext fun p => hI.values.orderSize_comp m (mem_univ p) (hD.isSmoothAt _)
  rwa [h2, h2, h3, T.eLpNorm_strip_add (F.cylinder.forms.orderSize (m + 1) b),
    T.eLpNorm_strip_add (F.cylinder.forms.orderSize m b), T.eLpNorm_strip_add
      (F.cylinder.values.orderSize m fun p =>
        ∑ i, valueSymbol V i (F.cylinder.forms.deriv i b p)), zero_add] at h1

end Strip

private theorem add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have h (a b : ℝ≥0∞) (hab : a ≤ b) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
    calc (a + b) ^ 2 ≤ (b + b) ^ 2 := by gcongr
      _ = 4 * b ^ 2 := by ring
      _ ≤ 4 * (a ^ 2 + b ^ 2) := by gcongr; exact le_add_self
  rcases le_total a b with hab | hab
  · exact h a b hab
  · rw [add_comm a, add_comm (a ^ 2)]
    exact h b a hab

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **One derivative more** on the parts of an end between two times. -/
private theorem exists_setLIntegral_le {e : F.End J} {τ : M → ℝ} (hτ : IsSmoothFunction I τ)
    (hτe : ∀ p ∈ e.toEnd.map.source, τ (e.toEnd.map p) = e.toEnd.sign * p.1) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ w : M → FormSpace, F.forms.IsSmooth w → ∀ σ : ℝ, 5 ≤ σ →
      ∫⁻ x in {x | |τ x - σ| ≤ 1} ∩ e.toEnd.map.target, F.forms.orderSize (m + 1) w x ^ 2
          ∂T.volume ≤
        C * ∫⁻ x in {x | |τ x - σ| ≤ 2}, (F.forms.orderSize m w x ^ 2 +
          F.values.orderSize m (fun x => ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w x)) x ^ 2)
            ∂T.volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_strip_le e.bundle.toMetricBundle m
  refine ⟨C ^ 2 * 4, fun w hw σ hσ => ?_⟩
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
  have hD := isSmooth_sum_valueSymbol hw
  have h1 (k : ℕ) {p : ℝ × e.toEnd.Slice} (hp : 2 < e.toEnd.sign * p.1) :
      e.bundle.cylinder.forms.orderSize k b p = F.forms.orderSize k w (e.toEnd.map p) :=
    (MetricBundle.orderSize_congr_of_eventuallyEq k (hbw hp)).trans
      (e.isIdentification.forms.orderSize_comp k ((e.toEnd.mem_source_map p).2 (two_pos.trans hp))
        (hw.isSmoothAt _))
  have h2 {p : ℝ × e.toEnd.Slice} (hp : 2 < e.toEnd.sign * p.1) :
      e.bundle.cylinder.values.orderSize m (fun q => ∑ i, valueSymbol ℍ[ℝ] i
        (e.bundle.cylinder.forms.deriv i b q)) p = F.values.orderSize m (fun x =>
          ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w x)) (e.toEnd.map p) := by
    refine (MetricBundle.orderSize_congr_of_eventuallyEq m ?_).trans
      (e.isIdentification.values.orderSize_comp m
        ((e.toEnd.mem_source_map p).2 (two_pos.trans hp)) (hD.isSmoothAt _))
    have h1 : Continuous fun q : ℝ × e.toEnd.Slice => e.toEnd.sign * q.1 := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage h1).mem_nhds hp] with q hq
    exact Finset.sum_congr rfl fun i _ => congrArg _
      ((MetricBundle.deriv_congr_of_eventuallyEq (hbw hq) i).trans
        (e.isIdentification.forms.deriv_comp ((e.toEnd.mem_source_map q).2 (two_pos.trans hq))
          (hw.isDiffAt _) i))
  have hs (p : ℝ × e.toEnd.Slice) (r : ℝ) : p ∈ strip e.toEnd.Slice r (e.toEnd.sign * σ) ↔
      |e.toEnd.sign * p.1 - σ| ≤ r := by
    rw [mem_strip, ← one_mul |p.1 - _|, ← e.toEnd.abs_sign, ← abs_mul, mul_sub, ← mul_assoc,
      e.toEnd.sign_mul_self, one_mul]
  have hlate {p : ℝ × e.toEnd.Slice} (hp : p ∈ strip e.toEnd.Slice 2 (e.toEnd.sign * σ)) :
      2 < e.toEnd.sign * p.1 := by
    have h3 := abs_le.1 ((hs p 2).1 hp)
    linarith
  have hsub : strip e.toEnd.Slice 2 (e.toEnd.sign * σ) ⊆ e.toEnd.map.source := fun p hp =>
    (e.toEnd.mem_source_map p).2 (two_pos.trans (hlate hp))
  have hτm (r : ℝ) : MeasurableSet {x | |τ x - σ| ≤ r} :=
    measurableSet_le (hτ.continuous.measurable.sub_const σ).norm measurable_const
  set f : M → ℝ≥0∞ := fun x => F.forms.orderSize (m + 1) w x ^ 2
  set g : M → ℝ≥0∞ := fun x => F.forms.orderSize m w x ^ 2 +
    F.values.orderSize m (fun x => ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w x)) x ^ 2
  have hf : Measurable f := (MetricBundle.measurable_orderSize (m + 1) hw).pow_const 2
  have hg : Measurable g := ((MetricBundle.measurable_orderSize m hw).pow_const 2).add
    ((MetricBundle.measurable_orderSize m hD).pow_const 2)
  set μ := e.toEnd.frame.cylinder.volume
  -- both sides over the cylinder
  have h3 : ∫⁻ x in {x | |τ x - σ| ≤ 1} ∩ e.toEnd.map.target, f x ∂T.volume ≤
      ∫⁻ p in strip e.toEnd.Slice 1 (e.toEnd.sign * σ),
        e.bundle.cylinder.forms.orderSize (m + 1) b p ^ 2 ∂μ := by
    rw [← setLIntegral_indicator (hτm 1), ← e.toEnd.isIdentification.lintegral_comp
      (hf.indicator (hτm 1)).aemeasurable,
      ← lintegral_indicator e.toEnd.map.open_source.measurableSet,
      ← lintegral_indicator isClosed_strip.measurableSet]
    refine lintegral_mono fun p => indicator_apply_le' (fun hp => ?_) fun _ => zero_le
    refine indicator_apply_le' (fun hp' => ?_) fun _ => zero_le
    have h4 : |e.toEnd.sign * p.1 - σ| ≤ 1 := hτe p hp ▸ hp'
    rw [indicator_of_mem ((hs p 1).2 h4), h1 _ (hlate ((hs p 2).2 (h4.trans one_le_two)))]
  have h4 : ∫⁻ p in strip e.toEnd.Slice 2 (e.toEnd.sign * σ),
      (e.bundle.cylinder.forms.orderSize m b p ^ 2 +
        e.bundle.cylinder.values.orderSize m (fun q => ∑ i, valueSymbol ℍ[ℝ] i
          (e.bundle.cylinder.forms.deriv i b q)) p ^ 2) ∂μ ≤
      ∫⁻ x in {x | |τ x - σ| ≤ 2}, g x ∂T.volume := by
    refine le_trans (le_of_eq ?_) ((lintegral_mono_set hsub).trans
      ((e.toEnd.isIdentification.lintegral_comp (hg.indicator (hτm 2)).aemeasurable).trans_le
        ((setLIntegral_indicator (hτm 2) _).trans_le (lintegral_mono_set inter_subset_left))))
    refine setLIntegral_congr_fun isClosed_strip.measurableSet fun p hp => ?_
    have h5 : e.toEnd.map p ∈ {x | |τ x - σ| ≤ 2} :=
      (congrArg (|· - σ|) (hτe p (hsub hp))).trans_le ((hs p 2).1 hp)
    beta_reduce
    rw [indicator_of_mem h5, h1 m (hlate hp), h2 (hlate hp)]
  refine h3.trans ?_
  rw [← eLpNorm_sq]
  refine (pow_le_pow_left₀ zero_le (hC b hb _) 2).trans ?_
  rw [mul_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
  refine mul_le_mul' le_rfl ((add_sq_le _ _).trans (mul_le_mul' le_rfl ?_))
  rw [eLpNorm_sq, eLpNorm_sq]
  exact (lintegral_add_left ((MetricBundle.measurable_orderSize m hb).pow_const 2)
    _).symm.trans_le h4

/-- **One derivative more** over an orbifold with cylindrical ends. -/
theorem QuaternionBundle.Ends.exists_eLpNorm_orderSize_succ_le {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ w : M → FormSpace, F.forms.IsSmooth w →
      eLpNorm (F.forms.orderSize (m + 1) w) 2 T.volume ≤
        C * (eLpNorm (F.forms.orderSize m w) 2 T.volume +
          eLpNorm (F.values.orderSize m fun x => ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w x)) 2
            T.volume) := by
  have : Fintype κ := Fintype.ofFinite κ
  have hτ := W.isEndSystem.contMDiff
  have hτc := hτ.continuous
  have hK : {x | W.time x ≤ 4} ⊆ interior {x | W.time x ≤ 5} := by
    refine Subset.trans (fun x hx => ?_) (interior_maximal (t := {x | W.time x < 5})
      (fun x hx => ?_) (isOpen_lt hτc continuous_const))
    · exact lt_of_le_of_lt (b := (4 : ℝ)) hx (by norm_num)
    · exact le_of_lt (a := W.time x) hx
  obtain ⟨C₀, hC₀⟩ := F.isParallelSymbol_valueSymbol.exists_eLpNorm_orderSize_succ_le
    isDiracSymbol_valueSymbol (W.isEndSystem.isCompact_le 4) hK m
  choose C hC using fun k => exists_setLIntegral_le (e := W.toEnd k) hτ
    (W.isEndSystem.apply_map k) m
  refine ⟨NNReal.sqrt (C₀ ^ 2 * 4 + ∑ k, C k * 5), fun w hw => ?_⟩
  have hD := isSmooth_sum_valueSymbol hw
  set f : M → ℝ≥0∞ := fun x => F.forms.orderSize (m + 1) w x ^ 2
  set g : M → ℝ≥0∞ := fun x => F.forms.orderSize m w x ^ 2 +
    F.values.orderSize m (fun x => ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w x)) x ^ 2
  have hf : Measurable f := (MetricBundle.measurable_orderSize (m + 1) hw).pow_const 2
  have hg : Measurable g := ((MetricBundle.measurable_orderSize m hw).pow_const 2).add
    ((MetricBundle.measurable_orderSize m hD).pow_const 2)
  -- the compact part
  have h1 : ∫⁻ x in {x | W.time x ≤ 4}, f x ∂T.volume ≤ C₀ ^ 2 * 4 * ∫⁻ x, g x ∂T.volume := by
    rw [← eLpNorm_sq]
    refine (pow_le_pow_left₀ zero_le (hC₀ w hw) 2).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul' le_rfl ((add_sq_le _ _).trans (mul_le_mul' le_rfl ?_))
    rw [eLpNorm_sq, eLpNorm_sq]
    exact (lintegral_add_left ((MetricBundle.measurable_orderSize m hw).pow_const 2)
      _).symm.trans_le (setLIntegral_le_lintegral _ _)
  -- the ends
  have h2 (k : κ) : ∑' j : ℕ, ∫⁻ x in {x | |W.time x - (5 + j)| ≤ 1} ∩ (W.toEnd k).toEnd.map.target,
      f x ∂T.volume ≤ C k * 5 * ∫⁻ x, g x ∂T.volume := by
    refine (ENNReal.tsum_le_tsum fun j : ℕ => hC k w hw (5 + j)
      (le_add_of_nonneg_right j.cast_nonneg)).trans ?_
    rw [ENNReal.tsum_mul_left, mul_assoc]
    refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_)
      (tsum_setLIntegral_le (hτc.measurable.sub_const 5) hg.aemeasurable))
    simp only [sub_sub]
    rfl
  have h3 : ∫⁻ x, f x ∂T.volume ≤ (C₀ ^ 2 * 4 + ∑ k, C k * 5 : ℝ≥0) * ∫⁻ x, g x ∂T.volume := by
    have h4 : univ ⊆ {x | W.time x ≤ 4} ∪ ⋃ k, ⋃ j : ℕ, {x | |W.time x - (5 + j)| ≤ 1} ∩
        (W.toEnd k).toEnd.map.target := fun x _ => by
      rcases le_or_gt (W.time x) 4 with hx | hx
      · exact .inl hx
      have h5 := Nat.floor_le (sub_pos.2 hx).le
      have h6 := Nat.lt_floor_add_one (W.time x - 4)
      have h7 : |W.time x - (5 + (⌊W.time x - 4⌋₊ : ℝ))| ≤ 1 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((by norm_num : (0 : ℝ) < 4).trans hx)
      exact .inr (mem_iUnion₂.2 ⟨k, _, h7, (W.toEnd k).toEnd.map.map_source hp⟩)
    rw [← setLIntegral_univ]
    refine (lintegral_mono_set h4).trans ((lintegral_union_le _ _ _).trans ?_)
    push_cast
    rw [add_mul, Finset.sum_mul]
    refine add_le_add h1 ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun k _ => (lintegral_iUnion_le _ _).trans (h2 k)
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_sq, mul_pow, ← ENNReal.coe_pow,
    NNReal.sq_sqrt]
  refine h3.trans (mul_le_mul' le_rfl ?_)
  rw [add_sq, add_right_comm, eLpNorm_sq, eLpNorm_sq,
    ← lintegral_add_left ((MetricBundle.measurable_orderSize m hw).pow_const 2)]
  exact le_self_add

end FurtherProofs.Orbifold

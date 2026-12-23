/-
Gauge transformations of local class `L²_1` on twisted framed manifolds and their limits.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalRellich
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TailAverages

/-!
# Weak gauge transformations

A twisted function `u` with values in the unit quaternions which has weak derivatives in `L²` on
compact sets carries a form `A` to the form `B` with `du = u B - A u`.  The class is closed: if
`u n` carries `A₀` to `A + b n`, and the `b n` are bounded in `L²`, then a limit of the `u n`
carries `A₀` to `A + p` for a limit `p` of convex combinations of the `b n`.

## Main definition

* `FurtherProofs.PropertyP.IsWeakGauge he q A B u`: weak gauge transformations.

## Main result

* `FurtherProofs.PropertyP.exists_weakGauge_limit`: the class is closed.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {G : Type*} [Group G] [MulAction G M]

/-- The twisted unit function `u` of local class `L²_1` carries the form `A` to the form `B`. -/
structure IsWeakGauge {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (q : G → ℍ[ℝ]) (A B : ι → M → ℍ[ℝ]) (u : M → ℍ[ℝ]) : Prop where
  norm_eq_one (x : M) : ‖u x‖ = 1
  smul_mul (g : G) (x : M) : u (g • x) * q g = q g * u x
  isLocalJet : IsLocalJet he u fun i x => u x * B i x - A i x * u x

theorem IsWeakGauge.aestronglyMeasurable [SigmaCompactSpace M] {e : ι → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} {A B : ι → M → ℍ[ℝ]} {u : M → ℍ[ℝ]}
    (hu : IsWeakGauge he q A B u) : AEStronglyMeasurable u (frameVolume e) :=
  aestronglyMeasurable_of_restrict fun K hK => (hu.isLocalJet.memLp K hK).1

section Limit

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Products with unit functions. -/
theorem memLp_unit_mul {p : ℝ≥0∞} {u f : X → ℍ[ℝ]} (hu : AEStronglyMeasurable u ν)
    (h1 : ∀ x, ‖u x‖ = 1) (hf : MemLp f p ν) :
    MemLp (fun x => u x * f x) p ν ∧ MemLp (fun x => f x * u x) p ν :=
  ⟨hf.of_le (hu.mul hf.1) (ae_of_all _ fun x => by rw [norm_mul, h1, one_mul]),
    hf.of_le (hf.1.mul hu) (ae_of_all _ fun x => by rw [norm_mul, h1, mul_one])⟩

/-- The product of a null sequence in `L²` and a bounded one is a null sequence in `L¹`. -/
theorem convergesInMean_one_mul_bounded {F : ℕ → X → ℍ[ℝ]} (hF : ConvergesInMean 2 ν F 0)
    {B : ℕ → X → ℍ[ℝ]} (hB : ∀ n, MemLp (B n) 2 ν) {R : ℝ≥0} (hR : ∀ n, eLpNorm (B n) 2 ν ≤ R) :
    ConvergesInMean 1 ν (fun n x => F n x * B n x) 0 := by
  have hle : ∀ n, eLpNorm (fun x => F n x * B n x) 1 ν ≤ eLpNorm (F n) 2 ν * eLpNorm (B n) 2 ν :=
    fun n => by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (r := 1) (hF.1 n).1 (hB n).1
        (fun v w : ℍ[ℝ] => v * w) 1 (ae_of_all _ fun x => by rw [one_mul, nnnorm_mul])
  refine ⟨fun n => ⟨(hF.1 n).1.mul (hB n).1, (hle n).trans_lt
    (ENNReal.mul_lt_top (hF.1 n).2 (hB n).2)⟩, MemLp.zero, ?_⟩
  have h1 : Tendsto (fun n => eLpNorm (F n) 2 ν * R) atTop (𝓝 0) := by
    have h2 := hF.2.2
    simp only [sub_zero] at h2
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr (ENNReal.coe_ne_top (r := R)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  simp only [sub_zero]
  exact (hle n).trans (mul_le_mul' le_rfl (hR n))

end Limit

variable {q : G → ℍ[ℝ]}

omit [TopologicalSpace M] [MeasurableSpace M] in
/-- The limit of a sequence of twisted unit functions where they converge. -/
private theorem exists_unit_limit (hq : ∀ g, q g ≠ 0) {u : ℕ → M → ℍ[ℝ]}
    (h1 : ∀ n x, ‖u n x‖ = 1) (h2 : ∀ n (g : G) x, u n (g • x) * q g = q g * u n x) :
    ∃ v : M → ℍ[ℝ], (∀ x, ‖v x‖ = 1) ∧ (∀ (g : G) x, v (g • x) * q g = q g * v x) ∧
      ∀ x y, Tendsto (fun n => u n x) atTop (𝓝 y) → v x = y := by
  classical
  set v : M → ℍ[ℝ] := fun x =>
    if h : ∃ y, Tendsto (fun n => u n x) atTop (𝓝 y) then h.choose else 1 with hv
  have key : ∀ x y, Tendsto (fun n => u n x) atTop (𝓝 y) → v x = y := fun x y h => by
    have hex : ∃ y, Tendsto (fun n => u n x) atTop (𝓝 y) := ⟨y, h⟩
    rw [hv]
    simp only [dif_pos hex]
    exact tendsto_nhds_unique hex.choose_spec h
  have hone : ∀ x, (¬∃ y, Tendsto (fun n => u n x) atTop (𝓝 y)) → v x = 1 := fun x h => by
    rw [hv]
    simp only [dif_neg h]
  have hug : ∀ n (g : G) x, u n (g • x) = q g * u n x * (q g)⁻¹ := fun n g x => by
    rw [← h2, mul_assoc, mul_inv_cancel₀ (hq g), mul_one]
  have hstep : ∀ (g : G) x y, Tendsto (fun n => u n x) atTop (𝓝 y) →
      Tendsto (fun n => u n (g • x)) atTop (𝓝 (q g * y * (q g)⁻¹)) := fun g x y h => by
    simp only [hug]
    exact (h.const_mul (q g)).mul_const _
  refine ⟨v, fun x => ?_, fun g x => ?_, key⟩
  · by_cases h : ∃ y, Tendsto (fun n => u n x) atTop (𝓝 y)
    · obtain ⟨y, hy⟩ := h
      rw [key x y hy]
      exact tendsto_nhds_unique hy.norm (by simp only [h1]; exact tendsto_const_nhds)
    · rw [hone x h, norm_one]
  · by_cases h : ∃ y, Tendsto (fun n => u n x) atTop (𝓝 y)
    · obtain ⟨y, hy⟩ := h
      rw [key x y hy, key _ _ (hstep g x y hy), mul_assoc, inv_mul_cancel₀ (hq g), mul_one]
    · have h' : ¬∃ y, Tendsto (fun n => u n (g • x)) atTop (𝓝 y) := fun ⟨y, hy⟩ => by
        refine h ⟨(q g)⁻¹ * y * q g, ?_⟩
        have h3 := (hy.const_mul (q g)⁻¹).mul_const (q g)
        simp only [hug] at h3
        refine h3.congr fun n => ?_
        rw [mul_assoc (q g), ← mul_assoc, inv_mul_cancel₀ (hq g), one_mul, mul_assoc,
          inv_mul_cancel₀ (hq g), mul_one]
      rw [hone x h, hone _ h', one_mul, mul_one]

variable [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- **Weak gauge transformations form a closed class.** -/
theorem exists_weakGauge_limit (hq : ∀ g, q g ≠ 0) {A₀ A : Fin 4 → M → ℍ[ℝ]}
    (hA₀ : ∀ i (K : Set M), IsCompact K → MemLp (A₀ i) 2 ((frameVolume e).restrict K))
    (hA : ∀ i (K : Set M), IsCompact K → MemLp (A i) 2 ((frameVolume e).restrict K))
    {b : ℕ → M → FormSpace} (hb : ∀ n, MemLp (b n) 2 (frameVolume e)) {R : ℝ≥0}
    (hR : ∀ n, eLpNorm (b n) 2 (frameVolume e) ≤ R) {u : ℕ → M → ℍ[ℝ]}
    (hu : ∀ n, IsWeakGauge he q A₀ (fun i x => A i x + b n x i) (u n)) :
    ∃ (φ : ℕ → ℕ) (w : ℕ → ℕ →₀ ℝ) (p : M → FormSpace) (v : M → ℍ[ℝ]), StrictMono φ ∧
      (∀ n, IsTailWeight n (w n)) ∧ ConvergesInMean 2 (frameVolume e)
        (fun n x => (w n).sum fun k a => a • b (φ k) x) p ∧
      (∀ᵐ x ∂frameVolume e, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x))) ∧
      ∀ p' : M → FormSpace, p =ᵐ[frameVolume e] p' →
        IsWeakGauge he q A₀ (fun i x => A i x + p' x i) v := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set μ := frameVolume e
  have hfin : ∀ {K : Set M}, IsCompact K → IsFiniteMeasure (μ.restrict K) := fun hK => ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hbi : ∀ n i, MemLp (fun x => b n x i) 2 μ := fun n i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp' (hb n)
  have hbiR : ∀ n i, eLpNorm (fun x => b n x i) 2 μ ≤ R := fun n i =>
    (eLpNorm_mono fun x => PiLp.norm_apply_le (b n x) i).trans (hR n)
  have hum : ∀ n {K : Set M}, IsCompact K → AEStronglyMeasurable (u n) (μ.restrict K) :=
    fun n K hK => ((hu n).isLocalJet.memLp K hK).1
  -- a subsequence converges on compact sets
  obtain ⟨φ, f, hφ, hf, hae⟩ := exists_subseq_convergesLocally (fun n => (hu n).isLocalJet)
    fun K hK => by
      have := hfin hK
      set ν := μ.restrict K
      set C : ℝ≥0∞ := eLpNorm (fun _ : M => (1 : ℍ[ℝ])) 2 ν +
        ((∑ i, eLpNorm (A i) 2 ν) + R + ∑ i, eLpNorm (A₀ i) 2 ν)
      have hC : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨(memLp_const 1).eLpNorm_ne_top,
        ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
          ⟨(ENNReal.sum_lt_top.2 fun i _ => (hA i K hK).2).ne, ENNReal.coe_ne_top⟩,
          (ENNReal.sum_lt_top.2 fun i _ => (hA₀ i K hK).2).ne⟩⟩
      refine ⟨C.toNNReal, fun n => ?_⟩
      rw [ENNReal.coe_toNNReal hC]
      refine ⟨le_add_right (eLpNorm_mono fun x => by rw [(hu n).norm_eq_one, norm_one]),
        fun i => le_add_left ?_⟩
      have h1 := memLp_unit_mul (hum n hK) (hu n).norm_eq_one
        ((hA i K hK).add ((hbi n i).restrict K))
      have h2 := memLp_unit_mul (hum n hK) (hu n).norm_eq_one (hA₀ i K hK)
      refine (eLpNorm_sub_le h1.1.1 h2.2.1 one_le_two).trans (add_le_add ?_ ?_)
      · refine (eLpNorm_mono (g := A i + fun x => b n x i) fun x => by
          rw [norm_mul, (hu n).norm_eq_one, one_mul]).trans
          ((eLpNorm_add_le (hA i K hK).1 (hbi n i).1.restrict one_le_two).trans (add_le_add
            (Finset.single_le_sum (f := fun i => eLpNorm (A i) 2 ν) (fun _ _ => zero_le)
              (Finset.mem_univ i))
            ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbiR n i))))
      · exact (eLpNorm_mono fun x => by rw [norm_mul, (hu n).norm_eq_one, mul_one]).trans
          (Finset.single_le_sum (f := fun i => eLpNorm (A₀ i) 2 ν) (fun _ _ => zero_le)
            (Finset.mem_univ i))
  obtain ⟨v, hv1, hv2, hv⟩ := exists_unit_limit hq (fun n => (hu (φ n)).norm_eq_one)
    fun n => (hu (φ n)).smul_mul
  have hfv : f =ᵐ[μ] v := hae.mono fun x hx => (hv x _ hx).symm
  obtain ⟨w, p, hw, hp⟩ := exists_tailSum_convergesInMean (fun n => hb (φ n)) fun n => hR (φ n)
  have hUv : ConvergesLocally 2 μ (fun n => u (φ n)) v := fun K hK =>
    (hf K hK).congr (fun _ => ae_eq_refl _) (ae_restrict_of_ae hfv)
  refine ⟨φ, w, p, v, hφ, hw, hp, ?_, fun p' hpp' => ⟨hv1, hv2, fun K hK => (hUv K hK).2.1,
    fun i K hK => ?_, fun i => ?_⟩⟩
  · filter_upwards [hae] with x hx
    rwa [hv x _ hx]
  · have hp'i : MemLp (fun x => p' x i) 2 μ :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp' (hp.2.1.ae_eq hpp')
    exact (memLp_unit_mul (hUv K hK).2.1.1 hv1 ((hA i K hK).add (hp'i.restrict K))).1.sub
      (memLp_unit_mul (hUv K hK).2.1.1 hv1 (hA₀ i K hK)).2
  -- the weak derivative of the limit
  refine isWeakFrameDeriv_of_convergesLocally
    (F := fun n x => (w n).sum fun k a => a • u (φ k) x)
    (G := fun n x => (w n).sum fun k a =>
      a • (u (φ k) x * (A i x + b (φ k) x i) - A₀ i x * u (φ k) x)) (fun n => ?_) ?_ ?_
  · exact isWeakFrameDeriv_finsetSum (w n).support fun k _ =>
      ((hu (φ k)).isLocalJet.isWeakFrameDeriv i).const_smul (w n k)
  · exact ConvergesLocally.of_two fun K hK => convergesInMean_tailSum (hUv K hK) hw
  intro K hK
  have := hfin hK
  set ν := μ.restrict K
  have hU := hUv K hK
  have hnull : ConvergesInMean 2 ν (fun k x => u (φ k) x - v x) 0 :=
    ⟨fun k => (hU.1 k).sub hU.2.1, MemLp.zero, by
      simp only [sub_zero]
      exact hU.2.2⟩
  have h1 : ConvergesInMean 1 ν (fun n x => (w n).sum fun k a =>
      a • ((u (φ k) x - v x) * (A i x + b (φ k) x i))) 0 :=
    convergesInMean_tailSum (convergesInMean_one_mul_bounded hnull
      (fun k => (hA i K hK).add ((hbi (φ k) i).restrict K))
      (R := (eLpNorm (A i) 2 ν).toNNReal + R) fun k => by
        rw [ENNReal.coe_add, ENNReal.coe_toNNReal (hA i K hK).eLpNorm_ne_top]
        exact (eLpNorm_add_le (hA i K hK).1 (hbi _ i).1.restrict one_le_two).trans (add_le_add
          le_rfl ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbiR _ i)))) hw
  have hpK : ConvergesInMean 2 ν (fun n x => (w n).sum fun k a => a • b (φ k) x) p' :=
    (ConvergesInMean.congr (ν := ν) ⟨fun n => (hp.1 n).restrict K, hp.2.1.restrict K,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp.2.2 (fun _ => zero_le)
        fun n => eLpNorm_mono_measure _ Measure.restrict_le_self⟩ (fun _ => ae_eq_refl _)
      (ae_restrict_of_ae hpp'))
  have h2 : ConvergesInMean 1 ν (fun n x => v x * (A i x + ((w n).sum fun k a =>
      a • b (φ k) x) i)) fun x => v x * (A i x + p' x i) :=
    convergesInMean_one_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (.const hU.2.1)
      ((ConvergesInMean.const (hA i K hK)).add
        (hpK.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)))
  have h3 : ConvergesInMean 1 ν (fun n x => A₀ i x * (w n).sum fun k a => a • u (φ k) x)
      fun x => A₀ i x * v x :=
    convergesInMean_one_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (.const (hA₀ i K hK))
      (convergesInMean_tailSum hU hw)
  refine ((h1.add h2).add (h3.clm (-ContinuousLinearMap.id ℝ ℍ[ℝ]))).congr
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have h4 : v x * A i x = (w n).sum fun _ a => a • (v x * A i x) := by
      rw [Finsupp.sum, ← Finset.sum_smul]
      exact (one_smul ℝ (v x * A i x)).symm.trans (congrArg (· • _) (hw n).sum_eq_one.symm)
    have h5 : ((w n).sum fun k a => a • b (φ k) x) i = (w n).sum fun k a => a • b (φ k) x i := by
      simp only [Finsupp.sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
    simp only [Pi.add_apply, _root_.neg_apply, ContinuousLinearMap.id_apply]
    rw [h5, mul_add (v x), h4]
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      mul_smul_comm, ← smul_neg, ← smul_add]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    noncomm_ring
  · simp only [Pi.add_apply, _root_.neg_apply, ContinuousLinearMap.id_apply, zero_add,
      sub_eq_add_neg]

end FurtherProofs.PropertyP

/-
Perturbations of the equation of anti-self-duality and weak gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.GaugeVariation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.HomDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Minimiser
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedApprox

/-!
# Perturbations and weak gauge transformations

A perturbation `P` is equivariant in the form of an estimate: a smooth function `f` intertwines the
values at two connections `a` and `A` up to averages of `df + a f - f A`.  On a manifold with slow
cut-offs the estimate in `L²` passes to twisted unit functions of local class `L²_1`, and `a` may be
a limit of smooth connections.  So if a weak gauge transformation `u` carries `A₀` to `A + b`, the
value at `A₀`, transformed by `u`, differs from that at `A` by a multiple of the norm of `b`.

## Main definitions

* `FurtherProofs.PropertyP.intertwiningError P a A f`: the form by which `f` fails to intertwine
  the values.
* `FurtherProofs.PropertyP.HasPerturbation P A₀ Q`: the value `Q` of the perturbation at a limit
  `A₀` of smooth connections.

## Main results

* `FurtherProofs.PropertyP.eLpNorm_intertwiningError_le_of_isLocalJet`: the estimate for weak
  functions.
* `FurtherProofs.PropertyP.HasPerturbation.eLpNorm_sub_le`: weak gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Mean

variable {X V : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V] {p : ℝ≥0∞}

/-- The norm of a limit almost everywhere is bounded by the limit of bounds. -/
theorem eLpNorm_le_of_ae_tendsto {F : ℕ → X → V} {f : X → V}
    (hF : ∀ n, AEStronglyMeasurable (F n) ν)
    (hf : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x))) {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hc : Tendsto c atTop (𝓝 C)) (h : ∀ n, eLpNorm (F n) p ν ≤ c n) : eLpNorm f p ν ≤ C :=
  (Lp.eLpNorm_lim_le_liminf_eLpNorm hF f hf).trans
    ((liminf_le_liminf (Eventually.of_forall h)).trans hc.liminf_eq.le)

/-- The norms of a sequence which converges in the mean. -/
theorem tendsto_eLpNorm_of_convergesInMean [Fact (1 ≤ p)] {F : ℕ → X → V} {f : X → V}
    (h : ConvergesInMean p ν F f) :
    Tendsto (fun n => eLpNorm (F n) p ν) atTop (𝓝 (eLpNorm f p ν)) := by
  have h1 := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h.1 _ h.2.1).2 h.2.2).enorm
  simpa only [Lp.enorm_toLp] using h1

end Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} (P : Perturbation (I := I) e q)
  {a A : Fin 4 → M → ℍ[ℝ]}

/-- The form by which `f` fails to intertwine the values of the perturbation. -/
def intertwiningError (a A : Fin 4 → M → ℍ[ℝ]) (f : M → ℍ[ℝ]) : M → FormSpace :=
  selfDualForm fun i x => f x * P.toFun A i x - P.toFun a i x * f x

omit [BoundarylessManifold I M] in
theorem aestronglyMeasurable_intertwiningError (ha : IsConnection I q a) (hA : IsConnection I q A)
    {f : M → ℍ[ℝ]} (hf : AEStronglyMeasurable f (frameVolume e)) :
    AEStronglyMeasurable (intertwiningError P a A f) (frameVolume e) := by
  refine aestronglyMeasurable_form fun i => Fin.cases aestronglyMeasurable_const (fun i => ?_) i
  exact (hf.mul (P.contMDiff i hA).continuous.aestronglyMeasurable).sub
    ((P.contMDiff i ha).continuous.aestronglyMeasurable.mul hf)

omit [BoundarylessManifold I M] in
/-- The estimate for smooth functions. -/
theorem eLpNorm_intertwiningError_le (he : IsLocalFrameOn I E ∞ e univ) (ha : IsConnection I q a)
    (hA : IsConnection I q A) {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hfq : IsTwisted q f) : eLpNorm (intertwiningError P a A f) 2 (frameVolume e) ≤
      4 * P.majorant.bound * eLpNorm
        (fun x => (WithLp.toLp 2 fun i => homDeriv e a A f i x : FormSpace)) 2 (frameVolume e) := by
  have hc : ∀ i, Continuous (homDeriv e a A f i) := fun i =>
    (contMDiff_homDeriv he (fun i => (ha i).1) (fun i => (hA i).1) hf i).continuous
  have h1 : Measurable (formSize (homDeriv e a A f)) :=
    Finset.measurable_fun_sum _ fun i _ => (hc i).enorm.measurable
  calc eLpNorm (intertwiningError P a A f) 2 (frameVolume e)
      ≤ eLpNorm (P.majorant.toFun (formSize (homDeriv e a A f))) 2 (frameVolume e) :=
        eLpNorm_mono_enorm fun x => (enorm_selfDualForm_le _ _).trans
          (P.formSize_mul_sub_le x ha hA hf hfq)
    _ ≤ P.majorant.bound * eLpNorm (formSize (homDeriv e a A f)) 2 (frameVolume e) :=
        P.majorant.eLpNorm_le h1 one_le_two
    _ ≤ _ := by
        rw [mul_comm (4 : ℝ≥0∞), mul_assoc]
        exact mul_le_mul' le_rfl (eLpNorm_formSize_le
          (fun x => (WithLp.toLp 2 fun i => homDeriv e a A f i x : FormSpace)) 2 _)

variable [Fintype G] [T2Space M] [SigmaCompactSpace M]

/-- The estimate for the product of a weak function and a cut-off. -/
theorem eLpNorm_smul_intertwiningError_le (ht : IsTwist e q) (ha : IsConnection I q a)
    (hA : IsConnection I q A) {u : M → ℍ[ℝ]} {g : Fin 4 → M → ℍ[ℝ]} (hu : IsLocalJet he u g)
    (hu1 : ∀ x, ‖u x‖ ≤ 1) (huq : IsTwisted q u) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχc : HasCompactSupport χ) (hχG : ∀ (g : G) x, χ (g • x) = χ x) :
    eLpNorm (fun x => χ x • intertwiningError P a A u x) 2 (frameVolume e) ≤
      4 * P.majorant.bound * eLpNorm (fun x => (WithLp.toLp 2 fun i =>
        χ x • (g i x + a i x * u x - u x * A i x) + frameDeriv e i χ x • u x : FormSpace)) 2
          (frameVolume e) := by
  obtain ⟨w, hw, hwq, hwae, hwu, hwd⟩ := hu.exists_twisted_approx ht hu1 huq
  set μ := frameVolume e
  set K := tsupport χ
  have hK : IsCompact K := hχc
  set f : ℕ → M → ℍ[ℝ] := fun n x => χ x • w n x
  have hf : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (f n) := fun n => hχ.smul (hw n)
  have hfq : ∀ n, IsTwisted q (f n) := fun n => (hwq n).smul hχG
  have hχd : ∀ i, Continuous (frameDeriv e i χ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hχ (by simp)
  -- the derivatives converge
  have hd : ∀ n i x, homDeriv e a A (f n) i x =
      χ x • (frameDeriv e i (w n) x + a i x * w n x - w n x * A i x) +
        frameDeriv e i χ x • w n x := fun n i x => by
    rw [homDeriv_apply, frameDeriv_fun_smul e i (hχ.mdifferentiableAt (by simp))
      ((hw n).mdifferentiableAt (by simp))]
    simp only [f, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    abel
  have h1 : ConvergesInMean 2 (μ.restrict K)
      (fun n x => (WithLp.toLp 2 fun i => homDeriv e a A (f n) i x : FormSpace))
      fun x => WithLp.toLp 2 fun i =>
        χ x • (g i x + a i x * u x - u x * A i x) + frameDeriv e i χ x • u x :=
    convergesInMean_toLp (F := fun i n x => homDeriv e a A (f n) i x) (f := fun i x =>
        χ x • (g i x + a i x * u x - u x * A i x) + frameDeriv e i χ x • u x) fun i => by
      have h2 := convergesInMean_field (L := fun x => χ x • ContinuousLinearMap.id ℝ ℍ[ℝ])
        (hχ.continuous.smul continuous_const) hK ENNReal.ofNat_ne_top (hwd i K hK)
      have h3 := convergesInMean_field (L := fun x =>
          χ x • (ContinuousLinearMap.mul ℝ ℍ[ℝ] (a i x) -
            (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (A i x)) +
              frameDeriv e i χ x • ContinuousLinearMap.id ℝ ℍ[ℝ])
        ((hχ.continuous.smul (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp
          (ha i).1.continuous).sub ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp
            (hA i).1.continuous))).add ((hχd i).smul continuous_const)) hK ENNReal.ofNat_ne_top
        (hwu K hK)
      refine (h2.add h3).congr (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · simp [hd, smul_sub, smul_add]
        abel
      · simp [smul_sub, smul_add]
        abel
  have h0 : ∀ {v : M → FormSpace}, (∀ x ∉ K, v x = 0) →
      eLpNorm v 2 (μ.restrict K) = eLpNorm v 2 μ := fun hv =>
    eLpNorm_restrict_eq_of_support_subset fun x hx => by_contra fun h => hx (hv x h)
  have hoff : ∀ x ∉ K, χ x = 0 ∧ ∀ i, frameDeriv e i χ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx⟩
  have h2 := tendsto_eLpNorm_of_convergesInMean h1
  rw [h0 fun x hx => by
    ext i : 1
    simp [hoff x hx]] at h2
  have h3 : ∀ n, eLpNorm (fun x => (WithLp.toLp 2 fun i => homDeriv e a A (f n) i x : FormSpace)) 2
      (μ.restrict K) = _ := fun n => h0 fun x hx => by
    ext i : 1
    simp [hd, hoff x hx]
  simp only [h3] at h2
  refine eLpNorm_le_of_ae_tendsto (F := fun n => intertwiningError P a A (f n)) (fun n => ?_) ?_
    (ENNReal.Tendsto.const_mul h2 (Or.inr (by finiteness)))
    fun n => eLpNorm_intertwiningError_le P he ha hA (hf n) (hfq n)
  · exact (continuous_selfDualForm fun i => ((hf n).continuous.mul
      (P.contMDiff i hA).continuous).sub ((P.contMDiff i ha).continuous.mul
        (hf n).continuous)).aestronglyMeasurable
  · filter_upwards [hwae] with x hx
    have h4 : ∀ v : M → ℍ[ℝ], intertwiningError P a A (fun y => χ y • v y) x =
        χ x • intertwiningError P a A v x := fun v => by
      rw [intertwiningError, intertwiningError, ← selfDualForm_smul]
      refine congrArg (WithLp.toLp 2) (congrArg _ (funext fun i => ?_))
      simp only [Pi.smul_apply, smul_sub, smul_mul_assoc, mul_smul_comm]
    simp only [f, h4]
    refine Tendsto.const_smul ((PiLp.continuous_toLp 2 _).tendsto _ |>.comp
      (tendsto_pi_nhds.2 fun i => ?_)) _
    refine Fin.cases tendsto_const_nhds (fun i => ?_) i
    exact (hx.mul_const _).sub (hx.const_mul _)

/-- **The estimate for weak functions**, if the manifold has slow cut-offs. -/
theorem eLpNorm_intertwiningError_le_of_isLocalJet (ht : IsTwist e q) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) (ha : IsConnection I q a) (hA : IsConnection I q A) {u : M → ℍ[ℝ]}
    {g : Fin 4 → M → ℍ[ℝ]} (hu : IsLocalJet he u g) (hu1 : ∀ x, ‖u x‖ ≤ 1) (huq : IsTwisted q u)
    (hum : AEStronglyMeasurable u (frameVolume e))
    {c : M → FormSpace} (hc : MemLp c 2 (frameVolume e))
    (hgc : ∀ x i, c x i = g i x + a i x * u x - u x * A i x) :
    eLpNorm (intertwiningError P a A u) 2 (frameVolume e) ≤
      4 * P.majorant.bound * eLpNorm c 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  have hχd : ∀ n i, Continuous (frameDeriv e i (χ n)) := fun n i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
      (hχ.contMDiff n) (by simp)
  have h1 : ConvergesInMean 2 μ (fun n x => χ n x • c x) c :=
    convergesInMean_clm_apply ENNReal.ofNat_ne_top
      (L := fun n x => χ n x • ContinuousLinearMap.id ℝ FormSpace) (C := 1)
      (fun n => (hχ.contMDiff n).continuous.aestronglyMeasurable.smul_const _)
      (fun n => ae_of_all _ fun x => by
        rw [norm_smul]
        exact mul_le_one₀ (hχ.abs_le_one n x) (norm_nonneg _) ContinuousLinearMap.norm_id_le)
      (.const hc) (ae_of_all _ fun x => by simpa using (hχ.tendsto x).smul_const (c x))
  have h2 : ∀ i, ConvergesInMean 2 μ (fun n x => frameDeriv e i (χ n) x • u x) fun _ => 0 :=
    fun i => by
      have h3 : ∀ n x, ‖frameDeriv e i (χ n) x • u x‖ ≤ ‖frameDeriv e i (χ n) x‖ := fun n x => by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hu1 x)
      refine ⟨fun n => ((hχd n i).memLp_of_hasCompactSupport
        (hasCompactSupport_frameDeriv e i (hχ.hasCompactSupport n))).of_le
          ((hχd n i).aestronglyMeasurable.smul hum) (ae_of_all _ (h3 n)), MemLp.zero, ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hχ.tendsto_deriv i)
        (fun _ => zero_le) fun n => ?_
      refine eLpNorm_mono fun x => ?_
      simpa using h3 n x
  have h3 := tendsto_eLpNorm_of_convergesInMean (h1.add (convergesInMean_toLp h2))
  have h4 : (c + fun _ => (WithLp.toLp 2 fun _ => 0 : FormSpace)) = c := add_zero c
  rw [h4] at h3
  refine eLpNorm_le_of_ae_tendsto (F := fun n x => χ n x • intertwiningError P a A u x)
    (fun n => (hχ.contMDiff n).continuous.aestronglyMeasurable.smul ?_) (ae_of_all _ fun x => ?_)
    (ENNReal.Tendsto.const_mul h3 (Or.inr (by finiteness))) fun n => ?_
  · exact aestronglyMeasurable_intertwiningError P ha hA hum
  · simpa using (hχ.tendsto x).smul_const (intertwiningError P a A u x)
  · refine (eLpNorm_smul_intertwiningError_le P ht ha hA hu hu1 huq (hχ.contMDiff n)
      (hχ.hasCompactSupport n) (hχ.smul n)).trans (le_of_eq ?_)
    congr 2
    funext x
    ext i : 1
    simp only [← hgc]
    rfl

/-- The form `A₀` is a limit in `L²` of smooth connections, and `Q` is the limit of the values of
the perturbation. -/
def HasPerturbation (A₀ : Fin 4 → M → ℍ[ℝ]) (Q : Fin 3 → M → ℍ[ℝ]) : Prop :=
  ∃ a : ℕ → Fin 4 → M → ℍ[ℝ], (∀ n, IsConnection I q (a n)) ∧
    ConvergesInMean 2 (frameVolume e)
      (fun n x => (WithLp.toLp 2 fun i => a n i x - A₀ i x : FormSpace)) 0 ∧
    ConvergesInMean 2 (frameVolume e) (fun n => selfDualForm (P.toFun (a n) - Q)) 0

variable {P} {A₀ : Fin 4 → M → ℍ[ℝ]} {Q : Fin 3 → M → ℍ[ℝ]}

/-- **Perturbations and weak gauge transformations.** -/
theorem HasPerturbation.eLpNorm_sub_le (hQ : HasPerturbation P A₀ Q) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hA : IsConnection I q A) {b : M → FormSpace}
    {u : M → ℍ[ℝ]} (hbu : IsWeakTransform he q A₀ A b u) :
    eLpNorm (selfDualForm fun i x => star (u x) * Q i x * u x - P.toFun A i x) 2 (frameVolume e) ≤
      4 * P.majorant.bound * eLpNorm b 2 (frameVolume e) := by
  obtain ⟨a, ha, haA, haQ⟩ := hQ
  set μ := frameVolume e
  have hu := hbu.isWeakGauge
  have hum := hu.aestronglyMeasurable
  have huq : IsTwisted q u := fun g x => by
    rw [← hu.smul_mul, mul_assoc, mul_inv_cancel₀ (ht.ne_zero g), mul_one]
  have key : ∀ n, eLpNorm (selfDualForm fun i x => star (u x) * Q i x * u x - P.toFun A i x) 2 μ ≤
      4 * P.majorant.bound * (eLpNorm b 2 μ +
        eLpNorm (fun x => (WithLp.toLp 2 fun i => a n i x - A₀ i x : FormSpace)) 2 μ) +
          eLpNorm (selfDualForm (P.toFun (a n) - Q)) 2 μ := fun n => by
    have hn : ∀ {v w : FormSpace}, (∀ i, ‖v i‖ = ‖w i‖) → ‖v‖ = ‖w‖ := fun h => by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      simp only [h]
    have hu1 := hu.norm_eq_one
    have hsu : ∀ x, star (u x) * u x = 1 := fun x => by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu1, mul_one,
        Quaternion.coe_one]
    -- the two parts of the derivative
    have hm : ∀ {v w : M → FormSpace}, MemLp v 2 μ →
        (∀ i, AEStronglyMeasurable (fun x => w x i) μ) → (∀ x i, ‖w x i‖ = ‖v x i‖) →
          MemLp w 2 μ ∧ eLpNorm w 2 μ = eLpNorm v 2 μ := fun hv hw h => by
      have h1 := eLpNorm_congr_norm_ae (p := 2) (μ := μ) (ae_of_all _ fun x => hn (h x))
      exact ⟨⟨aestronglyMeasurable_form hw, h1.trans_lt hv.2⟩, h1⟩
    have hi : ∀ {v : M → FormSpace}, MemLp v 2 μ → ∀ i, AEStronglyMeasurable (fun x => v x i) μ :=
      fun hv i => ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp' hv).1
    obtain ⟨m1, e1⟩ := hm (w := fun x => WithLp.toLp 2 fun i => u x * b x i) hbu.memLp
      (fun i => hum.mul (hi hbu.memLp i)) fun x i => by
        show ‖u x * b x i‖ = _
        rw [norm_mul, hu1, one_mul]
    obtain ⟨m2, e2⟩ := hm (w := fun x => WithLp.toLp 2 fun i => (a n i x - A₀ i x) * u x) (haA.1 n)
      (fun i => (hi (haA.1 n) i).mul hum) fun x i => by
        show ‖(a n i x - A₀ i x) * u x‖ = _
        rw [norm_mul, hu1, mul_one]
    obtain ⟨m3, e3⟩ := hm (w := selfDualForm fun i x => (P.toFun (a n) i x - Q i x) * u x) (haQ.1 n)
      (fun i => Fin.cases aestronglyMeasurable_const (fun i => (hi (haQ.1 n) i.succ).mul hum) i)
      fun x i => by
        refine Fin.cases rfl (fun i => ?_) i
        show ‖(P.toFun (a n) i x - Q i x) * u x‖ = _
        rw [norm_mul, hu1, mul_one]
        rfl
    have h1 := eLpNorm_intertwiningError_le_of_isLocalJet P ht hχ (ha n) hA hu.isLocalJet
      (fun x => (hu1 x).le) huq hum (m1.add m2) fun x i => by
        show u x * b x i + (a n i x - A₀ i x) * u x = _
        noncomm_ring
    have h2 : eLpNorm (selfDualForm fun i x => star (u x) * Q i x * u x - P.toFun A i x) 2 μ =
        eLpNorm (intertwiningError P (a n) A u +
          selfDualForm fun i x => (P.toFun (a n) i x - Q i x) * u x) 2 μ :=
      eLpNorm_congr_norm_ae (ae_of_all _ fun x => hn fun i => by
        refine Fin.cases (by simp [selfDualForm, intertwiningError]) (fun i => ?_) i
        have h3 : u x * star (u x) = 1 := by
          rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, hsu]
        have h4 : u x * P.toFun A i x - P.toFun (a n) i x * u x +
            (P.toFun (a n) i x - Q i x) * u x =
              -(u x * (star (u x) * Q i x * u x - P.toFun A i x)) := by
          rw [mul_sub (u x), ← mul_assoc (u x), ← mul_assoc (u x), h3, one_mul]
          noncomm_ring
        show ‖star (u x) * Q i x * u x - P.toFun A i x‖ = ‖u x * P.toFun A i x -
          P.toFun (a n) i x * u x + (P.toFun (a n) i x - Q i x) * u x‖
        rw [h4, norm_neg, norm_mul, hu1, one_mul])
    rw [h2]
    refine (eLpNorm_add_le (aestronglyMeasurable_intertwiningError P (ha n) hA hum) m3.1
      one_le_two).trans (add_le_add (h1.trans (mul_le_mul' le_rfl
      ((eLpNorm_add_le m1.1 m2.1 one_le_two).trans_eq ?_))) e3.le)
    rw [e1, e2]
  have h1 := (ENNReal.Tendsto.const_mul ((tendsto_eLpNorm_of_convergesInMean haA).const_add
    (eLpNorm b 2 μ)) (Or.inr (by finiteness : 4 * (P.majorant.bound : ℝ≥0∞) ≠ ⊤))).add
      (tendsto_eLpNorm_of_convergesInMean haQ)
  simp only [eLpNorm_zero, add_zero] at h1
  exact ge_of_tendsto' h1 key

end FurtherProofs.PropertyP

/-
Solutions over a cobordism of links which decay on the ends are solutions of class `L²_k`.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.SobolevConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.EquationBound
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Canon.Lemmas.FurtherProofs.SingularCobordism.EquationNorm
import Canon.Lemmas.FurtherProofs.SingularCobordism.ReadLimits
import Canon.Lemmas.FurtherProofs.SingularCobordism.ReferenceNorm

/-!
# Solutions which decay as solutions of class `L²_k`

Let `A` be a smooth solution of the perturbed equation of anti-self-duality over a cobordism of
links.  If its difference from a connection `B` which does not depend on the time far out decays on
the ends with all derivatives, then it is a solution in `B + L²_k`: the difference is a limit of
smooth forms with compact support, and the left side of the equation is continuous.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.tendsto_eLpNorm_orderSize_one`: sections which converge in
  `L²_1` and tend to zero almost everywhere.
* `FurtherProofs.Orbifold.IsCobordism.mem_sobolevForms`: **the differences.**
* `FurtherProofs.Orbifold.IsCobordism.mem_sobolevSolutions`: **the solutions.**
-/

open scoped Quaternion ENNReal NNReal Topology
open SingularInstanton MeasureTheory Filter
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X]

/-- **Sections which converge in `L²_1`** and tend to zero almost everywhere tend to zero in
`L²_1`. -/
theorem MetricBundle.tendsto_eLpNorm_orderSize_one {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {v : ℕ → X → V} (hv : ∀ n, v n ∈ F.smoothSections) (hc : Tendsto (fun n : ℕ × ℕ =>
      eLpNorm (F.orderSize 1 (v n.1 - v n.2)) 2 T.volume) atTop (𝓝 0))
    (h0 : ∀ᵐ x ∂T.volume, Tendsto (fun n => v n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F.orderSize 1 (v n)) 2 T.volume) atTop (𝓝 0) := by
  set w : ℕ → F.smoothSections := fun n => ⟨v n, hv n⟩
  have hw (w : F.smoothSections) := MetricBundle.isJet_smoothJet w
  have h1 : CauchySeq fun n => F.smoothJet (w n) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (by simpa using ENNReal.Tendsto.const_mul (a := 2) hc (.inr ENNReal.ofNat_ne_top))
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h2
    rw [dist_eq_norm, ← map_sub, ← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ne_top_of_le_ne_top
      (by finiteness) (hw (w n.1 - w n.2)).eLpNorm_orderSize_le))
      (hw (w n.1 - w n.2)).enorm_le_orderSize
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete h1
  have h2 : F.jetValue K = 0 := by
    obtain ⟨s, hs, h3⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((F.jetValue.continuous.tendsto K).comp hK)).exists_seq_tendsto_ae
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [h3, h0, ae_all_iff.2 fun n => (hw (w n)).fst_ae_eq] with x h3 h0 h4
    exact tendsto_nhds_unique h3 ((h0.comp hs.tendsto_atTop).congr fun n => (h4 _).symm)
  rw [F.injective_jetValue (h2.trans (map_zero _).symm)] at hK
  have h3 : Tendsto (fun n => 2 * ‖F.smoothJet (w n)‖ₑ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 2) hK.enorm (.inr ENNReal.ofNat_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => (hw (w n)).eLpNorm_orderSize_le

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ A B u : PairPath} {r : X → ℝ × ℍ[ℝ]} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {P : ℝ → Form → Form} {Q : Perturbation F}
  {a b w : X → FormSpace} {𝒯 : Set PairPath} {k : ℕ}

/-- The norm in `L²` of the derivatives of a form which decays. -/
private theorem lintegral_orderSize_eq (w : W.decayingForms) (m : ℕ) :
    ∫⁻ x, F.forms.orderSize m w.1 x ^ 2 ∂T.volume = ENNReal.ofReal (W.formSize m w) ^ 2 := by
  rw [← eLpNorm_sq]
  exact congrArg (· ^ 2) (ENNReal.ofReal_toReal (eLpNorm_orderSize_ne_top W m w.2.2)).symm

variable (W) in
/-- Three derivatives in square mean bound the values. -/
private theorem exists_norm_le_formSize :
    ∃ C : ℝ≥0, ∀ (w : W.decayingForms) (x : X), ‖w.1 x‖ ≤ C * W.formSize 3 w := by
  obtain ⟨C, hC⟩ := W.exists_orderSize_le_eLpNorm le_rfl 0
  refine ⟨C, fun w x => ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (eLpNorm_orderSize_ne_top W (0 + 3) w.2.2)) (hC w.1 w.2.1.1 x)
  rwa [MetricBundle.orderSize_zero, toReal_enorm, ENNReal.toReal_mul] at h1

/-- Sequences which converge are Cauchy sequences. -/
private theorem tendsto_formSize_sub {v : ℕ → W.decayingForms} {w : W.decayingForms} {m : ℕ}
    (h : Tendsto (fun n => W.formSize m (v n - w)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ => W.formSize m (v n.1 - v n.2)) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => ?_)
    (by simpa using (h.comp tendsto_fst).add (h.comp tendsto_snd))
  rw [← sub_sub_sub_cancel_right (v n.1) (v n.2) w]
  exact map_sub_le_add _ _ _

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Differences in the orthonormal frame. -/
private theorem sub_eq_readPath {u v : PairPath} {x : X} {c d : FormSpace}
    (hc : c = readPath R r u x) (hd : d = readPath R r v x) : c - d = readPath R r (u - v) x := by
  rw [sub_eq_iff_eq_add, hc, hd, ← InstantonKnot.readPath_add, sub_add_cancel]

/-- Differences are smooth. -/
private theorem isSmoothOver_component_sub {u v : PairPath}
    (hu : ∀ μ, IsSmoothOver V (component u μ)) (hv : ∀ μ, IsSmoothOver V (component v μ))
    (μ : Fin 4) : IsSmoothOver V (component (u - v) μ) :=
  ((hu μ).sub (hv μ)).congr fun _ _ => μ.cases rfl fun _ => rfl

/-- **One-forms which decay** are of class `L²_k`. -/
theorem IsCobordism.mem_sobolevForms [T2Space X] (h : IsCobordism V G A₀ R F r) (W : F.Ends N ε)
    (hb : F.IsConnection b) (hbB : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r (B - A₀) x)
    (hs : ∃ R, ∀ k y s t, R < ε k * s → R < ε k * t →
      b ((W.endAt k).map (s, y)) = b ((W.endAt k).map (t, y)))
    (hw : w ∈ W.decayingForms) (hwu : ∀ x, (r x).2 ∈ V (r x).1 → w x = readPath R r u x)
    (h𝒯 : ∀ w, F.IsConnection w → HasCompactSupport w → ofPath V R r w ∈ 𝒯) (k : ℕ) :
    u ∈ sobolevForms 𝒯 V G B k := by
  obtain ⟨K, hK⟩ := h.exists_sobolevNormSq_le W hb hbB hs k
  obtain ⟨C, hC⟩ := exists_norm_le_formSize W
  lift w to W.decayingForms using hw
  obtain ⟨v, hvc, -, hv⟩ := W.exists_tendsto_forms w
  have hs (n : ℕ) (μ : Fin 4) : IsSmoothOver V (component (ofPath V R r (v n).1) μ) :=
    μ.cases (h.isSmoothSection_ofPath (v n).2.1).1 (h.isSmoothSection_ofPath (v n).2.1).2.1
  refine ⟨fun n => ofPath V R r (v n).1, fun n => h𝒯 _ (v n).2.1 (hvc n), ?_,
    ae_of_all _ fun p hp => ?_⟩
  · have h1 : Tendsto (fun n : ℕ × ℕ => K * ENNReal.ofReal (W.formSize k (v n.1 - v n.2)) ^ 2)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := K) (ENNReal.Tendsto.pow (n := 2)
        (ENNReal.tendsto_ofReal (tendsto_formSize_sub (hv k)))) (.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    rw [← lintegral_orderSize_eq]
    exact (hK _ _ (v n.1 - v n.2).2.1.1 (isSmoothOver_component_sub (hs n.1) (hs n.2)) fun x hx =>
      sub_eq_readPath (h.readPath_ofPath hx).symm (h.readPath_ofPath hx).symm).1
  · obtain ⟨x, hx⟩ := h.mem_range hp
    have hx' : (r x).2 ∈ V (r x).1 := by rwa [hx]
    have h1 : Tendsto (fun n => (v n).1 x) atTop (𝓝 (w.1 x)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => ?_) (by simpa using (hv 3).const_mul (C : ℝ)))
      exact hC (v n - w) x
    have h2 (ν : Fin 4) : Tendsto (fun n => component (ofPath V R r (v n).1) ν (r x).1 (r x).2)
        atTop (𝓝 (component u ν (r x).1 (r x).2)) := by
      rw [h.component_eq hx' ((hwu x hx').symm.trans (h.readPath_ofPath hx').symm)]
      simp only [h.component_ofPath hx']
      exact tendsto_finsetSum _ fun μ _ => (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℍ[ℝ])
        μ).tendsto _).comp h1).const_smul _
    rw [hx] at h2
    exact (h2 0).prodMk_nhds (tendsto_pi_nhds.2 fun a => h2 a.succ)

/-- **Solutions which decay** are solutions of class `L²_k`. -/
theorem IsCobordism.mem_sobolevSolutions [T2Space X] (h : IsCobordism V G A₀ R F r)
    (W : F.Ends N ε) (hQ : IsPathTermOf F V R A₀ r P Q.toFun) (hb : F.IsConnection b)
    (hbB : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r (B - A₀) x)
    (hs : ∃ R, ∀ k y s t, R < ε k * s → R < ε k * t →
      b ((W.endAt k).map (s, y)) = b ((W.endAt k).map (t, y)))
    (ha : F.IsSolution Q.toFun a)
    (haA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hab : a - b ∈ W.decayingForms)
    (h𝒯 : ∀ w, F.IsConnection w → HasCompactSupport w → ofPath V R r w ∈ 𝒯)
    (h𝒯' : ∀ u ∈ 𝒯, ∃ w, F.IsConnection w ∧ HasCompactSupport w ∧
      ∀ x, (r x).2 ∈ V (r x).1 → w x = readPath R r u x) (hk : 3 ≤ k) :
    A ∈ sobolevSolutions 𝒯 V G P B k := by
  have hwA (x : X) (hx : (r x).2 ∈ V (r x).1) : (a - b) x = readPath R r (A - B) x := by
    refine (sub_eq_readPath (haA x hx) (hbB x hx)).trans ?_
    rw [sub_sub_sub_cancel_right]
  refine ⟨h.mem_sobolevForms W hb hbB hs hab hwA h𝒯 k, fun ψ hψ hl => ?_⟩
  obtain ⟨K, hK⟩ := h.exists_sobolevNormSq_le W hb hbB hs k
  obtain ⟨C, hC⟩ := exists_norm_le_formSize W
  choose c hc hcc hcψ using fun n => h𝒯' (ψ n) (hψ n)
  have hψs (n : ℕ) := h.isSmoothOver_component_of_isConnection (hc n) (hcψ n)
  have h1 : Tendsto (fun n : ℕ × ℕ => ∫⁻ x, F.forms.orderSize k (c n.1 - c n.2) x ^ 2 ∂T.volume)
      atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := K) hl.1 (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => (hK _ _ ((hc n.1).1.sub (hc n.2).1) (isSmoothOver_component_sub (hψs n.1) (hψs n.2))
        fun x hx => sub_eq_readPath (hcψ _ x hx) (hcψ _ x hx)).2
  have h2 : ∀ᵐ x ∂T.volume, Tendsto (fun n => c n x) atTop (𝓝 ((a - b) x)) := by
    filter_upwards [h.ae_tendsto_readPath hl.2, h.ae_mem] with x hx hxV
    rw [hwA x hxV]
    exact hx.congr fun n => (hcψ n x hxV).symm
  have hcw (n : ℕ) : F.IsConnection (c n - (a - b)) := (hc n).sub hab.1
  -- the forms are close to the difference
  have h3 : ∀ᶠ n in atTop, ∀ x, ‖(c n - (a - b)) x‖ ≤ 1 := by
    obtain ⟨c₀, hc₀⟩ := W.exists_tendstoUniformly hk (fun n => (hc n).1) h1
    filter_upwards [Metric.tendstoUniformly_iff.1 hc₀ 1 one_pos] with n hn x
    by_contra! hx
    refine ((isOpen_lt continuous_const (hcw n).1.continuous_norm).measure_pos T.volume
      ⟨x, hx⟩).ne' (measure_mono_null (fun y hy => ?_) (ae_iff.1 h2))
    intro h3
    have h4 := hn y
    rw [tendsto_nhds_unique (hc₀.tendsto_at y) h3, dist_comm, dist_eq_norm] at h4
    exact h4.not_gt hy
  have h4 : Tendsto (fun n => eLpNorm (F.forms.orderSize 1 (c n - (a - b))) 2 T.volume) atTop
      (𝓝 0) := by
    refine MetricBundle.tendsto_eLpNorm_orderSize_one (fun n => ?_) ?_ ?_
    · obtain ⟨δ, hδ, h5⟩ := (W.decayingForms.sub_mem
        ⟨hc n, exists_orderSize_le_exp_of_hasCompactSupport W (hc n).1 (hcc n)⟩ hab).2
      obtain ⟨C, hC⟩ := h5 1
      exact (exists_isJet_of_exp (hcw n).1 hδ hC).2
    · have h5 := h1.ennrpow_const ((2 : ℕ) : ℝ)⁻¹
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at h5
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
        fun n => ?_
      beta_reduce
      rw [sub_sub_sub_cancel_right, ← eLpNorm_sq, ENNReal.pow_rpow_inv_natCast two_ne_zero]
      exact eLpNorm_mono_enorm (g := F.forms.orderSize k (c n.1 - c n.2)) fun x =>
        MetricBundle.orderSize_le_orderSize (by omega)
    · filter_upwards [h2] with x hx using by simpa using hx.sub_const ((a - b) x)
  -- the equation
  obtain ⟨D, hD⟩ := W.exists_orderSize_le_of_static hb.1
    (fun k => (W.endAt k).isIdentification.forms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms) hs 0
  have hDa (x : X) : ‖a x‖ ≤ C * W.formSize 3 ⟨a - b, hab⟩ + D := by
    have h5 := hD x
    rw [MetricBundle.orderSize_zero, enorm_le_coe] at h5
    rw [← sub_add_cancel (a x) (b x)]
    exact norm_add_le_of_le (hC ⟨a - b, hab⟩ x) h5
  obtain ⟨C, hC⟩ := Q.exists_eLpNorm_equation_sub_le
    ((C * W.formSize 3 ⟨a - b, hab⟩ + D).toNNReal + 1)
  have h5 : Tendsto (fun n => eLpNorm (Q.equation (b + c n)) 2 T.volume) atTop (𝓝 0) := by
    have h5 := ENNReal.Tendsto.const_mul (a := C) h4 (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5
      (.of_forall fun _ => zero_le) (h3.mono fun n hn => ?_)
    have h6 := hC a (c n - (a - b)) ha.isConnection (hcw n)
      (fun x => (hDa x).trans ((Real.le_coe_toNNReal _).trans (by simp)))
      fun x => (hn x).trans (by simp)
    rwa [(Perturbation.isSolution_iff.1 ha).2, sub_zero,
      show a + (c n - (a - b)) = b + c n by abel] at h6
  have h6 (n : ℕ) : 2 * eLpNorm (Q.equation (b + c n)) 2 T.volume ^ 2 =
      equationNormSq V G P (B + ψ n) := by
    have h7 (x : X) (hx : (r x).2 ∈ V (r x).1) : (b + c n) x = readPath R r (B + ψ n - A₀) x := by
      rw [Pi.add_apply, hbB x hx, hcψ n x hx, ← InstantonKnot.readPath_add, sub_add_eq_add_sub]
    have h8 := hb.add (hc n)
    exact h.eLpNorm_equation_sq h8 h7 (h.isSmoothOver_component_of_isConnection h8 h7) hQ
  simp only [← h6]
  simpa using ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.pow (n := 2) h5)
    (.inr ENNReal.ofNat_ne_top)

end FurtherProofs.Orbifold

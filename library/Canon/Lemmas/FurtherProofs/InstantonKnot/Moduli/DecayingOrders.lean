/-
The covariant derivatives of decaying families and their derivatives in the parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DecayingFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.ChartFrame

/-!
# Derivatives of decaying families

The members of a decaying family of sections over the cylinder of a closed manifold decay
exponentially with their covariant derivatives of each order.  The derivatives of the family in a
direction of the parameter are a decaying family again.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_le_of_iteratedFDeriv`: covariant
  derivatives are bounded by derivatives in a gauge and a chart.
* `FurtherProofs.InstantonKnot.MetricBundle.IsDecayingFamily.exists_orderSize_le`: the members.
* `FurtherProofs.InstantonKnot.MetricBundle.IsDecayingFamily.fderiv`: the derivatives.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {k : T.Index} {c : M} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Covariant derivatives** are bounded by derivatives in a gauge and a chart on compact sets. -/
theorem exists_orderSize_le_of_iteratedFDeriv (F : MetricBundle T V) {K : Set E}
    (hKd : K ⊆ T.chartDomain k c) (hK : IsCompact K) (m : ℕ) : ∃ C : ℝ≥0, ∀ f, F.IsSmooth f →
      ∀ y ∈ K, ∀ B : ℝ≥0∞,
        (∀ i ≤ m, ‖iteratedFDeriv ℝ i (F.read k f ∘ (extChartAt I c).symm) y‖ₑ ≤ B) →
          F.orderSize m f ((extChartAt I c).symm y) ≤ C * B := by
  have h0 {W : Type _} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (F : MetricBundle T W) (f : M → W) (y : E) : ‖f ((extChartAt I c).symm y)‖ₑ =
        ‖iteratedFDeriv ℝ 0 (F.read k f ∘ (extChartAt I c).symm) y‖ₑ := by
    rw [← ofReal_norm (iteratedFDeriv ℝ 0 _ y), norm_iteratedFDeriv_zero, ofReal_norm]
    exact ((F.turn k _).enorm_map _).symm
  induction m generalizing V with
  | zero => exact ⟨1, fun f _ y _ B hB => by
      rw [ENNReal.coe_one, one_mul]
      exact (h0 F f y).trans_le (hB 0 le_rfl)⟩
  | succ m ih =>
    set φ := extChartAt I c
    have hU := T.isOpen_chartDomain k c
    obtain ⟨D, hD⟩ := ih F.forms
    let e : (Fin n → V) →L[ℝ] PiLp 2 fun _ : Fin n => V :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm
    let Φ : E → (E →L[ℝ] V) × V →L[ℝ] PiLp 2 fun _ : Fin n => V := fun y =>
      ∑ i, (e.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V) i)).comp
        ((ContinuousLinearMap.apply ℝ V (chartVectorField (T.gauge k i) c y)).comp (.fst ℝ _ V) +
          (F.gaugeForm k i (φ.symm y)).comp (.snd ℝ _ V))
    have hΦi (i : Fin n) (y : E) (v : (E →L[ℝ] V) × V) : Φ y v i =
        v.1 (chartVectorField (T.gauge k i) c y) + F.gaugeForm k i (φ.symm y) v.2 := by
      simp [Φ, e, Pi.single_apply, Finset.sum_add_distrib]
    have hΦ : ContDiffOn ℝ ∞ Φ (T.chartDomain k c) := by
      refine ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (.add (.clm_comp ?_
        contDiffOn_const) (.clm_comp (fun y hy => ?_) contDiffOn_const))
      · exact contDiffOn_const.clm_apply fun y hy =>
          (T.contDiffAt_chartVectorField k i c hy.1 hy.2).contDiffWithinAt
      · exact (contDiffAt_comp_chart hy.1 (F.contMDiffAt_gaugeForm hy.2 i)).contDiffWithinAt
    obtain ⟨A, hA⟩ := exists_enorm_iteratedFDeriv_field_le hU hΦ hKd hK m
    refine ⟨1 + D * A, fun f hf y hy B hB => ?_⟩
    have hr : ContDiffOn ℝ ∞ (F.read k f ∘ φ.symm) (T.chartDomain k c) := fun y hy =>
      (contDiffAt_comp_chart hy.1 (hf.contMDiffAt hy.2)).contDiffWithinAt
    have h1 : F.forms.read k (F.gradient f) ∘ φ.symm =ᶠ[𝓝 y] fun z =>
        Φ z (_root_.fderiv ℝ (F.read k f ∘ φ.symm) z, (F.read k f ∘ φ.symm) z) := by
      filter_upwards [hU.mem_nhds (hKd hy)] with z hz
      refine PiLp.ext fun i => (forms_read_gradient hz.2 (hf.isDiffAt _) i).trans (Eq.trans ?_
        (hΦi i z _).symm)
      rw [fderiv_comp_extChartAt_symm_chartVectorField _ c hz.1
        (hf.contMDiffAt hz.2 |>.mdifferentiableAt (by simp))]
      rfl
    rw [orderSize_succ, ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul, ENNReal.coe_mul,
      mul_assoc]
    refine add_le_add ((h0 F f y).trans_le (hB 0 (Nat.zero_le _)))
      (hD _ (isSmooth_gradient hf) y hy _ fun i hi => ?_)
    rw [(h1.iteratedFDeriv ℝ i).eq_of_nhds]
    have h2 : ContDiffOn ℝ ∞ (_root_.fderiv ℝ (F.read k f ∘ φ.symm)) (T.chartDomain k c) :=
      hr.fderiv_of_isOpen hU (by simp)
    refine hA _ (h2.prodMk hr) y hy B (fun j hj => ?_) i hi
    rw [iteratedFDeriv_prodMk (h2.contDiffAt (hU.mem_nhds (hKd hy)))
      (hr.contDiffAt (hU.mem_nhds (hKd hy))) (mod_cast le_top), ← ofReal_norm,
      ContinuousMultilinearMap.opNorm_prod, ENNReal.ofReal_max, ofReal_norm, ofReal_norm]
    refine max_le ?_ (hB j (hj.trans (Nat.le_succ m)))
    rw [← ofReal_norm, norm_iteratedFDeriv_fderiv, ofReal_norm]
    exact hB (j + 1) (Nat.succ_le_succ hj)

end Gauge

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}
  {T : MetricFrame I N n} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {U : Set P} {F : MetricBundle T V}
  {f : P → ℝ × N → V}

omit [FiniteDimensional ℝ E] in
/-- The derivatives of a member of a family of functions are bounded by those of the family. -/
private theorem enorm_iteratedFDeriv_slice_le {g : ℝ × P × E → V} {O : Set E} (hU : IsOpen U)
    (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g (univ ×ˢ U ×ˢ O)) {s : P} (hs : s ∈ U) {y : E}
    (hy : y ∈ O) (i : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (fun q : ℝ × E => g (q.1 + t, s, q.2)) (0, y)‖ₑ ≤
      ‖iteratedFDeriv ℝ i g (t, s, y)‖ₑ := by
  let L : ℝ × E →L[ℝ] ℝ × P × E := (ContinuousLinearMap.fst ℝ ℝ E).prod
    (ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℝ ℝ E))
  set W : Set (ℝ × P × E) := (fun p => p + (t, s, 0)) ⁻¹' (univ ×ˢ U ×ˢ O)
  have hW : IsOpen W := (isOpen_univ.prod (hU.prod hO)).preimage (by fun_prop)
  have h1 : ContDiffOn ℝ ∞ (fun p => g (p + (t, s, 0))) W :=
    hg.comp (by fun_prop) fun p hp => hp
  have h2 : L (0, y) ∈ W := ⟨mem_univ _, by simpa [L] using hs, by simpa [L] using hy⟩
  have h3 := L.iteratedFDerivWithin_comp_right h1 hW.uniqueDiffOn
    (hW.preimage L.continuous).uniqueDiffOn h2 (i := i) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ (hW.preimage L.continuous) h2,
    iteratedFDerivWithin_of_isOpen _ hW h2, iteratedFDeriv_comp_add_right] at h3
  have h4 : (fun q : ℝ × E => g (q.1 + t, s, q.2)) = (fun p => g (p + (t, s, 0))) ∘ L :=
    funext fun q => by simp [L]
  have h5 : L (0, y) + (t, s, 0) = (t, s, y) := by simp [L]
  rw [h4, h3, h5]
  refine enorm_le_iff_norm_le.2 ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _
    _).trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => L.opNorm_le_bound zero_le_one fun q => ?_)))
  simp [L, Prod.norm_def]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The derivatives of a decaying family** in a direction of the parameter decay. -/
theorem IsDecayingFamily.fderiv (hU : IsOpen U) (hf : F.IsDecayingFamily U f) (v : P) :
    F.IsDecayingFamily U fun s p => _root_.fderiv ℝ (fun s => f s p) s v := by
  intro x
  obtain ⟨O, hO, hxO, h, h'⟩ := hf x
  have hW := isOpen_univ (X := ℝ).prod (hU.prod hO)
  set w : ℝ × P × E := (0, v, 0)
  have h1 : EqOn (F.localFamily (fun s p => _root_.fderiv ℝ (fun s => f s p) s v) x)
      (fun p => _root_.fderiv ℝ (F.localFamily f x) p w) (univ ×ˢ U ×ˢ O) := fun p hp => by
    have h2 := ((h.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p.2.1
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).comp p.2.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.2.1 p.2.2))
    have h3 := (F.turn (T.index x) ((extChartAt I x).symm p.2.2)).comp_fderiv
      (f := fun s => f s (p.1, (extChartAt I x).symm p.2.2)) (x := p.2.1)
    exact congrArg (· v) (h3.symm.trans h2.fderiv)
  have h2 : ContDiffOn ℝ ∞ (_root_.fderiv ℝ (F.localFamily f x)) (univ ×ˢ U ×ˢ O) :=
    h.fderiv_of_isOpen hW (by simp)
  refine ⟨O, hO, hxO, (h2.clm_apply contDiffOn_const).congr h1, fun K hK hKc m => ?_⟩
  obtain ⟨C, δ, hδ, hC⟩ := h' K hK hKc (m + 1)
  let L : (ℝ × P × E →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V w
  refine ⟨‖L‖ * C, δ, hδ, fun t p hp => ?_⟩
  have hp' : (t, p) ∈ univ ×ˢ U ×ˢ O := ⟨mem_univ t, hK hp⟩
  rw [((h1.eventuallyEq_of_mem (hW.mem_nhds hp')).iteratedFDeriv ℝ m).eq_of_nhds, mul_assoc]
  refine (L.norm_iteratedFDeriv_comp_left (h2.contDiffAt (hW.mem_nhds hp'))
    (mod_cast le_top)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact norm_iteratedFDeriv_fderiv.trans_le (hC t p hp)

variable [FiniteDimensional ℝ V]

/-- **The members of a decaying family** decay exponentially with their covariant derivatives. -/
theorem IsDecayingFamily.exists_orderSize_le [CompactSpace N] (hU : IsOpen U)
    (hf : F.IsDecayingFamily U f) {s : P} (hs : s ∈ U) (m : ℕ) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ p, F.cylinder.orderSize m (f s) p ≤
      C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  have hfs : F.cylinder.IsSmooth (f s) := (hf.isSmoothFamily hU).isSmooth hs
  suffices h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C : ℝ≥0, ∀ t, ∀ x ∈ (univ : Set N),
      F.cylinder.orderSize m (f s) (t, x) ≤ C * ENNReal.ofReal (Real.exp (-δ * |t|)) by
    obtain ⟨δ, ⟨C, hC⟩, hδ⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, C, fun p => hC p.1 p.2 (mem_univ _)⟩
  refine isCompact_univ.induction_on (p := fun A => ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C : ℝ≥0, ∀ t, ∀ x ∈ A,
    F.cylinder.orderSize m (f s) (t, x) ≤ C * ENNReal.ofReal (Real.exp (-δ * |t|)))
      (.of_forall fun _ => ⟨0, by simp⟩) (fun A A' h h' => h'.mono fun δ ⟨C, hC⟩ =>
        ⟨C, fun t x hx => hC t x (h hx)⟩) (fun A A' h h' => ?_) fun x _ => ?_
  · filter_upwards [h, h'] with δ ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun t x hx => ?_⟩
    rw [ENNReal.coe_add, add_mul]
    exact hx.elim (fun h => (hC t x h).trans le_self_add) fun h => (hC' t x h).trans le_add_self
  · obtain ⟨O, hO, hxO, h, h'⟩ := hf x
    set φ := extChartAt I x
    obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset
      (hO.inter (T.isOpen_chartDomain (T.index x) x))
        ⟨hxO, MetricFrame.mem_chartDomain (T.mem_source_index x)⟩
    refine ⟨φ.source ∩ φ ⁻¹' K, ?_, ?_⟩
    · exact mem_nhdsWithin_of_mem_nhds (inter_mem (extChartAt_source_mem_nhds x)
        ((continuousAt_extChartAt x).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hxK)))
    have hKd : {0} ×ˢ K ⊆ T.cylinder.chartDomain (T.index x) ((0 : ℝ), x) := fun p hp => by
      show p ∈ (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x)).target ∩
        (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x)).symm ⁻¹' (Prod.snd ⁻¹' T.source (T.index x))
      rw [extChartAt_prod, extChartAt_model_space_eq_id]
      exact ⟨⟨mem_univ _, (hKO hp.2).2.1⟩, (hKO hp.2).2.2⟩
    obtain ⟨A, hA⟩ := F.cylinder.exists_orderSize_le_of_iteratedFDeriv hKd
      (isCompact_singleton.prod hK) m
    have h1 (i : ℕ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C : ℝ≥0, ∀ t, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ i (F.localFamily f x) (t, s, y)‖ₑ ≤
          C * ENNReal.ofReal (Real.exp (-δ * |t|)) := by
      obtain ⟨C, δ, hδ, hC⟩ := h' ({s} ×ˢ K) (prod_mono (singleton_subset_iff.2 hs)
        fun y hy => (hKO hy).1) (isCompact_singleton.prod hK) i
      filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
      refine ⟨C.toNNReal, fun t y hy => ?_⟩
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (hC t (s, y) ⟨rfl, hy⟩)).trans ?_
      rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
      exact mul_le_mul_of_nonneg_right (neg_le_neg hε.2) (abs_nonneg t)
    filter_upwards [(Finset.eventually_all (Finset.range (m + 1))).2 fun i _ => h1 i] with δ h2
    choose! C hC using h2
    refine ⟨A * ∑ i ∈ Finset.range (m + 1), C i, fun t y hy => ?_⟩
    have h3 : (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x)).symm (0, φ y) = (0, y) := by
      rw [extChartAt_prod]
      exact Prod.ext rfl (φ.left_inv hy.1)
    have h4 := hA _ (hfs.comp_add t) (0, φ y) ⟨rfl, hy.2⟩
      ((∑ i ∈ Finset.range (m + 1), C i : ℝ≥0) * ENNReal.ofReal (Real.exp (-δ * |t|)))
        fun i hi => ?_
    · rwa [h3, orderSize_comp_add hfs, zero_add, ← mul_assoc, ← ENNReal.coe_mul] at h4
    · have h5 : F.cylinder.read (T.index x) (fun p => f s (p.1 + t, p.2)) ∘
          (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x)).symm =
            fun q => F.localFamily f x (q.1 + t, s, q.2) := by
        rw [extChartAt_prod]
        rfl
      have h6 := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
      rw [h5]
      refine (enorm_iteratedFDeriv_slice_le hU hO h hs (hKO hy.2).1 i t).trans
        ((hC i h6 t _ hy.2).trans (mul_le_mul_left ?_ _))
      exact_mod_cast Finset.single_le_sum (f := C) (fun _ _ => zero_le) h6

end FurtherProofs.InstantonKnot.MetricBundle

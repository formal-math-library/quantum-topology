/-
Convergence of sections with all derivatives.
-/
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.ChartFrame

/-!
# Smooth convergence of sections

Sections of a metric bundle converge with all derivatives on compact sets, in the sense of the norms
of their covariant derivatives, if and only if they converge near every point in a gauge and a chart
with all partial derivatives.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.ConvergesSmoothly`: convergence on compact sets.
* `FurtherProofs.InstantonKnot.MetricBundle.TendstoNear`: convergence near a point.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.TendstoNear.gradient`: derivatives converge.
* `FurtherProofs.InstantonKnot.MetricBundle.convergesSmoothly_iff`: the comparison.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold Filter SmoothConvergence

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- All derivatives of the sections `u k` converge to those of `v` on the compact subsets of `s`. -/
def MetricBundle.ConvergesSmoothly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (F : MetricBundle T V) (s : Set M) (u : ℕ → M → V) (v : M → V) : Prop :=
  ∀ m, ∀ K ⊆ s, IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
    F.orderSize m (fun y => u k y - v y) x ≤ ε

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {c x : M}
  {y : E}

namespace MetricBundle

variable {ι : Type*} {l : Filter ι} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {u : ι → M → V} {v : M → V}

/-- The sections `u i` tend to `v` with all derivatives near `x`. -/
def TendstoSmoothlyAt (F : MetricBundle T V) (l : Filter ι) (u : ι → M → V) (v : M → V) (x : M) :
    Prop :=
  TendstoNearM I l (fun i => F.read (T.index x) (u i)) (F.read (T.index x) v) x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Convergence near a point depends on the sections near the point. -/
theorem TendstoSmoothlyAt.congr {u' : ι → M → V} {v' : M → V} (h : F.TendstoSmoothlyAt l u v x)
    {W : Set M} (hW : W ∈ 𝓝 x) (hu : ∀ᶠ i in l, EqOn (u' i) (u i) W) (hv : EqOn v' v W) :
    F.TendstoSmoothlyAt l u' v' x :=
  TendstoNearM.congr h hW (hu.mono fun _ hi _ hy => congrArg _ (hi hy))
    fun _ hy => congrArg _ (hv hy)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Subsequences converge. -/
theorem TendstoSmoothlyAt.comp_tendsto {κ : Type*} {l' : Filter κ} {σ : κ → ι} {u' : κ → M → V}
    (h : F.TendstoSmoothlyAt l u v x) (hσ : Tendsto σ l' l) (hu : ∀ᶠ i in l', u' i = u (σ i)) :
    F.TendstoSmoothlyAt l' u' v x :=
  TendstoNearM.comp_tendsto h hσ (hu.mono fun _ hi => by rw [hi])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The values converge. -/
theorem TendstoSmoothlyAt.tendsto_apply (h : F.TendstoSmoothlyAt l u v x) :
    Tendsto (fun i => u i x) l (𝓝 (v x)) := by
  have h1 := ((F.turn (T.index x) x).symm.continuous.tendsto _).comp (TendstoNearM.tendsto_apply h)
  simpa [read, Function.comp_def] using h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Limits are smooth. -/
theorem TendstoSmoothlyAt.isSmoothAt (h : F.TendstoSmoothlyAt l u v x) : F.IsSmoothAt v x := by
  obtain ⟨O, hO, hxO, -, hv⟩ := TendstoNearM.exists_contMDiffOn h
  exact hv.contMDiffAt (hO.mem_nhds hxO)

variable [I.Boundaryless]

private theorem tendstoNearM_read {k' : T.Index} (hk : x ∈ T.source k) (hk' : x ∈ T.source k')
    (h : TendstoNearM I l (fun i => F.read k' (u i)) (F.read k' v) x) :
    TendstoNearM I l (fun i => F.read k (u i)) (F.read k v) x := by
  have h1 : TendstoNearM I l (fun _ => F.change k k') (F.change k k') x :=
    tendstoNearM_const ((T.isOpen_source k).inter (T.isOpen_source k')) ⟨hk, hk'⟩
      fun y hy => (F.contMDiffAt_change hy.1 hy.2).contMDiffWithinAt
  exact (h1.comp₂ h (Φ := fun A p => A p) isBoundedBilinearMap_apply.contDiff).congr univ_mem
    (Eventually.of_forall fun i y _ => (F.change_read k k' (u i) y).symm)
    fun y _ => (F.change_read k k' v y).symm

/-- **Convergence in any gauge.** -/
theorem tendstoSmoothlyAt_iff (hk : x ∈ T.source k) : F.TendstoSmoothlyAt l u v x ↔
    TendstoNearM I l (fun i => F.read k (u i)) (F.read k v) x :=
  ⟨tendstoNearM_read hk (T.mem_source_index x), tendstoNearM_read (T.mem_source_index x) hk⟩

/-- **Derivatives converge.** -/
theorem TendstoSmoothlyAt.gradient (h : F.TendstoSmoothlyAt l u v x) :
    F.forms.TendstoSmoothlyAt l (fun i => F.gradient (u i)) (F.gradient v) x := by
  set k := T.index x with hk0
  have hk : x ∈ T.source k := T.mem_source_index x
  set φ := extChartAt I x
  let Φ : ((E →L[ℝ] V) × V) × ((Fin n → E) × (Fin n → V →L[ℝ] V)) → PiLp 2 fun _ : Fin n => V :=
    fun p => WithLp.toLp 2 fun i => p.1.1 (p.2.1 i) + p.2.2 i p.1.2
  have hΦ : ContDiff ℝ ∞ Φ := by
    refine PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)
    exact ((contDiff_fst.comp contDiff_fst).clm_apply
      ((contDiff_apply ℝ E i).comp (contDiff_fst.comp contDiff_snd))).add
      (((contDiff_apply ℝ (V →L[ℝ] V) i).comp (contDiff_snd.comp contDiff_snd)).clm_apply
        (contDiff_snd.comp contDiff_fst))
  have hx : φ x ∈ T.chartDomain k x := MetricFrame.mem_chartDomain hk
  have hc : TendstoNear l (fun _ y => (fun i => chartVectorField (T.gauge k i) x y,
      fun i => F.gaugeForm k i (φ.symm y))) (fun y => (fun i => chartVectorField (T.gauge k i) x y,
      fun i => F.gaugeForm k i (φ.symm y))) (φ x) := by
    refine tendstoNear_const (T.isOpen_chartDomain k x) hx (ContDiffOn.prodMk
      (contDiffOn_pi.2 fun i y hy => ?_) (contDiffOn_pi.2 fun i y hy => ?_))
    · exact (T.contDiffAt_chartVectorField k i x hy.1 hy.2).contDiffWithinAt
    · exact (contDiffAt_comp_chart hy.1 (F.contMDiffAt_gaugeForm hy.2 i)).contDiffWithinAt
  have h' : TendstoNear l (fun i => F.read k (u i) ∘ φ.symm) (F.read k v ∘ φ.symm) (φ x) := h
  obtain ⟨O, hO, hxO, hu, hv⟩ := TendstoNearM.exists_contMDiffOn h
  have hd (w : M → V) (hw : ContMDiffOn I 𝓘(ℝ, V) ∞ (F.read k w) O) {y : E}
      (hy : y ∈ T.chartDomain k x ∩ φ.symm ⁻¹' O) : F.forms.read k (F.gradient w) (φ.symm y) =
        Φ ((fderiv ℝ (F.read k w ∘ φ.symm) y, F.read k w (φ.symm y)),
          fun i => chartVectorField (T.gauge k i) x y, fun i => F.gaugeForm k i (φ.symm y)) := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, V) (F.read k w) (φ.symm y) :=
      (hw.contMDiffAt (hO.mem_nhds hy.2)).mdifferentiableAt (by simp)
    refine PiLp.ext fun i => (forms_read_gradient hy.1.2 ((isDiffAt_iff hy.1.2).2 h1) i).trans ?_
    exact congrArg (· + _) (fderiv_comp_extChartAt_symm_chartVectorField _ x hy.1.1 h1).symm
  refine ((((TendstoNear.fderiv h').prodMk h').prodMk hc).comp isOpen_univ hΦ.contDiffOn
    (mem_univ _)).congr (W := T.chartDomain k x ∩ φ.symm ⁻¹' O) ?_
      (hu.mono fun i hi y hy => hd _ hi hy) fun y hy => hd _ hv hy
  refine inter_mem ((T.isOpen_chartDomain k x).mem_nhds hx)
    ((continuousAt_extChartAt_symm x).preimage_mem_nhds (hO.mem_nhds ?_))
  rwa [extChartAt_to_inv]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem gradient_sub_eventuallyEq {f g : M → V} (hf : F.IsSmoothAt f x)
    (hg : F.IsSmoothAt g x) : F.gradient (fun y => f y - g y) =ᶠ[𝓝 x]
      fun y => F.gradient f y - F.gradient g y := by
  filter_upwards [hf.eventually_isDiffAt, hg.eventually_isDiffAt] with y hy hy'
  exact PiLp.ext fun i => deriv_sub hy hy'

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem exists_enorm_sub_le (h : F.TendstoSmoothlyAt l u v x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ O ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ O, ‖u i y - v y‖ₑ ≤ ε := by
  obtain ⟨O, hO, h1⟩ := TendstoNearM.exists_nhds_norm_sub_lt h
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  refine ⟨O, hO, (h1 r (by exact_mod_cast hr)).mono fun i hi y hy => le_trans ?_ hrε.le⟩
  have h2 := (hi y hy).le
  rw [read, read, ← map_sub, LinearIsometryEquiv.norm_map] at h2
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h2

/-- Near a point of convergence the differences are small with their derivatives. -/
theorem TendstoSmoothlyAt.exists_orderSize_le (h : F.TendstoSmoothlyAt l u v x) (m : ℕ) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ O ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ O, F.orderSize m (fun z => u i z - v z) y ≤ ε := by
  induction m generalizing V ε with
  | zero => exact exists_enorm_sub_le h hε
  | succ m ih =>
    obtain ⟨O, hO, h1⟩ := exists_enorm_sub_le h (ENNReal.half_pos hε.ne')
    obtain ⟨O', hO', h2⟩ := ih h.gradient (ENNReal.half_pos hε.ne')
    obtain ⟨W, hW, hxW, hu, hv⟩ := TendstoNearM.exists_contMDiffOn h
    refine ⟨O ∩ O' ∩ (W ∩ T.source (T.index x)), inter_mem (inter_mem hO hO')
      ((hW.inter (T.isOpen_source _)).mem_nhds ⟨hxW, T.mem_source_index x⟩), ?_⟩
    filter_upwards [h1, h2, hu] with i hi hi' hui y hy
    rw [orderSize_succ]
    refine (add_le_add (hi y hy.1.1) ?_).trans_eq (ENNReal.add_halves ε)
    rw [orderSize_congr_of_eventuallyEq m (gradient_sub_eventuallyEq
      ((isSmoothAt_iff hy.2.2).2 (hui.contMDiffAt (hW.mem_nhds hy.2.1)))
      ((isSmoothAt_iff hy.2.2).2 (hv.contMDiffAt (hW.mem_nhds hy.2.1))))]
    exact hi' y hy.1.2

section Compact

variable {s : Set M} {u : ℕ → M → V}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The derivatives of convergent sections converge. -/
theorem ConvergesSmoothly.gradient [CompleteSpace E] (hu : ∀ i, ∀ y ∈ s, F.IsSmoothAt (u i) y)
    (hv : ∀ y ∈ s, F.IsSmoothAt v y) (h : F.ConvergesSmoothly s u v) :
    F.forms.ConvergesSmoothly s (fun i => F.gradient (u i)) (F.gradient v) :=
  fun m K hKs hK ε hε => (h (m + 1) K hKs hK ε hε).mono fun i hi x hx => by
    rw [← orderSize_congr_of_eventuallyEq m (gradient_sub_eventuallyEq (hu i x (hKs hx))
      (hv x (hKs hx)))]
    exact le_add_self.trans (hi x hx)

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_read_comp (hv : ∀ y ∈ s, F.IsSmoothAt v y) (k : T.Index) (c : M) :
    ContDiffOn ℝ ∞ (F.read k v ∘ (extChartAt I c).symm)
      (T.chartDomain k c ∩ (extChartAt I c).symm ⁻¹' s) := fun _ hy =>
  (contDiffAt_comp_chart hy.1.1
    ((isSmoothAt_iff hy.1.2).1 (hv _ hy.2))).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
private theorem derivsTendsto_const {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (W : Set E) (j : ℕ) : DerivsTendsto atTop j (fun _ : ℕ => f) f W :=
  fun _ _ ε hε => Eventually.of_forall fun _ y _ => by
    rw [sub_self, show (0 : E → F) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]
    simpa using hε

private theorem derivsTendsto_read (hs : IsOpen s) {K W : Set E} (hW : IsOpen W) (hK : IsCompact K)
    (hWK : W ⊆ K) (hKs : K ⊆ T.chartDomain k c ∩ (extChartAt I c).symm ⁻¹' s)
    (hu : ∀ i, ∀ y ∈ s, F.IsSmoothAt (u i) y) (hv : ∀ y ∈ s, F.IsSmoothAt v y)
    (h : F.ConvergesSmoothly s u v) (j : ℕ) :
    DerivsTendsto atTop j (fun i => F.read k (u i) ∘ (extChartAt I c).symm)
      (F.read k v ∘ (extChartAt I c).symm) W := by
  induction j generalizing V with
  | zero =>
    refine derivsTendsto_zero_iff.2 fun ε hε => ?_
    have hK' : IsCompact ((extChartAt I c).symm '' K) := hK.image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono fun y hy => (hKs hy).1.1)
    filter_upwards [h 0 _ (image_subset_iff.2 fun y hy => (hKs hy).2) hK' (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.2 (half_pos hε))] with i hi y hy
    have h1 := hi _ (mem_image_of_mem _ (hWK hy))
    rw [orderSize_zero, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at h1
    rw [Function.comp_apply, Function.comp_apply, read, read, ← map_sub,
      LinearIsometryEquiv.norm_map]
    exact h1.trans_lt (half_lt_self hε)
  | succ j ih =>
    set φ := extChartAt I c
    set U := T.chartDomain k c ∩ φ.symm ⁻¹' s
    have hU : IsOpen U := T.isOpen_chartDomain_inter k c hs
    have hWU : W ⊆ U := hWK.trans hKs
    have hu1 (i : ℕ) := contDiffOn_read_comp (hu i) k c
    have hv1 := contDiffOn_read_comp hv k c
    have hu2 (i : ℕ) := contDiffOn_read_comp (fun y hy => (hu i y hy).gradient) k c
    have hv2 := contDiffOn_read_comp (fun y hy => (hv y hy).gradient) k c
    refine (derivsTendsto_succ_iff hW (Eventually.of_forall fun i => (hu1 i).mono hWU)
      (hv1.mono hWU)).2 ⟨(ih hu hv h).of_le j.zero_le, ?_⟩
    let q : E → (E →L[ℝ] Fin n → ℝ) × (Fin n → V →L[ℝ] V) :=
      fun y => (T.coframe k c y, fun i => F.gaugeForm k i (φ.symm y))
    have hq : ContDiffOn ℝ ∞ q U := by
      refine ((T.contDiffOn_coframe k c).mono inter_subset_left).prodMk
        (contDiffOn_pi.2 fun i y hy => ?_)
      exact (contDiffAt_comp_chart hy.1.1
        (F.contMDiffAt_gaugeForm hy.1.2 i)).contDiffWithinAt
    let Ψ : ((E →L[ℝ] Fin n → ℝ) × (Fin n → V →L[ℝ] V)) × ((PiLp 2 fun _ : Fin n => V) × V) →
        E →L[ℝ] V := fun p => ∑ i, ((ContinuousLinearMap.proj i).comp p.1.1).smulRight
      (p.2.1 i - p.1.2 i p.2.2)
    have hΨ : ContDiff ℝ ∞ Ψ := by
      refine ContDiff.sum fun i _ => ((ContinuousLinearMap.smulRightL ℝ E V).contDiff.comp
        (contDiff_const.clm_comp (contDiff_fst.comp contDiff_fst))).clm_apply ?_
      exact ((PiLp.proj 2 (fun _ : Fin n => V) i : _ →L[ℝ] V).contDiff.comp
        (contDiff_fst.comp contDiff_snd)).sub (((contDiff_apply ℝ (V →L[ℝ] V) i).comp
          (contDiff_snd.comp contDiff_fst)).clm_apply (contDiff_snd.comp contDiff_snd))
    have hd (w : M → V) (hw : ∀ y ∈ s, F.IsSmoothAt w y) {y : E} (hy : y ∈ U) :
        fderiv ℝ (F.read k w ∘ φ.symm) y =
          Ψ (q y, F.forms.read k (F.gradient w) (φ.symm y), F.read k w (φ.symm y)) := by
      have h1 := (hw _ hy.2).isDiffAt
      rw [T.fderiv_eq_sum_coframe hy.1 ((isDiffAt_iff hy.1.2).1 h1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [forms_read_gradient hy.1.2 h1, add_sub_cancel_right]
    have h1 := (ih (fun i y hy => (hu i y hy).gradient) (fun y hy => (hv y hy).gradient)
      (h.gradient hu hv)).prodMk (ih hu hv h) hW (Eventually.of_forall fun i => (hu2 i).mono hWU)
        (hv2.mono hWU) (Eventually.of_forall fun i => (hu1 i).mono hWU) (hv1.mono hWU)
    have h2 := (derivsTendsto_const q W j).prodMk h1 hW (Eventually.of_forall fun _ => hq.mono hWU)
      (hq.mono hWU) (Eventually.of_forall fun i => ((hu2 i).prodMk (hu1 i)).mono hWU)
        ((hv2.prodMk hv1).mono hWU)
    exact (DerivsTendsto.comp j hW hK hWK hU hKs (hq.prodMk (hv2.prodMk hv1)) isOpen_univ
      hΨ.contDiffOn (mapsTo_univ _ _) (Eventually.of_forall fun i =>
        (hq.prodMk ((hu2 i).prodMk (hu1 i))).mono hWU) h2).2.congr hW
      (Eventually.of_forall fun i y hy => hd _ (hu i) (hWU hy)) fun y hy => hd _ hv (hWU hy)

/-- **Convergence on compact sets** is convergence near every point. -/
theorem convergesSmoothly_iff (hs : IsOpen s) (hu : ∀ i, ∀ y ∈ s, F.IsSmoothAt (u i) y)
    (hv : ∀ y ∈ s, F.IsSmoothAt v y) :
    F.ConvergesSmoothly s u v ↔ ∀ x ∈ s, F.TendstoSmoothlyAt atTop u v x := by
  refine ⟨fun h x hx => ?_, fun h m K hKs hK ε hε => ?_⟩
  · have hx' : extChartAt I x x ∈ T.chartDomain (T.index x) x ∩ (extChartAt I x).symm ⁻¹' s :=
      ⟨MetricFrame.mem_chartDomain (T.mem_source_index x), by
        rwa [mem_preimage, extChartAt_to_inv]⟩
    have : ProperSpace E := FiniteDimensional.proper_real E
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((T.isOpen_chartDomain_inter _ x hs).mem_nhds hx')
    have hsub' := Metric.ball_subset_closedBall.trans hsub
    exact ⟨Metric.ball (extChartAt I x x) r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      Eventually.of_forall fun i => (contDiffOn_read_comp (hu i) _ x).mono hsub',
      (contDiffOn_read_comp hv _ x).mono hsub', derivsTendsto_read hs Metric.isOpen_ball
        (isCompact_closedBall _ r) Metric.ball_subset_closedBall hsub hu hv h⟩
  · refine hK.induction_on (p := fun K => ∀ᶠ i in atTop, ∀ x ∈ K,
      F.orderSize m (fun y => u i y - v y) x ≤ ε) (Eventually.of_forall fun _ _ h => h.elim)
      (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
      (fun s t hs ht => by
        filter_upwards [hs, ht] with i hi hi' y hy
        exact hy.elim (hi y) (hi' y)) fun x hx => ?_
    obtain ⟨O, hO, h1⟩ := (h x (hKs hx)).exists_orderSize_le m hε
    exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, h1⟩

end Compact

end MetricBundle

end FurtherProofs.InstantonKnot

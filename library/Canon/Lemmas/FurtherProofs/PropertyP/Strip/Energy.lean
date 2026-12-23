/-
Tori on which the energy of a connection is small.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The energy in a strip of tori

An integrable function has small integrals over some of the tori at late times.

## Main results

* `FurtherProofs.PropertyP.TorusStrip.exists_lintegral_coord_le`: integrals in coordinates.
* `FurtherProofs.PropertyP.TorusStrip.exists_integral_torus_le`: the tori.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Metric Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {t : ℝ}

namespace TorusStrip

variable (Φ : TorusStrip e G)

/-- The points of the strip at the times in `J`. -/
def slab (J : Set ℝ) : Set M :=
  Φ.coord '' {p | 0 < p 0 ∧ p 0 ∈ J}

/-- The strip is open. -/
theorem isOpen_image_coord (he : IsLocalFrameOn I E ∞ e univ) {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    (hU0 : ∀ p ∈ U, 0 < p 0) : IsOpen (Φ.coord '' U) := by
  have := FiniteDimensional.complete ℝ E
  have h0 : IsOpen {p : Fin 4 → ℝ | 0 < p 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h1 : IsLocalDiffeomorphOn 𝓘(ℝ, Fin 4 → ℝ) I ∞ Φ.coord U := fun p =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (by
        filter_upwards [h0.mem_nhds (hU0 p p.2)] with y hy
          using Φ.contMDiffOn_coord.contMDiffAt (h0.mem_nhds hy))
      (bijective_of_matrix (D := (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I Φ.coord p).toLinearMap)
        (he.toBasisAt (mem_univ _)) (Φ.det_matrix_ne_zero fun k => p.1 k.succ) fun i => by
          simp only [he.toBasisAt_coe]
          exact Φ.mfderiv_coord (hU0 p p.2) i)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← h1.isLocalHomeomorphOn.map_nhds_eq hp]
  exact Filter.image_mem_map (hU.mem_nhds hp)

theorem isOpen_slab (he : IsLocalFrameOn I E ∞ e univ) {J : Set ℝ} (hJ : IsOpen J) :
    IsOpen (Φ.slab J) :=
  Φ.isOpen_image_coord he ((isOpen_lt continuous_const (continuous_apply 0)).inter
    (hJ.preimage (continuous_apply 0))) fun _ hp => hp.1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Integrals in coordinates** are bounded by integrals over the manifold, uniformly in the
time. -/
theorem exists_lintegral_coord_le (he : IsLocalFrameOn I E ∞ e univ) : ∃ C : ℝ≥0,
    ∀ (t : ℝ) (v : Fin 4 → ℝ) (f : M → ℝ≥0∞), 2 ≤ t → v 0 = 0 → ‖v‖ ≤ 1 → Measurable f →
      ∫⁻ p in ball (Pi.single 0 t) (1 / 2), f (extendTime Φ.coord (p + v)) ≤
        C * ∫⁻ x in Φ.slab (ball t (1 / 2)), f x ∂frameVolume e := by
  have hd : Continuous fun y => (Φ.matrix y).det :=
    Continuous.matrix_det (continuous_matrix fun i j => (Φ.contDiff_matrix i j).continuous)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) 2).exists_bound_of_continuousOn
    (hd.inv₀ Φ.det_matrix_ne_zero).continuousOn
  refine ⟨B.toNNReal, fun t v f ht hv hv1 hf => ?_⟩
  set U : Set (Fin 4 → ℝ) := ball (Pi.single 0 t) (1 / 2) with hU
  set Ψ : (Fin 4 → ℝ) → M := fun p => extendTime Φ.coord (p + v) with hΨ
  have hF := contMDiff_extendTime Φ.contMDiffOn_coord
  have hΨs : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) I ∞ Ψ := hF.comp (contDiff_id.add contDiff_const).contMDiff
  have hU0 : ∀ p ∈ U, |p 0 - t| < 1 / 2 := fun p hp => by
    have h := (dist_le_pi_dist p _ 0).trans_lt (mem_ball.1 hp)
    rwa [Pi.single_eq_same, Real.dist_eq] at h
  have hU1 : ∀ p ∈ U, 1 < (p + v) 0 := fun p hp => by
    have h := (abs_lt.1 (hU0 p hp)).1
    show 1 < p 0 + v 0
    rw [hv]
    linarith
  have hU2 : ∀ p ∈ U, (fun k : Fin 3 => (p + v) k.succ) ∈ closedBall (0 : Fin 3 → ℝ) 2 :=
    fun p hp => by
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 fun k => ?_)
    have h1 := (dist_le_pi_dist p _ k.succ).trans_lt (mem_ball.1 hp)
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k), dist_zero_right] at h1
    have h2 := (norm_le_pi_norm v k.succ).trans hv1
    exact (norm_add_le _ _).trans (by linarith)
  have hΨU : ∀ p ∈ U, Ψ p ∈ Φ.slab (ball t (1 / 2)) := fun p hp => by
    refine ⟨p + v, ⟨one_pos.trans (hU1 p hp), ?_⟩, (extendTime_of_one_le (hU1 p hp).le).symm⟩
    show dist (p 0 + v 0) t < 1 / 2
    rw [hv, add_zero]
    exact hU0 p hp
  have hm := (Φ.isOpen_slab he (isOpen_ball (x := t) (ε := 1 / 2))).measurableSet
  have hinj : InjOn Ψ U := fun p hp p' hp' h => by
    have h1 := (extendTime_of_one_le (hU1 p hp).le).symm.trans
      (h.trans (extendTime_of_one_le (hU1 p' hp').le))
    refine add_right_cancel (Φ.eq_of_coord_eq (one_pos.trans (hU1 p' hp'))
      (one_pos.trans (hU1 p hp)) h1 ?_)
    rw [dist_add_right]
    linarith [dist_triangle_right p p' (Pi.single 0 t), mem_ball.1 hp, mem_ball.1 hp']
  have hle : (volume.restrict U).map Ψ ≤
      (B.toNNReal : ℝ≥0∞) • (frameVolume e).restrict (Φ.slab (ball t (1 / 2))) := by
    refine Measure.le_iff.2 fun S hS => ?_
    have hS' := (hΨs.continuous.measurable hS).inter (isOpen_ball (x := Pi.single 0 t)
      (ε := (1 / 2 : ℝ))).measurableSet
    have h1 := frameVolume_image_eq_lintegral_det he hΨs isOpen_ball hinj
      (A := fun p => Φ.matrix fun k => (p + v) k.succ) (fun _ _ => Φ.det_matrix_ne_zero _)
      (fun p hp i => ?_) hS' inter_subset_right
    · rw [Measure.map_apply hΨs.continuous.measurable hS,
        Measure.restrict_apply (hΨs.continuous.measurable hS), Measure.smul_apply,
        Measure.restrict_apply hS, ← setLIntegral_one, smul_eq_mul]
      have h2 : Ψ '' (Ψ ⁻¹' S ∩ U) ⊆ S ∩ Φ.slab (ball t (1 / 2)) :=
        image_subset_iff.2 fun p hp => ⟨hp.1, hΨU p hp.2⟩
      refine le_trans ?_ (mul_le_mul_right (measure_mono h2) _)
      rw [h1, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_mono' hS' fun p hp => ?_
      have h3 := hB _ (hU2 p hp.2)
      have h4 := abs_pos.2 (Φ.det_matrix_ne_zero fun k => (p + v) k.succ)
      rw [Pi.inv_apply, norm_inv, Real.norm_eq_abs] at h3
      have h5 := mul_le_mul_of_nonneg_right h3 h4.le
      rw [inv_mul_cancel₀ h4.ne'] at h5
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_le_ofReal h5).trans_eq (ENNReal.ofReal_mul' h4.le)
    · have h2 : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun p => p + v) p
          (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) :=
        ((hasFDerivAt_id (𝕜 := ℝ) p).add_const v).hasMFDerivAt
      have h3 := ((hF (p + v)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p h2
      exact (congrArg (fun L => L (Pi.single i 1)) h3.mfderiv).trans
        (Φ.mfderiv_extendTime_coord (hU1 p hp) i)
  calc ∫⁻ p in U, f (Ψ p) = ∫⁻ x, f x ∂(volume.restrict U).map Ψ :=
        (lintegral_map hf hΨs.continuous.measurable).symm
    _ ≤ ∫⁻ x, f x ∂((B.toNNReal : ℝ≥0∞) • (frameVolume e).restrict (Φ.slab (ball t (1 / 2)))) :=
        lintegral_mono' hle le_rfl
    _ = _ := lintegral_smul_measure _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- The slabs at different integral times are disjoint. -/
theorem pairwise_disjoint_slab :
    Pairwise (Function.onFun Disjoint fun n : ℕ => Φ.slab (ball (n : ℝ) (1 / 2))) := by
  refine fun n m hnm => disjoint_left.2 ?_
  rintro _ ⟨p, ⟨hp, hpn⟩, rfl⟩ ⟨p', ⟨hp', hpm⟩, h⟩
  obtain ⟨i, j, rfl⟩ := Φ.exists_eq_add hp hp' h
  have h1 : (p + Pi.single 2 (i : ℝ) + Pi.single 3 (j : ℝ) : Fin 4 → ℝ) 0 = p 0 := by simp
  rw [h1] at hpm
  refine hnm ?_
  have h2 : |(n : ℝ) - m| < 1 := by
    rw [← Real.dist_eq]
    linarith [dist_triangle_left (n : ℝ) m (p 0), mem_ball.1 hpn, mem_ball.1 hpm]
  have h3 : |(n : ℤ) - m| < 1 := by exact_mod_cast h2
  have h4 := Int.abs_lt_one_iff.1 h3
  omega

/-- The integral over a period. -/
theorem integral_add_of_periodic {f : ℝ → ℝ} (hf : ∀ s, f (s + 1) = f s) (c : ℝ) :
    ∫ s in (0 : ℝ)..1, f (c + s) = ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_comp_add_left, add_zero,
    Function.Periodic.intervalIntegral_add_eq hf c 0, zero_add]

/-- **Tori on which an integrable function has a small integral** exist at late times. -/
theorem exists_integral_torus_le (he : IsLocalFrameOn I E ∞ e univ) {f : M → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hfG : ∀ (g : G) (x : M), f (g • x) = f x)
    (hint : Integrable f (frameVolume e)) (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ t x : ℝ, T ≤ t ∧ 1 < t ∧
      |x| < 1 / 2 ∧ ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, f (Φ.coord ![t, x, s, s']) ≤ ε := by
  obtain ⟨C, hC⟩ := Φ.exists_lintegral_coord_le he
  -- the energy at late times
  set A : ℕ → Set M := fun n => Φ.slab (ball (n : ℝ) (1 / 2)) with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => (Φ.isOpen_slab he isOpen_ball).measurableSet
  have h1 : ∑' n, ∫⁻ x in A n, ENNReal.ofReal (f x) ∂frameVolume e ≠ ⊤ := by
    rw [← lintegral_iUnion hAm Φ.pairwise_disjoint_slab]
    refine ((setLIntegral_le_lintegral _ _).trans_lt ?_).ne
    exact (hasFiniteIntegral_iff_ofReal (.of_forall hf0)).1 hint.2
  have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1)
    (Or.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at h2
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (T + 1))
  obtain ⟨n, hn, hnN⟩ := ((h2.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
    (Filter.eventually_ge_atTop N)).exists
  have hn' : max 2 (T + 1) ≤ (n : ℝ) := hN.trans (by exact_mod_cast hnN)
  have hn2 : (2 : ℝ) ≤ n := (le_max_left _ _).trans hn'
  -- the integral over all the tori
  set U : Set (Fin 4 → ℝ) := ball (Pi.single 0 (n : ℝ)) (1 / 2) with hU
  set S : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1 with hS
  set w : ℝ × ℝ → Fin 4 → ℝ := fun z => Pi.single 2 z.1 + Pi.single 3 z.2 with hw
  have hF := contMDiff_extendTime Φ.contMDiffOn_coord
  have hwc : Continuous w := ((continuous_single (A := fun _ : Fin 4 => ℝ) 2).comp
    continuous_fst).add ((continuous_single 3).comp continuous_snd)
  have hk : Continuous fun z : (Fin 4 → ℝ) × (ℝ × ℝ) => f (extendTime Φ.coord (z.1 + w z.2)) :=
    hf.comp (hF.continuous.comp (continuous_fst.add (hwc.comp continuous_snd)))
  have h3 : ∫⁻ p in U, ∫⁻ z in S, ENNReal.ofReal (f (extendTime Φ.coord (p + w z))) ≤
      ENNReal.ofReal ε := by
    rw [lintegral_lintegral_swap (hk.measurable.ennreal_ofReal.aemeasurable)]
    have hw1 : ∀ z ∈ S, w z 0 = 0 ∧ ‖w z‖ ≤ 1 := fun z hz => by
      refine ⟨by simp [hw], (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩
      have h4 : |z.1| ≤ 1 ∧ |z.2| ≤ 1 := ⟨abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩,
        abs_le.2 ⟨by linarith [hz.2.1], hz.2.2⟩⟩
      fin_cases i <;> simp [hw, h4.1, h4.2]
    refine (setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Ioc) fun z hz =>
      hC n (w z) _ hn2 (hw1 z hz).1 (hw1 z hz).2 hf.measurable.ennreal_ofReal).trans ?_
    rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, mul_one, mul_one]
    exact hn
  have hvol : volume U = 1 := by
    rw [hU, Real.volume_pi_ball _ (by norm_num)]
    norm_num
  obtain ⟨p, hp, hpε⟩ := exists_le_setLAverage (μ := volume) (s := U)
    (f := fun p => ∫⁻ z in S, ENNReal.ofReal (f (extendTime Φ.coord (p + w z))))
    (by rw [hvol]; simp) (by rw [hvol]; simp)
    (hk.measurable.ennreal_ofReal.lintegral_prod_right').aemeasurable
  rw [setLAverage_eq, hvol, div_one] at hpε
  replace hpε := hpε.trans h3
  have hp0 : |p 0 - n| < 1 / 2 := by
    have h := (dist_le_pi_dist p _ 0).trans_lt (mem_ball.1 hp)
    rwa [Pi.single_eq_same, Real.dist_eq] at h
  have hp1 : |p 1| < 1 / 2 := by
    simpa using (dist_le_pi_dist p _ 1).trans_lt (mem_ball.1 hp)
  have hp2 : 1 < p 0 := by linarith [(abs_lt.1 hp0).1]
  refine ⟨p 0, p 1, by linarith [(abs_lt.1 hp0).1, le_max_right 2 (T + 1)], hp2, hp1, ?_⟩
  set k : ℝ → ℝ → ℝ := fun s s' => f (Φ.coord ![p 0, p 1, s, s']) with hkdef
  have hk1 : ∀ s s', k (s + 1) s' = k s s' := fun s s' => by
    have h4 : ![p 0, p 1, s + 1, s'] = ![p 0, p 1, s, s'] + Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    show f (Φ.coord ![p 0, p 1, s + 1, s']) = _
    rw [h4, Φ.coord_add_first (p := ![p 0, p 1, s, s']) (one_pos.trans hp2), hfG]
  have hk2 : ∀ s s', k s (s' + 1) = k s s' := fun s s' => by
    have h4 : ![p 0, p 1, s, s' + 1] = ![p 0, p 1, s, s'] + Pi.single 3 1 := by
      ext i
      fin_cases i <;> simp
    show f (Φ.coord ![p 0, p 1, s, s' + 1]) = _
    rw [h4, Φ.coord_add_second (p := ![p 0, p 1, s, s']) (one_pos.trans hp2), hfG]
  have h5 : ∀ z, f (extendTime Φ.coord (p + w z)) = k (p 2 + z.1) (p 3 + z.2) := fun z => by
    have h4 : p + w z = ![p 0, p 1, p 2 + z.1, p 3 + z.2] := by
      ext i
      fin_cases i <;> simp [hw]
    rw [h4, extendTime_of_one_le (by exact hp2.le)]
  have h6 : IntegrableOn (fun z : ℝ × ℝ => f (extendTime Φ.coord (p + w z))) S :=
    ((hk.comp (Continuous.prodMk_right p)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self
        Ioc_subset_Icc_self)
  rw [← ofReal_integral_eq_lintegral_ofReal h6 (.of_forall fun _ => hf0 _),
    ENNReal.ofReal_le_ofReal_iff hε.le, Measure.volume_eq_prod, setIntegral_prod _ h6] at hpε
  simp only [← intervalIntegral.integral_of_le zero_le_one, h5,
    integral_add_of_periodic (hk2 _)] at hpε
  rwa [integral_add_of_periodic (f := fun s => ∫ s' in (0 : ℝ)..1, k s s')
    fun s => by simp only [hk1]] at hpε

end TorusStrip

end FurtherProofs.PropertyP

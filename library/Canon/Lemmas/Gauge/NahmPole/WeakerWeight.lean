/-
Functionals that are bounded in a weaker weight.
-/
import Canon.Lemmas.Gauge.NahmPole.Refine.ExtendValue

/-!
# Functionals bounded in a weaker weight

A functional on `y^{s-1} L²` given by `ψ / y` times a covector on the values is bounded in the norm
of `L²` only if `ψ / y` is square integrable.

## Main results

* `KapustinWitten.EdgeLebesgue.memLp_div_of_abs_le`: this statement.
-/

open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten.EdgeLebesgue

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {s : ℝ}

/-- **Functionals bounded in a weaker weight.** -/
theorem memLp_div_of_abs_le {κ : EdgeLebesgue 𝒰 (s - 1) →L[ℝ] EdgeLebesgue 𝒰 (1 - 1)}
    (hκ : ∀ f c, (κ f).rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => z 3 ^ (s - 1) • f.rep c z)
    {c : Fin 𝒰.size} {ψ : Coord → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {ℓ : Target 𝔸 →L[ℝ] ℝ} {w : Target 𝔸} (hw : w ∈ equationValues G) (hℓ : ℓ w = 1) {C : ℝ}
    (hC : ∀ f : EdgeLebesgue 𝒰 (s - 1),
      |∫ z in 𝒰.region c, ψ z * z 3 ^ (s - 2) * ℓ (f.rep c z)| ≤ C * ‖κ f‖) :
    MemLp (fun z => ψ z / z 3) 2 (volume.restrict (𝒰.region c)) := by
  obtain ⟨M, hM, hM'⟩ := exists_extend (𝒰 := 𝒰) (s - 1) c
  obtain ⟨N, hN, hN'⟩ := exists_extend (𝒰 := 𝒰) (1 - 1) c
  have hm := ae_restrict_mem (μ := volume) (𝒰.isOpen_region c).measurableSet
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  let E : ℕ → Set Coord := fun n => {z | δ n < z 3}
  have hE : ∀ n, MeasurableSet (E n) := fun n =>
    measurableSet_lt measurable_const (measurable_pi_apply 3)
  -- the functions that are cut off are square integrable
  have hcut : ∀ n (p : ℝ), MemLp ((E n).indicator fun z => ψ z * z 3 ^ p) 2
      (volume.restrict (𝒰.region c)) := fun n p => by
    have h : Continuous fun z : Coord => ψ z * max (z 3) (δ n) ^ p :=
      hψ.mul (((continuous_apply 3).max continuous_const).rpow_const fun z =>
        Or.inl (lt_max_of_lt_right (hδ n)).ne')
    have e : (E n).indicator (fun z => ψ z * z 3 ^ p) =
        (E n).indicator fun z => ψ z * max (z 3) (δ n) ^ p :=
      indicator_congr fun z hz => by rw [max_eq_left (le_of_lt hz)]
    rw [e]
    exact (h.memLp_of_hasCompactSupport hc.mul_right).indicator (hE n)
  have hsq : ∀ n, IntegrableOn (fun z => (ψ z / z 3) ^ 2) (E n)
      (volume.restrict (𝒰.region c)) := fun n => by
    refine (integrable_indicator_iff (hE n)).1 ((hcut n (-1)).integrable_sq.congr
      (Eventually.of_forall fun z => ?_))
    by_cases hz : z ∈ E n
    · simp [hz, Real.rpow_neg_one, div_eq_mul_inv]
    · simp [hz]
  have key : ∀ n, ∫ z in E n, ‖(ψ z / z 3) ^ 2‖ ∂(volume.restrict (𝒰.region c)) ≤
      (|C| * N * ‖w‖) ^ 2 := fun n => by
    set J := ∫ z in E n, ‖(ψ z / z 3) ^ 2‖ ∂(volume.restrict (𝒰.region c))
    have hJ : 0 ≤ J := integral_nonneg fun z => norm_nonneg _
    have hu : ∀ p : ℝ, MemLp (fun z => (E n).indicator (fun z => ψ z * z 3 ^ p) z • w) 2
        (volume.restrict (𝒰.region c)) := fun p =>
      (ContinuousLinearMap.toSpanSingleton ℝ w).comp_memLp' (hcut n p)
    have hw' : ∀ p : ℝ, ∀ᵐ z ∂volume.restrict (𝒰.region c),
        (E n).indicator (fun z => ψ z * z 3 ^ p) z • w ∈ equationValues G := fun p =>
      Eventually.of_forall fun z => Submodule.smul_mem _ _ hw
    obtain ⟨f, hf, hfS, -⟩ := hM' (𝒰.core c) subset_rfl _ (hu (-s)) (hw' (-s))
      (hm.mono fun z hz h => absurd hz.1.2 h)
    obtain ⟨f', hf', hfS', hn⟩ := hN' (𝒰.core c) subset_rfl _ (hu (-1)) (hw' (-1))
      (hm.mono fun z hz h => absurd hz.1.2 h)
    have hκf : κ f = f' := eq_of_isSupported subset_rfl (fun d => by
      filter_upwards [hκ f d, hfS d] with z h1 h2 h3
      rw [h1, h2 h3, smul_zero]) hfS' (by
      filter_upwards [hκ f c, hf, hf', hm] with z h1 h2 h3 h4
      rw [h1, h2, h3, smul_smul]
      congr 1
      by_cases hz : z ∈ E n
      · rw [indicator_of_mem hz, indicator_of_mem hz, mul_left_comm, ← Real.rpow_add h4.2]
        ring_nf
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero])
    have h1 : ∫ z in 𝒰.region c, ψ z * z 3 ^ (s - 2) * ℓ (f.rep c z) = J := by
      refine (integral_congr_ae ?_).trans (integral_indicator (hE n))
      filter_upwards [hf, hm] with z h2 h4
      rw [h2, map_smul, hℓ, smul_eq_mul, mul_one]
      by_cases hz : z ∈ E n
      · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
        have h5 : z 3 ^ (s - 2) * z 3 ^ (-s) = (z 3 ^ 2)⁻¹ := by
          rw [← Real.rpow_add h4.2, show s - 2 + -s = -2 by ring, Real.rpow_neg (le_of_lt h4.2),
            Real.rpow_two]
        calc _ = ψ z ^ 2 * (z 3 ^ (s - 2) * z 3 ^ (-s)) := by ring
          _ = _ := by rw [h5]; ring
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    set e := (eLpNorm (fun z => (E n).indicator (fun z => ψ z * z 3 ^ (-1 : ℝ)) z • w) 2
      (volume.restrict (𝒰.region c))).toReal
    have h2 : e ^ 2 = ‖w‖ ^ 2 * J := by
      refine Eq.trans ?_ ((norm_sq_Lp_eq ((hu (-1)).toLp _) (hu (-1)).coeFn_toLp).trans ?_)
      · rw [Lp.norm_toLp]
      · rw [← integral_const_mul]
        refine (integral_congr_ae ?_).trans (integral_indicator (hE n))
        filter_upwards with z
        by_cases hz : z ∈ E n
        · rw [indicator_of_mem hz, indicator_of_mem hz, norm_smul, mul_pow, Real.rpow_neg_one,
            norm_pow, div_eq_mul_inv, mul_comm]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz]
          simp
    have h3 : J ≤ |C| * N * e := by
      have h4 := hC f
      rw [h1, abs_of_nonneg hJ, hκf] at h4
      calc J ≤ C * ‖f'‖ := h4
        _ ≤ |C| * (N * e) := mul_le_mul (le_abs_self C) hn (norm_nonneg _) (abs_nonneg C)
        _ = _ := by ring
    rcases hJ.eq_or_lt with h | h
    · rw [← h]
      positivity
    · refine le_of_mul_le_mul_right ?_ h
      calc J * J ≤ (|C| * N * e) * (|C| * N * e) := mul_self_le_mul_self hJ h3
        _ = (|C| * N) ^ 2 * e ^ 2 := by ring
        _ = _ := by rw [h2]; ring
  refine (memLp_two_iff_integrable_sq (hψ.measurable.div
    (measurable_pi_apply 3)).aestronglyMeasurable).2 (AECover.integrable_of_integral_norm_bounded
      (l := atTop) (φ := E) ⟨?_, hE⟩ _ hsq (Eventually.of_forall key))
  filter_upwards [hm] with z hz
  exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (show 0 < z 3 from hz.2)

end KapustinWitten.EdgeLebesgue

end

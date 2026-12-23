/-
The loss of energy at a point is a multiple of 8π².
-/
import Canon.Lemmas.Gauge.EnergyQuantization.SphereMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quantisation of the energy lost at a point

Let `χ` be a cut-off on an open subset `U` of `ℝ⁴`, equal to one near the closed set `C`.  For two
connection forms on `U` with values in the matrices, gauge equivalent on `U \ C` by a map to
`SU(2)`, the integrals of `χ tr (F ∧ F)` differ by a multiple of `8 π²`.  If the transforms of a
sequence of forms converge with first derivatives on compact subsets of `U \ C` to a form defined
on all of `U`, then the differences tend to `8 π² ℤ`.

For an anti-self-dual form the density `tr (F ∧ F)` is the energy density, for the Frobenius norm.

## Main results

* `Gauge.EnergyQuantization.exists_tendsto_setIntegral_pontryagin`: sequences.
* `Gauge.EnergyQuantization.exists_int_eq_of_tendsto`: a limit difference is in `8 π² ℤ`.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology Matrix.Norms.L2Operator Real

noncomputable section

namespace Gauge.EnergyQuantization

open CurvatureEstimates (Space basisVec pd)

variable {U C : Set (Space 4)} {χ : Space 4 → ℝ}

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- The pairing of the cut-off with the Chern–Simons form is continuous for convergence of the
components and of their first derivatives. -/
theorem tendsto_setIntegral_csPairing {W : Set (Space 4)} (hW : IsOpen W)
    {c : ι → Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    {a : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hc : ∀ᶠ n in l, ∀ i, ContDiffOn ℝ ∞ (c n i) W) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) W)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hdχ : tsupport (fderiv ℝ χ) ⊆ W)
    (h0 : ∀ i, TendstoUniformlyOn (fun n => c n i) (a i) l (tsupport (fderiv ℝ χ)))
    (h1 : ∀ i j, TendstoUniformlyOn (fun n => fun x => pd j (c n i) x) (fun x => pd j (a i) x) l
      (tsupport (fderiv ℝ χ))) :
    Tendsto (fun n => ∫ x in W, alt4 (fun i j k m => pd i χ x * csTerm traceRe (c n) x j k m)) l
      (𝓝 (∫ x in W, alt4 (fun i j k m => pd i χ x * csTerm traceRe a x j k m))) := by
  set K := tsupport (fderiv ℝ χ)
  have hK : IsCompact K := hχc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_fderiv_subset ℝ)
  have hp : ∀ i, Continuous fun x => pd i χ x := fun i =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  -- the integrand as a function of the point and of the jet of the form
  set Φ : Space 4 × (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) ×
      (Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) → ℝ := fun p =>
    alt4 fun i j k m => pd i χ p.1 *
      (traceRe (p.2.1 j * p.2.2 m k) + 2 / 3 * traceRe (p.2.1 j * p.2.1 k * p.2.1 m))
  have hΦ : Continuous Φ := by
    simp only [Φ, alt4, alt3]
    fun_prop
  have heq : ∀ (b : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ) (x : Space 4),
      alt4 (fun i j k m => pd i χ x * csTerm traceRe b x j k m) =
        Φ (x, fun i => b i x, fun i j => pd j (b i) x) := fun b x => rfl
  have hzero : ∀ (b : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ) (x : Space 4), x ∉ K →
      Φ (x, fun i => b i x, fun i j => pd j (b i) x) = 0 := fun b x hx => by
    simp [Φ, alt4, alt3, pd, image_eq_zero_of_notMem_tsupport hx]
  simp only [heq]
  have hjet : ∀ b : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, ContDiffOn ℝ ∞ (b i) W) →
      ContinuousOn (fun x => (x, (fun i => b i x), fun i j => pd j (b i) x)) W := fun b hb =>
    continuousOn_id.prodMk ((continuousOn_pi.2 fun i => (hb i).continuousOn).prodMk
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (contDiffOn_pd (n := 0) hW ((hb i).of_le (by simp)) j).continuousOn))
  have hrestrict : ∀ b : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ,
      ∫ x in W, Φ (x, (fun i => b i x), fun i j => pd j (b i) x) =
        ∫ x in K, Φ (x, (fun i => b i x), fun i j => pd j (b i) x) := fun b =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hW.measurableSet hdχ fun x hx =>
      hzero b x hx.2
  simp only [hrestrict]
  -- a bound for the jets
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn ((hjet a ha).mono hdχ)).isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := (isCompact_closedBall
    (0 : Space 4 × (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) × (Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ))
    (|R| + 1)).exists_bound_of_continuousOn hΦ.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
  · filter_upwards [hc] with n hn
    exact (hΦ.comp_continuousOn ((hjet _ hn).mono hdχ)).aestronglyMeasurable hK.measurableSet
  · have hnear : ∀ i, ∀ᶠ n in l, ∀ x ∈ K, ‖c n i x - a i x‖ ≤ 1 ∧
        ∀ j, ‖pd j (c n i) x - pd j (a i) x‖ ≤ 1 := fun i => by
      have e0 := Metric.tendstoUniformlyOn_iff.1 (h0 i) 1 one_pos
      have e1 := eventually_all.2 fun j => Metric.tendstoUniformlyOn_iff.1 (h1 i j) 1 one_pos
      filter_upwards [e0, e1] with n hn hn' x hx
      exact ⟨by rw [← dist_eq_norm, dist_comm]; exact (hn x hx).le, fun j => by
        rw [← dist_eq_norm, dist_comm]; exact (hn' j x hx).le⟩
    filter_upwards [eventually_all.2 hnear] with n hn
    refine (ae_restrict_mem hK.measurableSet).mono fun x hx => hB _ ?_
    have hax := mem_closedBall_zero_iff.1 (hR (mem_image_of_mem _ hx))
    have hax' : ‖(x, (fun i => a i x), fun i j => pd j (a i) x)‖ ≤ |R| :=
      hax.trans (le_abs_self R)
    rw [Prod.norm_mk, Prod.norm_mk, max_le_iff, max_le_iff] at hax'
    rw [mem_closedBall_zero_iff, Prod.norm_mk, Prod.norm_mk, max_le_iff, max_le_iff]
    refine ⟨hax'.1.trans (by linarith [abs_nonneg R]), ?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      exact (norm_le_norm_add_norm_sub' _ (a i x)).trans (add_le_add
        ((norm_le_pi_norm (fun i => a i x) i).trans hax'.2.1) (hn i x hx).1)
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      exact (norm_le_norm_add_norm_sub' _ (pd j (a i) x)).trans (add_le_add
        (((norm_le_pi_norm (fun j => pd j (a i) x) j).trans
          (norm_le_pi_norm (fun i j => pd j (a i) x) i)).trans hax'.2.2) ((hn i x hx).2 j))
  · exact integrableOn_const hK.measure_ne_top
  · refine (ae_restrict_mem hK.measurableSet).mono fun x hx => ?_
    exact (hΦ.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      ((tendsto_pi_nhds.2 fun i => (h0 i).tendsto_at hx).prodMk_nhds
        (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (h1 i j).tendsto_at hx)))

/-- **Sequences.**  If the transforms of `a n` by maps to `SU(2)` on `U \ C` converge, with first
derivatives, on the support of `dχ` to a form on `U`, then the differences of the integrals of
the second Chern density tend to `8 π² ℤ`. -/
theorem exists_tendsto_setIntegral_pontryagin (hU : IsOpen U) (hC : IsClosed C)
    {a : ι → Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    {b : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ} {u : ι → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (ha : ∀ n i, ContDiffOn ℝ ∞ (a n i) U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (U \ C))
    (huG : ∀ n, ∀ x ∈ U \ C, u n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) (hone : ∀ x ∈ C, χ =ᶠ[𝓝 x] fun _ => 1)
    (h0 : ∀ i, TendstoUniformlyOn (fun n => gaugeAct (u n) (a n) i) (b i) l
      (tsupport (fderiv ℝ χ)))
    (h1 : ∀ i j, TendstoUniformlyOn (fun n => fun x => pd j (gaugeAct (u n) (a n) i) x)
      (fun x => pd j (b i) x) l (tsupport (fderiv ℝ χ))) :
    ∃ k : ι → ℤ, Tendsto (fun n => (∫ x in U, χ x * pontryagin traceRe (a n) x) -
      (∫ x in U, χ x * pontryagin traceRe b x) - 8 * π ^ 2 * k n) l (𝓝 0) := by
  have hW : IsOpen (U \ C) := hU.sdiff hC
  have hWU : U \ C ⊆ U := sdiff_subset
  have hdχ : tsupport (fderiv ℝ χ) ⊆ U \ C := fun x hx =>
    ⟨hχU (tsupport_fderiv_subset ℝ hx), fun hxC => notMem_tsupport_iff_eventuallyEq.2
      ((hone x hxC).eventuallyEq_nhds.mono fun y hy => by simp [hy.fderiv_eq]) hx⟩
  choose k hk using fun n => exists_int_setIntegral_cubicPairing hU hC (hu n) (huG n) hχ hχc hχU
    hone
  refine ⟨fun n => -k n, ?_⟩
  have hc : ∀ n i, ContDiffOn ℝ ∞ (gaugeAct (u n) (a n) i) (U \ C) := fun n i => by
    have hs : ContDiffOn ℝ ∞ (fun x => star (u n x)) (U \ C) :=
      (starL' ℝ :
        Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp_contDiffOn (hu n)
    exact ((hs.mul ((ha n i).mono hWU)).mul (hu n)).add
      (hs.mul (contDiffOn_pd hW ((hu n).of_le (by simp)) i))
  have hrestrict : ∀ G : Space 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      ∫ x in U, alt4 (fun i j k m => pd i χ x * G x j k m) =
        ∫ x in U \ C, alt4 (fun i j k m => pd i χ x * G x j k m) := fun G =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hWU fun x hx => by
      simp [alt4, alt3, pd, image_eq_zero_of_notMem_tsupport fun h => hx.2 (hdχ h)]
  have hlim := (tendsto_setIntegral_csPairing hW (Eventually.of_forall hc)
    (fun i => (hb i).mono hWU) hχ hχc hdχ h0 h1).const_sub
      (∫ x in U \ C, alt4 (fun i j k m => pd i χ x * csTerm traceRe b x j k m))
  rw [sub_self] at hlim
  refine hlim.congr fun n => ?_
  rw [setIntegral_mul_pontryagin traceRe traceRe_mul_comm hU (ha n) hχ hχc hχU,
    setIntegral_mul_pontryagin traceRe traceRe_mul_comm hU hb hχ hχc hχU, hrestrict, hrestrict,
    setIntegral_csPairing_gaugeAct traceRe traceRe_mul_comm hW (fun i => (ha n i).mono hWU) (hu n)
      (fun x hx => (Matrix.mem_specialUnitaryGroup_iff.1 (huG n x hx)).1) (fun _ _ _ => rfl) hχ hχc
      hdχ, hk n]
  push_cast
  ring

omit [l.IsCountablyGenerated] in
/-- A limit of numbers whose distance to `8 π² ℤ` tends to zero is a multiple of `8 π²`. -/
theorem exists_int_eq_of_tendsto [l.NeBot] {D : ι → ℝ} {L : ℝ} {k : ι → ℤ}
    (hD : Tendsto D l (𝓝 L)) (hk : Tendsto (fun n => D n - 8 * π ^ 2 * k n) l (𝓝 0)) :
    ∃ m : ℤ, L = 8 * π ^ 2 * m := by
  have hπ : (8 : ℝ) * π ^ 2 ≠ 0 := by positivity
  have h : Tendsto (fun n => (k n : ℝ)) l (𝓝 (L / (8 * π ^ 2))) := by
    have := (hD.sub hk).div_const (8 * π ^ 2)
    simpa [hπ] using this
  obtain ⟨m, hm⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto h
    (Eventually.of_forall fun n => mem_range_self (k n))
  exact ⟨m, by rw [hm]; field_simp⟩

end Gauge.EnergyQuantization

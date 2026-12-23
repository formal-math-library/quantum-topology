/-
Connections with the same limits at the ends have the same charge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Class
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Solution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.EndValue

/-!
# The charge and the limits at the ends

Two connections whose difference is in `L²` and `L⁴` have the same charge, on every manifold with an
exhaustion of bounded slope.  The limits at the ends need not be flat.  So the energy may be
infinite, and it is only assumed that it is bounded on the shells between two integral values of the
exhaustion.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasBoundedEnergy`: bounded energy on the shells.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.abs_transgression_le`: a bound for the
  transgression field.
* `FurtherProofs.InstantonKnot.QuaternionBundle.integral_chargeDensity_sub_eq_zero_of_memLp`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.charge_eq_of_isNear`: the same limits, the same
  charge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Shells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : Ω → ℝ}

/-- The products of a square integrable function and a function which is square integrable over
shells, with one bound, have small integrals over far shells. -/
theorem tendsto_setIntegral_shell_mul_sqrt (hτ : Measurable τ) {f g : Ω → ℝ} (hf : MemLp f 2 μ)
    (hg : ∀ n : ℕ, IntegrableOn g {x | τ x ∈ Icc (n : ℝ) (n + 1)} μ) (hg0 : ∀ x, 0 ≤ g x) {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, g x ∂μ ≤ C) :
    (∀ n : ℕ, IntegrableOn (fun x => |f x| * √(g x)) {x | τ x ∈ Icc (n : ℝ) (n + 1)} μ) ∧
    Tendsto (fun n : ℕ => ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, |f x| * √(g x) ∂μ) atTop
      (𝓝 0) := by
  have hs : ∀ n : ℕ, MemLp (fun x => √(g x)) 2 (μ.restrict {x | τ x ∈ Icc (n : ℝ) (n + 1)}) :=
    fun n => (memLp_two_iff_integrable_sq
      (hg n).aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
        ((hg n).congr (ae_of_all _ fun x => (Real.sq_sqrt (hg0 x)).symm))
  refine ⟨fun n => (hf.restrict _).norm.integrable_mul (hs n), ?_⟩
  have hsq := PropertyP.tendsto_setIntegral_shell hτ hf.integrable_sq
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun x => by positivity)
    (g := fun n : ℕ => √(∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, |f x ^ 2| ∂μ) * √C) ?_
    (by simpa using hsq.sqrt.mul_const _)
  filter_upwards [hC] with n hn
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict {x | τ x ∈ Icc (n : ℝ) (n + 1)})
    Real.HolderConjugate.two_two (f := f) (g := fun x => √(g x))
    (by simpa using hf.restrict _) (by simpa using hs n)
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (hg0 _),
    Real.norm_eq_abs, sq_abs] at hh
  simp only [abs_pow, sq_abs]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (integral_nonneg fun x => hg0 x) hn (by norm_num))
    (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _))

/-- Integrals with cut-offs which tend to one. -/
theorem tendsto_integral_stepCutoff_mul (hτ : Measurable τ) {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x, PropertyP.stepCutoff n (τ x) * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((PropertyP.contDiff_stepCutoff n).continuous.measurable.comp hτ).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) hf.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (PropertyP.abs_stepCutoff_le_one _ _)
  · obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [PropertyP.stepCutoff_eq_one (hN.le.trans (Nat.cast_le.2 hn)), one_mul]

end Shells

/-- A bound for the form `⟨a ∧ F⟩`. -/
theorem abs_wedgeField_le {a : Fin 4 → ℍ[ℝ]} {F : Fin 4 → Fin 4 → ℍ[ℝ]} {c d : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ c) (hF : ∀ i j, ‖F i j‖ ≤ d) (l : Fin 4) :
    |PropertyP.wedgeField a F l| ≤ 3 * (c * d) := by
  have h : ∀ i j k, |inner ℝ (a i) (F j k)| ≤ c * d := fun i j k =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (ha i) (hF j k) (norm_nonneg _)
      ((norm_nonneg _).trans (ha i)))
  refine Fin.cases ?_ (fun l => ?_) l
  · refine (abs_neg _).trans_le ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => h _ _ _).trans_eq ?_))
    simp
  · refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (h _ _ _)
      (h _ _ _))) (h _ _ _)).trans_eq ?_)
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

variable (F A B) in
/-- The transgression field is small where the connections are near each other. -/
theorem abs_transgression_le (x : M) (l : Fin 4) : |F.transgression A B x l| ≤
    3 * (‖B x - A x‖ * √(F.energyDensity A x) + ‖B x - A x‖ * √(F.energyDensity B x) +
      ‖B x - A x‖ ^ 3) := by
  have ha : ∀ i, ‖B x i - A x i‖ ≤ ‖B x - A x‖ := fun i => PiLp.norm_apply_le (B x - A x) i
  have h1 : ∀ i j, ‖(2⁻¹ : ℝ) • (F.curvature A i j x + F.curvature B i j x) -
      (6⁻¹ : ℝ) • ⁅B x i - A x i, B x j - A x j⁆‖ ≤
        √(F.energyDensity A x) + √(F.energyDensity B x) + ‖B x - A x‖ ^ 2 := fun i j => by
    have h2 := F.norm_curvature_le_sqrt A i j x
    have h3 := F.norm_curvature_le_sqrt B i j x
    have h4 : ‖⁅B x i - A x i, B x j - A x j⁆‖ ≤ 2 * ‖B x - A x‖ ^ 2 := by
      have h5 : ∀ i j, ‖(B x i - A x i) * (B x j - A x j)‖ ≤ ‖B x - A x‖ ^ 2 := fun i j => by
        rw [norm_mul, sq]
        exact mul_le_mul (ha i) (ha j) (norm_nonneg _) (norm_nonneg _)
      rw [Ring.lie_def, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (h5 i j) (h5 j i))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    have h6 := norm_add_le (F.curvature A i j x) (F.curvature B i j x)
    have h7 := norm_nonneg (F.curvature A i j x)
    have h8 := norm_nonneg (F.curvature B i j x)
    nlinarith [sq_nonneg ‖B x - A x‖]
  refine (abs_wedgeField_le ha h1 l).trans_eq ?_
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {τ : M → ℝ}

variable (F) in
/-- The energies of the connection on the shells between two integral values of `τ` are bounded. -/
def HasBoundedEnergy (τ : M → ℝ) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, F.energyDensity A x ∂T.volume ≤ C

/-- Finite energy is bounded on the shells. -/
theorem HasBoundedEnergy.of_integrable (h : Integrable (F.energyDensity A) T.volume) :
    F.HasBoundedEnergy τ A :=
  ⟨_, .of_forall fun _ => setIntegral_le_integral h (ae_of_all _ (F.energyDensity_nonneg A))⟩

/-- Bounded energy depends on the densities off a compact set only. -/
theorem HasBoundedEnergy.congr (h : F.HasBoundedEnergy τ A) (hτ : Continuous τ) {L : Set M}
    (hL : IsCompact L) (he : ∀ x ∉ L, F.energyDensity B x = F.energyDensity A x) :
    F.HasBoundedEnergy τ B := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨R, hR⟩ := (hL.image hτ).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt R
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop m] with n hn hmn
  refine (setIntegral_congr_fun (hτ.measurable measurableSet_Icc) fun x hx => he x fun hxL => ?_
    ).trans_le hn
  exact ((hR (mem_image_of_mem τ hxL)).trans_lt hm).not_ge ((Nat.cast_le.2 hmn).trans hx.1)

variable [BoundarylessManifold I M]

/-- Gauge transformations preserve bounded energy. -/
theorem HasBoundedEnergy.gaugeTransform (h : F.HasBoundedEnergy τ A) (hA : F.IsConnection A)
    {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) : F.HasBoundedEnergy τ (F.gaugeTransform u A) := by
  have h1 : F.energyDensity (F.gaugeTransform u A) = F.energyDensity A := funext fun x =>
    energyDensity_gaugeTransform (hA.1.isDiffAt x) (hu.1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup hu x)
  rwa [HasBoundedEnergy, h1]

variable [SigmaCompactSpace M] [T2Space M]

/-- **Connections with the same limits at the ends have the same charge.**  The difference of the
connections is in `L²` and `L⁴`, and their energies are bounded on the shells. -/
theorem integral_chargeDensity_sub_eq_zero_of_memLp (hτ : PropertyP.IsExhaustion T.frame τ)
    (hA : F.IsConnection A) (hB : F.IsConnection B) (h2 : MemLp (fun x => B x - A x) 2 T.volume)
    (h4 : MemLp (fun x => B x - A x) 4 T.volume) (hEA : F.HasBoundedEnergy τ A)
    (hEB : F.HasBoundedEnergy τ B)
    (hi : Integrable (fun x => F.chargeDensity B x - F.chargeDensity A x) T.volume) :
    ∫ x, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume = 0 := by
  have hτm : Measurable τ := hτ.contMDiff.continuous.measurable
  obtain ⟨D, hD0, hD⟩ := PropertyP.exists_bound_deriv_stepCutoff
  obtain ⟨K, hK⟩ := hτ.exists_bound
  obtain ⟨a, ha⟩ := hEA
  obtain ⟨b, hb⟩ := hEB
  set S : ℕ → Set M := fun n => {x | τ x ∈ Icc (n : ℝ) (n + 1)} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => hτm measurableSet_Icc
  have he : ∀ {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}, F.IsConnection A → ∀ n,
      IntegrableOn (F.energyDensity A) (S n) T.volume := fun hA n =>
    ((continuous_energyDensity hA).continuousOn.integrableOn_compact
      (hτ.isCompact_le (n + 1))).mono_set fun x hx => hx.2
  have hA' := tendsto_setIntegral_shell_mul_sqrt hτm h2.norm (he hA) (F.energyDensity_nonneg A) ha
  have hB' := tendsto_setIntegral_shell_mul_sqrt hτm h2.norm (he hB) (F.energyDensity_nonneg B) hb
  have h3 : Integrable (fun x => ‖B x - A x‖ ^ 3) T.volume := by
    refine ((h2.integrable_norm_pow two_ne_zero).add
      (h4.integrable_norm_pow four_ne_zero)).mono' (h2.1.norm.pow 3) (ae_of_all _ fun x => ?_)
    have h := norm_nonneg (B x - A x)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (‖B x - A x‖ ^ 2 - ‖B x - A x‖), sq_nonneg ‖B x - A x‖,
      sq_nonneg (‖B x - A x‖ ^ 2)]
  have h3' := PropertyP.tendsto_setIntegral_shell hτm h3
  simp only [abs_norm] at hA' hB'
  have hi' : ∀ n, IntegrableOn (fun x => ‖B x - A x‖ * √(F.energyDensity A x) +
      ‖B x - A x‖ * √(F.energyDensity B x) + |‖B x - A x‖ ^ 3|) (S n) T.volume := fun n =>
    ((hA'.1 n).add (hB'.1 n)).add h3.abs.integrableOn
  have hlim := ((hA'.2.add hB'.2).add h3').const_mul (D * |K| * 4 * 3)
  simp only [add_zero, mul_zero] at hlim
  refine tendsto_nhds_unique (tendsto_integral_stepCutoff_mul hτm hi)
    (squeeze_zero_norm (fun n => ?_) hlim)
  rw [integral_mul_chargeDensity_sub hA hB (hτ.isBoundedCutoff_step n).contMDiff
    (hτ.hasCompactSupport_comp (r := n + 1) fun t ht => PropertyP.stepCutoff_eq_zero ht), norm_neg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S n) fun x hx => ?_]
  · refine (norm_integral_le_of_norm_le ((hi' n).const_mul (D * |K| * 4 * 3))
      (ae_of_all _ fun x => ?_)).trans_eq ?_
    · refine (norm_sum_le_of_le Finset.univ (n := fun _ => D * |K| * (3 *
        (‖B x - A x‖ * √(F.energyDensity A x) + ‖B x - A x‖ * √(F.energyDensity B x) +
          |‖B x - A x‖ ^ 3|))) fun i _ => ?_).trans_eq ?_
      · rw [norm_mul, abs_of_nonneg (by positivity : 0 ≤ ‖B x - A x‖ ^ 3),
          hτ.frameDeriv_comp ((PropertyP.contDiff_stepCutoff n).differentiable (by simp)), norm_mul]
        exact mul_le_mul (mul_le_mul (hD _ _) ((hK x i).trans (le_abs_self K)) (norm_nonneg _) hD0)
          (F.abs_transgression_le A B x i) (norm_nonneg _) (by positivity)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    · rw [integral_const_mul, integral_add _ h3.abs.integrableOn, integral_add (hA'.1 n) (hB'.1 n)]
      exact (hA'.1 n).add (hB'.1 n)
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [hτ.frameDeriv_comp ((PropertyP.contDiff_stepCutoff n).differentiable (by simp)),
      PropertyP.deriv_stepCutoff_eq_zero hx, zero_mul, zero_mul]

/-- **Near connections have the same charge.** -/
theorem charge_eq_of_isNear (hτ : PropertyP.IsExhaustion T.frame τ) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (h : T.IsNear A B) (hEA : F.HasBoundedEnergy τ A)
    (hEB : F.HasBoundedEnergy τ B) (hiA : Integrable (F.chargeDensity A) T.volume)
    (hiB : Integrable (F.chargeDensity B) T.volume) : F.charge A = F.charge B := by
  have h1 := integral_chargeDensity_sub_eq_zero_of_memLp hτ hB hA h.memLp_two h.memLp_four hEB hEA
    (hiA.sub hiB)
  rw [charge, charge, sub_eq_zero.1 ((integral_sub hiA hiB).symm.trans h1)]

end QuaternionBundle

end FurtherProofs.InstantonKnot

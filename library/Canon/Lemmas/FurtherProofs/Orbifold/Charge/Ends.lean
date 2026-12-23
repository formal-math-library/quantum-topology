/-
Connections over an orbifold with the same limits at the ends have the same charge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Transgression
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Class
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Solution
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cutoff

/-!
# The charge and the limits at the ends of orbifolds

Two connections whose difference is in `L²` and `L⁴` have the same charge, over every orbifold with
an exhaustion of bounded slope.  The limits at the ends need not be flat.  So the energy may be
infinite, and it is only assumed that it is bounded on the shells between two integral values of the
exhaustion.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.HasBoundedEnergy`: bounded energy on the shells.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.abs_transgression_le`: a bound for the transgression
  field.
* `FurtherProofs.Orbifold.QuaternionBundle.integral_chargeDensity_sub_eq_zero_of_memLp`,
  `FurtherProofs.Orbifold.QuaternionBundle.charge_eq_of_isNear`: the same limits, the same charge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace
open InstantonKnot (tendsto_integral_stepCutoff_mul tendsto_setIntegral_shell_mul_sqrt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

variable (F A B) in
/-- The transgression field is small where the connections are near each other. -/
theorem abs_transgression_le (x : M) (l : Fin 4) : |F.transgression A B x l| ≤
    3 * (‖B x - A x‖ * √(F.energyDensity A x) + ‖B x - A x‖ * √(F.energyDensity B x) +
      ‖B x - A x‖ ^ 3) := by
  have h := F.onCover.abs_transgression_le (A ∘ proj) (B ∘ proj) (lift x) l
  rw [InstantonKnot.QuaternionBundle.transgression] at h
  simp only [Function.comp_apply, proj_lift] at h
  exact h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {τ : M → ℝ}

variable (F) in
/-- The energies of the connection on the shells between two integral values of `τ` are bounded. -/
def HasBoundedEnergy (τ : M → ℝ) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, F.energyDensity A x ∂T.volume ≤ C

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

variable [I.Boundaryless]

/-- Gauge transformations preserve bounded energy. -/
theorem HasBoundedEnergy.gaugeTransform (h : F.HasBoundedEnergy τ A) (hA : F.IsConnection A)
    {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) : F.HasBoundedEnergy τ (F.gaugeTransform u A) := by
  have h1 : F.energyDensity (F.gaugeTransform u A) = F.energyDensity A := funext fun x =>
    energyDensity_gaugeTransform (hA.1.isDiffAt x) (hu.1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup hu x)
  rwa [HasBoundedEnergy, h1]

variable [T2Space M]

/-- **Connections with the same limits at the ends have the same charge.**  The difference of the
connections is in `L²` and `L⁴`, and their energies are bounded on the shells. -/
theorem integral_chargeDensity_sub_eq_zero_of_memLp (hτ : T.IsExhaustion τ)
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
theorem charge_eq_of_isNear (hτ : T.IsExhaustion τ) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (h : T.IsNear A B) (hEA : F.HasBoundedEnergy τ A)
    (hEB : F.HasBoundedEnergy τ B) (hiA : Integrable (F.chargeDensity A) T.volume)
    (hiB : Integrable (F.chargeDensity B) T.volume) : F.charge A = F.charge B := by
  have h1 := integral_chargeDensity_sub_eq_zero_of_memLp hτ hB hA h.memLp_two h.memLp_four hEB hEA
    (hiA.sub hiB)
  rw [charge, charge, sub_eq_zero.1 ((integral_sub hiA hiB).symm.trans h1)]

end FurtherProofs.Orbifold.QuaternionBundle

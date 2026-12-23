/-
Large `N` duality on the three-sphere for the invariants of the resolved conifold.
-/
import Canon.Lemmas.ChernSimons.PairProduct
import Canon.Lemmas.GopakumarVafa.ConifoldFreeEnergy
import Canon.Lemmas.GopakumarVafa.ConifoldInvariants
import Canon.Lemmas.GopakumarVafa.ConstantMapValue

/-!
# Large `N` duality on the three-sphere

The phase between the continued partition function and that of level `k` depends on the rank
alone.  The invariants of the resolved conifold are the multiple-cover numbers if the Hodge integrals
are those of the recursions, and the expansion of `log Z_N` has the free energies of the conifold as
coefficients, the constant maps contributing `(-1) ^ g ∫ λ_(g-1)^3` in genus `g ≥ 2`.

## Main results

* `GopakumarVafa.exists_phase_forall_level`: the phase.
* `GopakumarVafa.largeNDuality_of_hasHodgeNumbers`: the duality.
-/

noncomputable section

open Finset Filter Asymptotics GromovWitten
open scoped Nat Real

namespace GopakumarVafa

/-- **The phase is independent of the level**: the continuation to the coupling of level `k` is
the partition function of level `k` times a unit number depending on the rank alone. -/
theorem exists_phase_forall_level (N : ℕ) (hN : 1 ≤ N) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k : ℕ,
      ChernSimons.unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N)) =
        u * ChernSimons.unitaryPartitionFunctionS3 N k := by
  refine ⟨Complex.I ^ (((N : ℝ) / 2 : ℝ) : ℂ) * (∏ j ∈ Icc 1 (N - 1), Complex.I ^ (N - j)) *
    (Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4))⁻¹, ?_, fun k => ?_⟩
  · rw [norm_mul, norm_mul, norm_inv, Complex.norm_cpow_real, norm_prod]
    simp [Complex.norm_exp, sq]
  · have hK : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
    have hexp := Complex.exp_ne_zero (Complex.I * π * (N : ℂ) ^ 2 / 4)
    rw [ChernSimons.unitaryPartitionFunctionS3_eq_phase_mul_norm,
      ChernSimons.norm_unitaryPartitionFunctionS3_eq_prod_pow,
      ChernSimons.unitaryThreeSphereContinuation]
    set K : ℝ := ((k + N : ℕ) : ℝ) with hKdef
    have hKc : ((k : ℂ) + N) = (K : ℂ) := by rw [hKdef]; push_cast; ring
    have hpow : (2 * π * Complex.I / ((k : ℂ) + N) / (2 * π)) ^ ((N : ℂ) / 2) =
        Complex.I ^ (((N : ℝ) / 2 : ℝ) : ℂ) * ((K ^ (-(N : ℝ) / 2) : ℝ) : ℂ) := by
      have hx : 2 * π * Complex.I / ((k : ℂ) + N) / (2 * π) = ((K⁻¹ : ℝ) : ℂ) * Complex.I := by
        rw [hKc]; push_cast; field_simp
      rw [hx, Complex.cpow_def_of_ne_zero (mul_ne_zero
          (Complex.ofReal_ne_zero.2 (inv_ne_zero hK.ne')) Complex.I_ne_zero),
        Complex.log_ofReal_mul (inv_pos.2 hK) Complex.I_ne_zero,
        Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Real.rpow_def_of_pos hK,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [Real.log_inv]
      push_cast
      ring
    have hprod : ∏ j ∈ Icc 1 (N - 1),
        (2 * Complex.sinh (j * (2 * π * Complex.I / ((k : ℂ) + N)) / 2)) ^ (N - j) =
        (∏ j ∈ Icc 1 (N - 1), Complex.I ^ (N - j)) *
          ((∏ j ∈ Icc 1 (N - 1), (2 * Real.sin (π * j / K)) ^ (N - j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      have harg : (j : ℂ) * (2 * π * Complex.I / ((k : ℂ) + N)) / 2 =
          ((π * j / K : ℝ) : ℂ) * Complex.I := by rw [hKc]; push_cast; ring
      rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin, Complex.ofReal_pow, ← mul_pow]
      push_cast
      ring
    rw [hpow, hprod]
    push_cast
    field_simp

/-- **Large `N` duality on the three-sphere**, given that the Hodge integrals are the numbers of the
recursions. -/
theorem largeNDuality_of_hasHodgeNumbers (H : ∀ g, HasHodgeNumbers g) :
    (∀ (N : ℕ) (gs : ℝ), 1 ≤ N → 0 < gs → 0 < ChernSimons.unitaryThreeSpherePartition N gs) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k : ℕ,
      ChernSimons.unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N)) =
        u * (ChernSimons.unitaryPartitionFunctionS3 N k : ℂ)) ∧
    ∃ (GW : ℕ → ℕ → ℚ) (F : ℕ → ℝ → ℝ),
      (∀ g d : ℕ, 0 < d → resolvedConifold.gwInvariant g (conifoldClass d) =
        algebraMap ℚ (FractionRing (MvPolynomial (Fin 2) ℚ)) (GW g d)) ∧
      (∀ (g : ℕ) (t : ℝ), 0 < t →
        Summable (fun d : ℕ => (GW g (d + 1) : ℝ) * Real.exp (-(d + 1) * t)) ∧
        F g t = (if 2 ≤ g then (-1 : ℝ) ^ g *
            ((hodgeIntegral (R := ℚ) g 0 (MvPolynomial.X (g - 1) ^ 3) : ℚ) : ℝ) else 0) +
          ∑' d : ℕ, (GW g (d + 1) : ℝ) * Real.exp (-(d + 1) * t)) ∧
      ∃ a₀ a₁ a₂ a₃ b₀ b₁ c : ℝ, ∀ t : ℝ, 0 < t → ∀ G : ℕ, 2 ≤ G →
        (fun N : ℕ =>
          Real.log (ChernSimons.unitaryThreeSpherePartition N (t / N)) -
            ((t / N) ^ (-2 : ℤ) * (-F 0 t + a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) +
              F 1 t + b₀ + b₁ * t + c * Real.log (t / N) +
              ∑ g ∈ Finset.Icc 2 G, (-1 : ℝ) ^ (g - 1) * (t / N) ^ (2 * g - 2) * F g t))
          =O[atTop] fun N : ℕ => (t / N) ^ (2 * G) := by
  refine ⟨fun N gs _ hg => (partition_pos_and_real N hg).1, exists_phase_forall_level, ?_⟩
  set C : ℕ → ℚ := fun g => (-1) ^ g * hodgeIntegral g 0 (MvPolynomial.X (g - 1) ^ 3) with hC
  set GW : ℕ → ℕ → ℚ := fun g d => if d = 0 then C g else conifoldNumber g d with hGW
  have hpos : ∀ g d, 0 < d → GW g d = conifoldNumber g d := fun g d hd => if_neg hd.ne'
  have hzero : ∀ g, 2 ≤ g → GW g 0 = (-1) ^ g * (|bernoulli (2 * g)| * |bernoulli (2 * g - 2)|) /
      (2 * g * (2 * g - 2 : ℕ) * (2 * g - 2)! : ℚ) := fun g hg => by
    rw [show GW g 0 = C g from if_pos rfl, hC]
    simp only [(H g).hodgeIntegral_eq le_rfl, hodgeNumber_lambda_cube hg]
    ring
  refine ⟨GW, fun g t => (if 2 ≤ g then ((C g : ℚ) : ℝ) else 0) +
      ∑' d : ℕ, (GW g (d + 1) : ℝ) * Real.exp (-(d + 1) * t),
    fun g d hd => by rw [hpos g d hd]; exact gwInvariant_conifoldClass (H g) hd,
    fun g t ht => ⟨(hasSum_conifoldNumber_real hpos g ht).summable, by
      rw [hC]; push_cast; rfl⟩, ?_⟩
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, c, hO⟩ := exists_isBigO_log_partition_of_numbers hpos hzero
  refine ⟨a₀, a₁, a₂, a₃, b₀, b₁, c, fun t ht G hG => (hO t ht G hG).congr_left fun n => ?_⟩
  have hsum : ∀ g ∈ Icc 2 G, (∑' d : ℕ, (GW g d : ℝ) * Real.exp (-(d : ℝ) * t)) =
      (if 2 ≤ g then ((C g : ℚ) : ℝ) else 0) +
        ∑' d : ℕ, (GW g (d + 1) : ℝ) * Real.exp (-(d + 1) * t) := fun g hg => by
    rw [(hasSum_conifoldNumber_nat hpos g ht).tsum_eq,
      (hasSum_conifoldNumber_real hpos g ht).tsum_eq, if_pos (mem_Icc.1 hg).1,
      show GW g 0 = C g from if_pos rfl]
  rw [sum_congr rfl fun g hg => congrArg
    (fun s => (-1 : ℝ) ^ (g - 1) * (t / (n : ℝ)) ^ (2 * g - 2) * s) (hsum g hg)]
  simp

end GopakumarVafa

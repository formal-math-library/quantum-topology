/-
From the exponential of the glued vertices to the multiple-cover numbers.
-/
import Canon.Lemmas.GopakumarVafa.ConifoldNumbers
import Canon.Lemmas.GopakumarVafa.DiscVertex
import Canon.Lemmas.TopologicalVertex.ConifoldGluing
import Canon.Lemmas.TopologicalVertex.CouplingExpansion

/-!
# The exponential of the resolved conifold

At `q = e ^ x`, where `x` is `i` times the string coupling, the glued vertices of the resolved
conifold are the exponential of `∑ -ς(d) ^ (-2) Q ^ d / d`.  The logarithm of a series being
unique, numbers `N g d` whose series `∑ (-1) ^ (g + 1) N g d x ^ (2 g - 2) Q ^ d` has this
exponential are the multiple-cover numbers.

## Main results

* `GopakumarVafa.signedSeries_conifoldNumber`: the series of one degree.
* `GopakumarVafa.eq_conifoldNumber_of_exp`: uniqueness of the logarithm.
* `GopakumarVafa.eq_conifoldNumber_of_gluing`: the same from the glued vertices.
-/

noncomputable section

namespace GopakumarVafa

open GromovWitten SymmetricFunction Homfly.TorusKnot Finset

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The series `∑ (-1) ^ (g + 1) N g x ^ (2 g - 2)`, the genus series at `λ = -i x`. -/
def signedSeries (F : Type*) [Field F] [Algebra ℚ F] (N : ℕ → ℚ) : LaurentSeries F :=
  (genusSeries fun g => (-1) ^ (g + 1) * N g).map (algebraMap ℚ F)

/-- The coefficients of a signed series are the signed numbers. -/
theorem coeff_signedSeries (N : ℕ → ℚ) (m : ℤ) :
    (signedSeries F N).coeff m =
      algebraMap ℚ F ((genusSeries fun g => (-1) ^ (g + 1) * N g).coeff m) :=
  HahnSeries.map_coeff _ _ _

/-- Numbers are determined by their signed series. -/
theorem signedSeries_injective : Function.Injective (signedSeries F) := fun N N' h => funext fun g => by
  have h' := congrArg (fun s : LaurentSeries F => s.coeff (2 * (g : ℤ) - 2)) h
  simp only [coeff_signedSeries, coeff_genusSeries] at h'
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) ((algebraMap ℚ F).injective h')

/-- `ς(k) ^ (-2)` is `(k x) ^ (-2)` times the series of `(u / (2 sinh (u / 2))) ^ 2` at `u = k x`. -/
theorem inv_varsigma_sq {k : F} (hk : k ≠ 0) :
    (varsigma k)⁻¹ ^ 2 = HahnSeries.single (-2 : ℤ) (k ^ (-2 : ℤ)) *
      ((PowerSeries.rescale k (PowerSeries.map (algebraMap ℚ F)
        (PowerSeries.expand 2 two_ne_zero halfSinhcInvSq)) : PowerSeries F) : LaurentSeries F) := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  rw [inv_pow, eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero 2 (varsigma_ne_zero hk)),
    varsigma_eq_single_mul, mul_pow, HahnSeries.single_pow, mul_mul_mul_comm,
    HahnSeries.single_mul_single, ← map_pow, ← map_mul, ← map_pow, ← map_mul,
    sinhc, sinhcSeries, ← map_pow (PowerSeries.map _), ← map_pow, ← map_mul, ← map_mul,
    halfSinhcInvSq_mul_sq, map_one, map_one, map_one, map_one, mul_one, zpow_neg,
    show k ^ (2 : ℤ) = k ^ 2 from zpow_natCast _ 2,
    inv_mul_cancel₀ (pow_ne_zero 2 hk)]
  norm_num

/-- **The signed series of one degree** is `-d⁻¹ ς(d) ^ (-2)`. -/
theorem signedSeries_conifoldNumber {d : ℕ} (hd : d ≠ 0) :
    signedSeries F (fun g => conifoldNumber g d) =
      -(HahnSeries.C ((d : F)⁻¹) * (varsigma (d : F))⁻¹ ^ 2) := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  ext m
  rw [inv_varsigma_sq (Nat.cast_ne_zero.2 hd : (d : F) ≠ 0), HahnSeries.coeff_neg, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul, HahnSeries.coeff_single_mul, coeff_signedSeries]
  by_cases hm : ∃ g : ℕ, m = 2 * (g : ℤ) - 2
  · obtain ⟨g, rfl⟩ := hm
    have hd' : (d : F) ≠ 0 := Nat.cast_ne_zero.2 hd
    rw [coeff_genusSeries, conifoldNumber, doubleSinCoeff,
      show 2 * (g : ℤ) - 2 - -2 = ((2 * g : ℕ) : ℤ) by push_cast; ring,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      PowerSeries.coeff_expand_mul, halfSinhcInvSq, PowerSeries.coeff_mk, map_mul, map_pow,
      map_neg, map_one, map_mul, map_zpow₀, map_natCast, mul_assoc ((-1 : ℚ) ^ g),
      mul_div_assoc ((-1 : ℚ) ^ g), map_mul, map_pow, map_neg, map_one,
      show 2 * (g : ℤ) - 3 = ((2 * g : ℕ) : ℤ) + (-2) + (-1) by push_cast; ring,
      zpow_add₀ hd', zpow_add₀ hd', zpow_natCast, zpow_neg_one, pow_succ]
    have hs : ((-1 : F) ^ g) * (-1) ^ g = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-algebraMap ℚ F ((1 - 2 * (g : ℚ)) * bernoulli (2 * g) /
      (Nat.factorial (2 * g) : ℚ)) * (d : F) ^ (2 * g) * (d : F) ^ (-2 : ℤ) * (d : F)⁻¹) * hs
  · simp only [not_exists] at hm
    rw [coeff_genusSeries_of_ne _ hm, map_zero, PowerSeries.coeff_coe]
    split_ifs with hneg
    · simp
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map,
        PowerSeries.coeff_expand_of_not_dvd _ two_ne_zero]
      · simp
      · rintro ⟨j, hj⟩
        exact hm j (by omega)

/-- The power sums are determined by the complete functions. -/
theorem eq_of_completeOfPowerSum_eq {K : Type*} [CommRing K] [Algebra ℚ K] {p p' : ℕ → K}
    (h : ∀ n, completeOfPowerSum p n = completeOfPowerSum p' n) : ∀ k, 0 < k → p k = p' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 hk
    have h1 := h (j + 1)
    rw [completeOfPowerSum, completeOfPowerSum] at h1
    have h2 := smul_right_injective K (r := ((j : ℚ) + 1)⁻¹) (by positivity) h1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h2
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, completeOfPowerSum, mul_one] at h2
    rw [Finset.sum_congr rfl fun (i : Fin j) _ => by
      rw [ih (i + 1) (by omega) (Nat.succ_pos _), h (j - i)]] at h2
    exact add_left_cancel h2

/-- **Uniqueness of the logarithm**: if the exponential of the signed series of the numbers is that
of `∑ -ς(d) ^ (-2) Q ^ d / d`, the numbers are the multiple-cover numbers. -/
theorem eq_conifoldNumber_of_exp {N : ℕ → ℕ → ℚ}
    (h : ∀ n, completeOfPowerSum
        (fun k => (k : LaurentSeries F) * signedSeries F (fun g => N g k)) n
      = completeOfPowerSum (fun k => -(varsigma (k : F))⁻¹ ^ 2) n) {g d : ℕ} (hd : 0 < d) :
    N g d = conifoldNumber g d := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  have hd' : (d : F) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h1 := eq_of_completeOfPowerSum_eq h d hd
  have h2 : (d : LaurentSeries F) * signedSeries F (fun g => conifoldNumber g d) =
      -(varsigma (d : F))⁻¹ ^ 2 := by
    rw [signedSeries_conifoldNumber hd.ne', mul_neg, ← mul_assoc,
      ← map_natCast (HahnSeries.C : F →+* LaurentSeries F), ← map_mul,
      mul_inv_cancel₀ hd', map_one, one_mul]
  rw [← h2] at h1
  have h3 : (d : LaurentSeries F) ≠ 0 := by
    rw [← map_natCast (HahnSeries.C : F →+* LaurentSeries F)]
    exact HahnSeries.C_ne_zero hd'
  exact congrFun (signedSeries_injective (mul_left_cancel₀ h3 h1)) g

/-- **The multiple-cover numbers from the glued vertices**: if the exponential of the signed
series is the gluing of two one-leg vertices at `q = e ^ x`, the numbers are the multiple-cover
numbers. -/
theorem eq_conifoldNumber_of_gluing {N : ℕ → ℕ → ℚ}
    (h : ∀ n, completeOfPowerSum
        (fun k => (k : LaurentSeries ℂ) * signedSeries ℂ (fun g => N g k)) n
      = TopologicalVertex.couplingExpansion (∑ ν ∈ (YoungDiagram.finite_setOf_card n).toFinset,
          (-1) ^ n * (TopologicalVertex.vertex ⊥ ⊥ ν * TopologicalVertex.vertex ⊥ ⊥ ν.transpose)))
    {g d : ℕ} (hd : 0 < d) : N g d = conifoldNumber g d := by
  refine eq_conifoldNumber_of_exp (F := ℂ) (fun n => ?_) hd
  rw [h n, TopologicalVertex.sum_neg_one_pow_mul_vertex_mul_vertex_transpose,
    ringHom_completeOfPowerSum]
  refine completeOfPowerSum_congr (fun k hk => ?_) n
  have hc : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra hne
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
  rw [map_neg, map_pow, ← TopologicalVertex.couplingExpansion_shiftedPowerSum_bot hk,
    TopologicalVertex.shiftedPowerSum, hc, Finset.sum_range_zero, add_zero]

end GopakumarVafa

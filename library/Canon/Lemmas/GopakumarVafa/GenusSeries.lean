import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Asymptotic series in even powers of `1 / N`
-/

namespace GopakumarVafa

open Filter Asymptotics Finset

/-- `a` has the asymptotic expansion `∑ c g * N ^ (2 - 2 g)`: after the term of index `G` the
error is `O (N ^ (-2 G))`. -/
def HasEvenExpansion (a : ℕ → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ G : ℕ, (fun N : ℕ => a N - ∑ g ∈ range (G + 1), c g * (N : ℝ) ^ (2 - 2 * (g : ℤ)))
    =O[atTop] fun N : ℕ => ((N : ℝ) ^ (2 * G))⁻¹

/-- A power `N ^ (2 - 2 (G + 1))` is of the order of the error after genus `G`. -/
theorem zpow_succ_isBigO (G : ℕ) :
    (fun N : ℕ => (N : ℝ) ^ (2 - 2 * ((G + 1 : ℕ) : ℤ))) =O[atTop]
      fun N : ℕ => ((N : ℝ) ^ (2 * G))⁻¹ :=
  (isBigO_refl _ _).congr_right fun N => by
    rw [← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring

/-- The error bounds after smaller and larger genus are comparable. -/
theorem inv_pow_isBigO_of_le {G H : ℕ} (h : G ≤ H) :
    (fun N : ℕ => ((N : ℝ) ^ (2 * H))⁻¹) =O[atTop] fun N : ℕ => ((N : ℝ) ^ (2 * G))⁻¹ := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [one_mul, norm_inv, norm_inv, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))

/-- It is enough to have the expansion from some genus on. -/
theorem HasEvenExpansion.of_eventually {a c : ℕ → ℝ} (G₀ : ℕ)
    (h : ∀ G, G₀ ≤ G → (fun N : ℕ => a N - ∑ g ∈ range (G + 1), c g * (N : ℝ) ^ (2 - 2 * (g : ℤ)))
      =O[atTop] fun N : ℕ => ((N : ℝ) ^ (2 * G))⁻¹) :
    HasEvenExpansion a c := by
  intro G
  induction hk : G₀ - G generalizing G with
  | zero => exact h G (by omega)
  | succ k ih =>
    have h1 := (ih (G + 1) (by omega)).trans (inv_pow_isBigO_of_le (Nat.le_succ G))
    refine (h1.add ((zpow_succ_isBigO G).const_mul_left (c (G + 1)))).congr_left fun N => ?_
    rw [sum_range_succ _ (G + 1)]
    ring

theorem HasEvenExpansion.congr {a b c : ℕ → ℝ} (h : HasEvenExpansion a c)
    (hab : ∀ᶠ N in atTop, a N = b N) : HasEvenExpansion b c := fun G =>
  (h G).congr' (hab.mono fun _ hN => by simp only [hN]) .rfl

theorem HasEvenExpansion.add {a b c d : ℕ → ℝ} (ha : HasEvenExpansion a c)
    (hb : HasEvenExpansion b d) : HasEvenExpansion (a + b) (c + d) := fun G =>
  ((ha G).add (hb G)).congr_left fun N => by
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    ring

/-- A finite combination of the powers `N ^ 2` and `1`. -/
theorem hasEvenExpansion_leading (A B : ℝ) :
    HasEvenExpansion (fun N => A * (N : ℝ) ^ 2 + B)
      (fun g => if g = 0 then A else if g = 1 then B else 0) := by
  refine .of_eventually 1 fun G hG => (isBigO_zero _ _).congr_left fun N => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hG
  rw [show 1 + k + 1 = k + 2 by omega, sum_range_succ', sum_range_succ']
  simp
  ring

/-- The coefficients of such an expansion are determined by the sequence. -/
theorem HasEvenExpansion.unique {a c d : ℕ → ℝ} (hc : HasEvenExpansion a c)
    (hd : HasEvenExpansion a d) : c = d := by
  funext g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    by_contra hne
    have hsub : c g - d g ≠ 0 := sub_ne_zero.2 hne
    have h := (hd g).sub (hc g)
    have h' : (fun N : ℕ => (c g - d g) * (N : ℝ) ^ (2 - 2 * (g : ℤ))) =O[atTop]
        fun N : ℕ => ((N : ℝ) ^ (2 * g))⁻¹ := by
      refine h.congr_left fun N => ?_
      have hs : ∑ i ∈ range g, c i * (N : ℝ) ^ (2 - 2 * (i : ℤ)) =
          ∑ i ∈ range g, d i * (N : ℝ) ^ (2 - 2 * (i : ℤ)) :=
        sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi)]
      rw [sum_range_succ, sum_range_succ, hs]
      ring
    obtain ⟨C, hC⟩ := h'.bound
    have hlim : Tendsto (fun N : ℕ => |c g - d g| * (N : ℝ) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (abs_pos.2 hsub)
    obtain ⟨N, h1, h2, h3⟩ :=
      (hC.and ((hlim.eventually_gt_atTop C).and (eventually_ge_atTop 1))).exists
    have hN : (0 : ℝ) < N := by exact_mod_cast h3
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (zpow_nonneg hN.le _),
      Real.norm_of_nonneg (by positivity)] at h1
    have e : (N : ℝ) ^ (2 - 2 * (g : ℤ)) = (N : ℝ) ^ 2 * ((N : ℝ) ^ (2 * g))⁻¹ := by
      rw [zpow_sub₀ hN.ne', ← zpow_natCast, ← zpow_natCast, div_eq_mul_inv]
      norm_num
    rw [e, ← mul_assoc] at h1
    exact h2.not_ge (le_of_mul_le_mul_right h1 (by positivity))

end GopakumarVafa

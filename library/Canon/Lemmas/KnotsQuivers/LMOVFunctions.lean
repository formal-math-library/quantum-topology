/-
The LMOV functions of a power series by Möbius inversion.
-/
import Canon.KnotsQuivers.LMOV
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential
import Canon.Lemmas.LMOV.Assembly.Moebius
import Canon.Lemmas.QuiverSeries.Plethystic

/-!
# The LMOV functions by Möbius inversion

The LMOV functions of the series `exp L` are the sums `∑ μ(n) / n * ψ_n (L_{r / n})` over the
divisors `n` of `r`, where `ψ_n` raises both variables `a` and `q` to the power `n`. So a series has
LMOV functions if and only if its constant term is `1`, and then only one family of them.

## Main results

* `KnotsQuivers.isLMOVFamily_exp_iff`
* `KnotsQuivers.existsUnique_isLMOVFamily_iff`
-/

noncomputable section

namespace KnotsQuivers

open Homfly Finset
open scoped ArithmeticFunction.Moebius

/-- The coefficients of the exponent, as sums over divisors. -/
private theorem coeff_adamsSum_mk (f : ℕ → AQField) {r : ℕ} (hr : r ≠ 0) :
    PowerSeries.coeff r (adamsSum AQField.adams (PowerSeries.mk f) : PowerSeries AQField) =
      ∑ s ∈ r.divisors, (s : AQField)⁻¹ * AQField.adams s (f (r / s)) := by
  classical
  change adamsSum AQField.adams (PowerSeries.mk f) (Finsupp.single () r) = _
  rw [adamsSum, Finsupp.degree_single]
  refine sum_congr (ext fun s => ?_) fun s _ => ?_
  · simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨by simpa using h.2 (), hr⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hr),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hr) h.1⟩, fun _ => by simpa using h.1⟩⟩
  · rw [Finsupp.mapRange_single]
    exact congrArg _ (congrArg _ (PowerSeries.coeff_mk _ _))

/-- Möbius inversion of these sums. -/
private theorem sum_moebius_coeff_adamsSum (f : ℕ → AQField) {r : ℕ} (hr : r ≠ 0) :
    ∑ n ∈ r.divisors, (μ n : AQField) / n * AQField.adams n (PowerSeries.coeff (r / n)
      (adamsSum AQField.adams (PowerSeries.mk f) : PowerSeries AQField)) = f r := by
  rw [← QuiverSeries.sum_moebius_smul_eq (M := AQField)
    (fun s => (AddMonoidHom.mulLeft (s : AQField)⁻¹).comp (AQField.adams s).toAddMonoidHom)
    (fun s t x hs ht => ?_) (fun x => ?_) f _ (fun m hm => coeff_adamsSum_mk f hm) hr]
  · refine sum_congr rfl fun n _ => ?_
    rw [zsmul_eq_mul, div_eq_mul_inv, mul_assoc]
    rfl
  · change (s : AQField)⁻¹ * AQField.adams s ((t : AQField)⁻¹ * AQField.adams t x) =
      ((s * t : ℕ) : AQField)⁻¹ * AQField.adams (s * t) x
    rw [map_mul, map_inv₀, map_natCast, LMOV.Assembly.adams_adams (Nat.pos_of_ne_zero hs)
      (Nat.pos_of_ne_zero ht), ← mul_assoc, Nat.cast_mul, mul_inv]
  · change ((1 : ℕ) : AQField)⁻¹ * AQField.adams 1 x = x
    rw [QuiverSeries.adams_one, Nat.cast_one, inv_one, one_mul]

/-- A family belongs to the series `exp L` if and only if its exponent is `L`. -/
private theorem isLMOVFamily_exp_iff_eq {L : PowerSeries AQField}
    (hL : PowerSeries.constantCoeff L = 0) (f : ℕ → AQField) :
    IsLMOVFamily ((PowerSeries.exp AQField).subst L) f ↔
      f 0 = 0 ∧ L = adamsSum AQField.adams (PowerSeries.mk f) := by
  have e : (adamsExp (fun i => (AQField.var i : AQField)) algebraicIndependent_var
      closure_range_var (PowerSeries.mk f) : PowerSeries AQField) =
      (PowerSeries.exp AQField).subst
        (adamsSum AQField.adams (PowerSeries.mk f) : PowerSeries AQField) :=
    adamsExp_eq_subst _ _ _ AQField.adams adams_var_pow _
  have h0 : PowerSeries.constantCoeff
      (adamsSum AQField.adams (PowerSeries.mk f) : PowerSeries AQField) = 0 :=
    constantCoeff_adamsSum AQField.adams (PowerSeries.mk f)
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact QuiverSeries.exp_subst_injective (σ := Unit) hL h0 (h.trans e)
  · exact (congrArg (fun G : PowerSeries AQField => (PowerSeries.exp AQField).subst G) h).trans
      e.symm

/-- **The LMOV functions by Möbius inversion**: the functions of the series `exp L`, where `L` has
no constant term, are `f_r = ∑ μ(n) / n * L_{r / n}(a ^ n, q ^ n)`, summed over the divisors `n` of
`r`. -/
theorem isLMOVFamily_exp_iff {L : PowerSeries AQField} (hL : PowerSeries.constantCoeff L = 0)
    (f : ℕ → AQField) :
    IsLMOVFamily ((PowerSeries.exp AQField).subst L) f ↔ f 0 = 0 ∧ ∀ r, r ≠ 0 →
      f r = ∑ n ∈ r.divisors,
        (μ n : AQField) / n * AQField.adams n (PowerSeries.coeff (r / n) L) := by
  rw [isLMOVFamily_exp_iff_eq hL]
  refine and_congr_right fun _ => ⟨?_, fun h => PowerSeries.ext fun r => ?_⟩
  · rintro rfl r hr
    exact (sum_moebius_coeff_adamsSum f hr).symm
  · induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases eq_or_ne r 0 with rfl | hr
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hL,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact (constantCoeff_adamsSum AQField.adams (PowerSeries.mk f)).symm
      have e := (h r hr).symm.trans (sum_moebius_coeff_adamsSum f hr).symm
      have hlt : ∀ n ∈ r.divisors.erase 1, r / n < r := fun n hn => by
        obtain ⟨h1, h2⟩ := mem_erase.1 hn
        have := Nat.pos_of_mem_divisors h2
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hr) (by omega)
      rw [← add_sum_erase _ _ (Nat.one_mem_divisors.2 hr),
        ← add_sum_erase _ _ (Nat.one_mem_divisors.2 hr),
        sum_congr rfl fun n hn => by rw [ih (r / n) (hlt n hn)]] at e
      simpa [QuiverSeries.adams_one] using add_right_cancel e

/-- **Which series have LMOV functions**: a power series has exactly one family of them if its
constant term is `1`, and otherwise none. -/
theorem existsUnique_isLMOVFamily_iff (P : PowerSeries AQField) :
    (∃! f, IsLMOVFamily P f) ↔ PowerSeries.constantCoeff P = 1 := by
  refine ⟨fun ⟨f, hf, _⟩ => ?_, fun hP => ?_⟩
  · rw [hf.2]
    exact QuiverSeries.constantCoeff_exp_subst (constantCoeff_adamsSum _ _)
  · obtain ⟨L, hL, rfl⟩ := QuiverSeries.exists_exp_subst_eq hP
    refine ⟨fun r => if r = 0 then 0 else ∑ n ∈ r.divisors,
      (μ n : AQField) / n * AQField.adams n (PowerSeries.coeff (r / n) L),
      (isLMOVFamily_exp_iff hL _).2 ⟨if_pos rfl, fun r hr => if_neg hr⟩, fun g hg => ?_⟩
    obtain ⟨h0, h⟩ := (isLMOVFamily_exp_iff hL g).1 hg
    funext r
    split_ifs with hr
    · rw [hr, h0]
    · exact h r hr

end KnotsQuivers

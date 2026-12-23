/-
The disc invariants of the torus-knot branes in closed form.
-/
import Canon.Lemmas.Homfly.FangZong.GluedSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The disc invariants

The open invariants of genus `0` with one boundary are, up to a factor, the coefficients of
`((1 - q t) / (1 - t))^(P μ)`.  In closed form the invariant of degree `d` and winding `μ` is
`(-1)^((P+Q)μ - d - 1) ∏_{m=1}^{Qμ-1} (Pμ - d + m) / (μ d! (Qμ-d)!)`.

## Main definitions

* `FurtherTheory.TorusKnotBrane.ratioPoly`: the coefficients of `((1 - q t) / (1 - t))^N`.

## Main results

* `FurtherTheory.TorusKnotBrane.openInvariant_disc`: the disc invariants.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane Homfly.TorusKnot SymmetricFunction

namespace FurtherTheory.TorusKnotBrane

/-- The coefficient of `t^n` in `((1 - q t) / (1 - t))^N`, a polynomial in `q`, for `N ≥ 1`. -/
def ratioPoly (N n : ℕ) : Polynomial ℚ :=
  ∑ d ∈ range (n + 1), Polynomial.monomial d ((-1) ^ d * (N.choose d : ℚ) *
    ((N - 1 + (n - d)).choose (N - 1) : ℚ))

/-- The coefficients of the polynomial. -/
theorem coeff_ratioPoly (N n d : ℕ) : (ratioPoly N n).coeff d = if d ≤ n then
    (-1) ^ d * (N.choose d : ℚ) * ((N - 1 + (n - d)).choose (N - 1) : ℚ) else 0 := by
  simp [ratioPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

/-- The series `((1 - q t) / (1 - t))^N` as an exponential. -/
theorem completeSeries_mul_one_sub_pow (q : ℂ) (N : ℕ) :
    completeSeries (fun k => (N : ℂ) * (1 - q ^ k)) * (1 - PowerSeries.X) ^ N =
      (1 - PowerSeries.C q * PowerSeries.X) ^ N := by
  have h1 : completeSeries (fun k => 1 - q ^ k) * (1 - PowerSeries.X) =
      1 - PowerSeries.C q * PowerSeries.X := by
    have h2 : completeSeries (fun k => -(1 : ℂ) ^ k) = 1 - PowerSeries.X := by
      simpa using completeSeries_neg_pow (1 : ℂ)
    rw [← h2, ← completeSeries_add, ← completeSeries_neg_pow q]
    congr 1
    funext k
    simp only [Pi.add_apply, one_pow]
    ring
  induction N with
  | zero =>
    have : completeSeries (fun k => ((0 : ℕ) : ℂ) * (1 - q ^ k)) = 1 := by
      refine (eq_completeSeries (by simp) ?_).symm
      ext n
      simp [powerSumSeries]
    rw [this]
    simp
  | succ N ih =>
    rw [show (fun k => ((N + 1 : ℕ) : ℂ) * (1 - q ^ k)) =
      (fun k => (N : ℂ) * (1 - q ^ k)) + fun k => 1 - q ^ k by
        funext k
        simp only [Pi.add_apply]
        push_cast
        ring, completeSeries_add, pow_succ, pow_succ, ← ih, ← h1]
    ring

/-- The values of the polynomial are coefficients of the exponential. -/
theorem aeval_ratioPoly (q : ℂ) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    Polynomial.aeval q (ratioPoly N n) =
      PowerSeries.coeff n (completeSeries fun k => (N : ℂ) * (1 - q ^ k)) := by
  have h := congrArg (· * (PowerSeries.invOneSubPow ℂ N).val) (completeSeries_mul_one_sub_pow q N)
  simp only [mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.inv_mul,
    Units.inv_eq_val_inv, mul_one] at h
  have hc : ∀ d, PowerSeries.coeff d ((1 - PowerSeries.C q * PowerSeries.X) ^ N) =
      (-1) ^ d * (N.choose d : ℂ) * q ^ d := fun d => by
    have h1 : (1 - PowerSeries.C q * PowerSeries.X : PowerSeries ℂ) =
        PowerSeries.rescale (-q) ((1 + Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) := by
      rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, map_add, map_one,
        PowerSeries.rescale_X, map_neg]
      ring
    rw [h1, ← map_pow, ← Polynomial.coe_pow, PowerSeries.coeff_rescale, Polynomial.coeff_coe,
      Polynomial.coeff_one_add_X_pow, neg_pow]
    ring
  rw [h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ratioPoly,
    map_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [hc, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hN,
    PowerSeries.coeff_mk, Polynomial.aeval_monomial]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

/-- The coefficients at the inverse value, rescaled. -/
theorem pow_mul_coeff_completeSeries {q : ℂ} (hq : q ≠ 0) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    q ^ n * PowerSeries.coeff n (completeSeries fun k => (N : ℂ) * (q⁻¹ ^ k - 1)) =
      Polynomial.aeval q (ratioPoly N n) := by
  rw [aeval_ratioPoly q hN, coeff_completeSeries, coeff_completeSeries, ← completeOfPowerSum_scale]
  refine completeOfPowerSum_congr (fun k _ => ?_) n
  rw [inv_pow]
  field_simp

/-- A polynomial over the complex numbers is known from its values off `0`. -/
theorem polynomial_eq_map_of_eval {p : Polynomial ℂ} {r : Polynomial ℚ}
    (h : ∀ q : ℂ, q ≠ 0 → p.eval q = Polynomial.aeval q r) : p = r.map (algebraMap ℚ ℂ) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {0}ᶜ) (fun q hq => ?_)
    (Set.finite_singleton 0).infinite_compl)
  show Polynomial.eval q _ = Polynomial.eval q _
  rw [h q hq, Polynomial.eval_map_algebraMap]

/-- The glued polynomial of one part `m` at the framing `N / m`. -/
theorem gluedPoly_one_point {f : ℂ} {N : ℕ} (hN : 0 < N) (m : ℕ+) (hf : f * (m : ℕ) = N) :
    gluedPoly f 0 m [] =
      (Polynomial.C (N : ℚ)⁻¹ * ratioPoly N m).map (algebraMap ℚ ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hf0 : f ≠ 0 := fun h => hN0 (by rw [← hf, h, zero_mul])
  refine polynomial_eq_map_of_eval fun q hq => ?_
  rw [eval_gluedPoly f 1 (inv_mul_cancel₀ hq), List.map_nil, List.sum_nil, add_zero,
    expansionCoeff_one_point hf0 _ _ (Int.natCast_pos.2 m.pos), Int.cast_natCast, hf,
    residue_mul_inv_zpow (analyticAt_vPow _ _), if_pos (Int.natCast_nonneg _), Int.toNat_natCast,
    taylorSeries_vPow, mul_div_assoc', pow_mul_coeff_completeSeries hq hN, map_mul,
    Polynomial.aeval_C, map_inv₀, map_natCast]
  field_simp

/-- The formal series in `q` of a glued value is the glued polynomial. -/
theorem coeff_evalSigma_cumulant (f : ℂ) (g : ℕ) (m : ℕ+) (K : List ℕ+) (d : ℕ) :
    PowerSeries.coeff d ((evalSigma (PowerSeries.C : ℂ →+* PowerSeries ℂ)
      (fun j => 1 - PowerSeries.X ^ (j + 1)) (cumulant (gPos f) m K)).coeff
        (2 * (g : ℤ) - 1 + K.length)) = (gluedPoly f g m K).coeff d := by
  have hmap := laurentMap_evalSigma Polynomial.C (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
    (fun j => 1 - Polynomial.X ^ (j + 1)) (cumulant (gPos f) m K)
  have hC : (Polynomial.coeToPowerSeries.ringHom (R := ℂ)).comp Polynomial.C = PowerSeries.C :=
    RingHom.ext fun c => by simp
  rw [hC] at hmap
  simp only [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] at hmap
  rw [← hmap, ← Polynomial.coeff_coe]
  rfl

variable {P Q : ℕ}

/-- The disc invariants as coefficients of `((1 - q t) / (1 - t))^(P μ)`. -/
theorem openInvariant_disc_eq_coeff (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {μ : ℕ}
    (hμ : 0 < μ) (d : ℕ) :
    openInvariant P Q 0 d ![μ] =
      -(-1) ^ ((P + Q) * μ) / (μ * (P * μ : ℕ)) * (ratioPoly (P * μ) (Q * μ)).coeff d := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  set m : ℕ+ := Q.toPNat hQ * μ.toPNat hμ with hm
  have hmv : (m : ℕ) = Q * μ := rfl
  have hd := congrArg (PowerSeries.coeff d) (isGlued_zero hP hQ hPQ 0 ![μ.toPNat hμ])
  have hv : (fun i => ((![μ.toPNat hμ] : Fin 1 → ℕ+) i : ℕ)) = ![μ] := by
    ext i
    fin_cases i
    rfl
  have hg := coeff_evalSigma_cumulant ((P : ℂ) / Q) 0 m [] d
  rw [gluedPoly_one_point (N := P * μ) (Nat.mul_pos hP hμ) m (by
    rw [hmv]; push_cast; field_simp), Polynomial.coeff_map, Polynomial.coeff_C_mul, hmv] at hg
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, hv] at hd
  have hd' : ((openInvariant P Q 0 d ![μ] : ℚ) : ℂ) = _ := hd.trans (congrArg _ hg)
  have hs : univ.sum ![μ] = μ := by simp
  have hp : (∏ i, ((![μ.toPNat hμ] : Fin 1 → ℕ+) i : ℂ)) = μ := by
    rw [Fin.prod_univ_one]
    rfl
  rw [← Rat.cast_inj (α := ℂ), hd', hs, hp, eq_ratCast]
  push_cast
  norm_num
  ring

/-- A product of consecutive numbers after `k`. -/
theorem prod_Icc_add_mul_factorial (k n : ℕ) :
    (∏ m ∈ Icc 1 n, ((k : ℚ) + m)) * k.factorial = (k + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), mul_right_comm, ih, ← add_assoc, Nat.factorial_succ]
    push_cast
    ring

/-- The product of the disc invariants in binomial coefficients. -/
theorem prod_Icc_eq_choose {N n d : ℕ} (hN : 0 < N) (hn : 0 < n) (hd : d ≤ n) :
    (∏ m ∈ Icc 1 (n - 1), ((N : ℚ) - d + m)) / (d.factorial * (n - d).factorial) =
      (N.choose d : ℚ) * ((N - 1 + (n - d)).choose (N - 1) : ℚ) / N := by
  rcases lt_or_ge N d with h | h
  · rw [Nat.choose_eq_zero_of_lt h, prod_eq_zero (i := d - N) (mem_Icc.2 (by omega))
      (by rw [Nat.cast_sub h.le]; ring)]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := prod_Icc_add_mul_factorial k (n - 1)
  have h2 : ((d + k).factorial : ℚ) = (d + k : ℕ) * (d + k - 1).factorial := by
    exact_mod_cast (Nat.mul_factorial_pred hN.ne').symm
  have hf : ∀ j : ℕ, (j.factorial : ℚ) ≠ 0 := fun j => by exact_mod_cast j.factorial_ne_zero
  have hN0 : ((d + k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_add_choose, Nat.cast_add_choose, h2,
    show d + k - 1 + (n - d) = k + (n - 1) by omega, ← h1]
  simp only [Nat.cast_add, add_sub_cancel_left]
  rw [Nat.cast_add] at hN0
  have := hf k
  have := hf d
  have := hf (n - d)
  have := hf (d + k - 1)
  field_simp

/-- **The disc invariants in closed form.** -/
theorem openInvariant_disc (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {μ : ℕ} (hμ : 0 < μ)
    {d : ℕ} (hd : d ≤ Q * μ) :
    openInvariant P Q 0 d ![μ] = (-1) ^ ((P + Q) * μ + d + 1) *
      (∏ m ∈ Icc 1 (Q * μ - 1), (((P * μ : ℕ) : ℚ) - d + m)) /
        (μ * (d.factorial * (Q * μ - d).factorial)) := by
  have h := prod_Icc_eq_choose (Nat.mul_pos hP hμ) (Nat.mul_pos hQ hμ) hd
  rw [openInvariant_disc_eq_coeff hP hQ hPQ hμ, coeff_ratioPoly, if_pos hd]
  linear_combination (-((-1) ^ ((P + Q) * μ + d + 1) / (μ : ℚ))) * h

/-- Beyond the degree `Q μ` there are no disc invariants. -/
theorem openInvariant_disc_eq_zero (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {μ : ℕ}
    (hμ : 0 < μ) {d : ℕ} (hd : Q * μ < d) : openInvariant P Q 0 d ![μ] = 0 := by
  rw [openInvariant_disc_eq_coeff hP hQ hPQ hμ, coeff_ratioPoly, if_neg hd.not_ge, mul_zero]

end FurtherTheory.TorusKnotBrane

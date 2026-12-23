/-
The annulus invariants of the torus-knot branes in closed form.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Disc
import Canon.Lemmas.Homfly.TorusKnot.TwoPointLinear

/-!
# The annulus invariants

With `c_N(n)` the coefficient of `t^n` in `((1 - q t) / (1 - t))^N` the open invariants of genus
`0` with two boundaries of windings `μ`, `ν` are the coefficients in `q` of
`-(-1)^((P+Q)(μ+ν)) / (μ ν) ∑_{h ≥ 1} h c_(Pμ)(Qμ + h) c_(Pν)(Qν - h)`.

## Main results

* `FurtherTheory.TorusKnotBrane.openInvariant_annulus`: the annulus invariants.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane Homfly.TorusKnot SymmetricFunction

namespace FurtherTheory.TorusKnotBrane

/-- The cumulant of two parts. -/
theorem cumulant_gPos_two (f : ℂ) (m k : ℕ+) :
    cumulant (gPos f) m [k] = MvPolynomial.C ((varsigma (f * (m : ℕ)))⁻¹ *
      (varsigma (f * (k : ℕ)))⁻¹) * ∑ h ∈ range k,
        MvPolynomial.C (pairCoeff (f * (m : ℕ)) (f * (k : ℕ)) (h + 1)) *
          vertexCoeff (f * (m : ℕ)) (m + (h + 1)) * vertexCoeff (f * (k : ℕ)) (k - (h + 1)) := by
  have h1 : ∀ x : ℕ+, gPos f [x] =
      MvPolynomial.C (varsigma (f * (x : ℕ)))⁻¹ * vertexCoeff (f * (x : ℕ)) x := fun x => by
    rw [gPos, toInts, List.map_singleton, framedProduct_cons, framedProduct_nil,
      vertexOp_apply_one, vertexCoeffInt_natCast]
    simp
  have h2 : gPos f [m, k] = MvPolynomial.C ((varsigma (f * (m : ℕ)))⁻¹ *
      (varsigma (f * (k : ℕ)))⁻¹) * compValue (f * (m : ℕ)) (f * (k : ℕ)) m k := by
    have h3 : vertexOp (f * (m : ℕ)) m (vertexOp (f * (k : ℕ)) k 1) =
        compValue (f * (m : ℕ)) (f * (k : ℕ)) m k := by
      rw [vertexOp_vertexOp, shiftPair, map_one, ← Polynomial.C_1, ← Polynomial.C_1,
        ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left, pairing_monomial]
      simp
    rw [gPos, toInts, List.map_cons, List.map_singleton, framedProduct_cons, framedProduct_cons,
      framedProduct_nil, vertexOp_C_mul, Int.cast_natCast, Int.cast_natCast, h3, map_mul, mul_assoc]
  have h4 : cumulant (gPos f) m [k] = gPos f [m, k] - gPos f [m] * gPos f [k] := by
    rw [cumulant, connectedPart_eq, splitSum_cons, splitSum_nil, splitSum_nil, if_pos rfl,
      if_neg (List.cons_ne_nil _ _), connectedPart_eq, splitSum_nil, if_pos rfl]
    ring
  have h5 : ∀ h ∈ range (k : ℕ), MvPolynomial.C (pairCoeff (f * (m : ℕ)) (f * (k : ℕ)) (h + 1)) *
      vertexCoeffInt (f * (m : ℕ)) ((m : ℕ) + ((h + 1 : ℕ) : ℤ)) *
        vertexCoeffInt (f * (k : ℕ)) ((k : ℕ) - ((h + 1 : ℕ) : ℤ)) =
      MvPolynomial.C (pairCoeff (f * (m : ℕ)) (f * (k : ℕ)) (h + 1)) *
        vertexCoeff (f * (m : ℕ)) (m + (h + 1)) * vertexCoeff (f * (k : ℕ)) (k - (h + 1)) :=
    fun h hh => by
      rw [← Nat.cast_add, ← Nat.cast_sub (mem_range.1 hh), vertexCoeffInt_natCast,
        vertexCoeffInt_natCast]
  rw [h4, h2, h1, h1, compValue, show ((k : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by simp,
    Int.toNat_natCast, sum_range_succ', sum_congr rfl h5, pairCoeff_zero]
  simp only [Nat.cast_zero, add_zero, sub_zero, vertexCoeffInt_natCast, map_mul, map_one]
  ring

/-- The leading term of an evaluated cumulant of two parts. -/
theorem coeff_zero_evalScaled_cumulant_two {f : ℂ} (hf : f ≠ 0) (lam : ℂ) (m k : ℕ+) :
    (evalScaled 1 lam (cumulant (gPos f) m [k])).coeff 0 = ∑ h ∈ range k, ((h + 1 : ℕ) : ℂ) *
      (PowerSeries.coeff (m + (h + 1))
        (completeSeries fun i => f * (m : ℕ) * (lam ^ i - 1)) *
      PowerSeries.coeff (k - (h + 1))
        (completeSeries fun i => f * (k : ℕ) * (lam ^ i - 1))) := by
  have ha : f * ((m : ℕ) : ℂ) ≠ 0 := mul_ne_zero hf (Nat.cast_ne_zero.2 m.ne_zero)
  have hb : f * ((k : ℕ) : ℂ) ≠ 0 := mul_ne_zero hf (Nat.cast_ne_zero.2 k.ne_zero)
  set a := f * ((m : ℕ) : ℂ)
  set b := f * ((k : ℕ) : ℂ)
  have hi : ∀ {x : ℂ}, x ≠ 0 → (varsigma x)⁻¹.coeff (-1) = x⁻¹ := fun {x} hx => by
    simpa using coeff_neg_one_inv_varsigma_mul hx 1
  have hv : ∀ (x : ℂ) (n : ℕ), (evalScaled 1 lam (vertexCoeff x n)).coeff 0 =
      PowerSeries.coeff n (completeSeries fun i => x * (lam ^ i - 1)) := fun x n => by
    have h := congrArg (fun s : LaurentSeries ℂ => s.coeff ((0 : ℕ) : ℤ))
      (evalScaled_vertexCoeff 1 lam x n)
    simp only [Units.val_one, one_pow, map_one, mul_one] at h
    rw [← constantCoeff_vertexSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    refine h.trans ?_
    exact HahnSeries.ofPowerSeries_apply_coeff _ _
  rw [cumulant_gPos_two, map_mul, evalScaled_C, map_sum, mul_sum, HahnSeries.coeff_sum]
  refine sum_congr rfl fun h _ => ?_
  obtain ⟨hp, hc⟩ := coeff_two_pairCoeff a b h.succ_pos
  have h1 := (hasPowersFrom_inv_varsigma a).mul (hasPowersFrom_inv_varsigma b)
  have h2 := hasPowersFrom_evalScaled 1 lam (hasWeight_vertexCoeff a ((m : ℕ) + (h + 1)))
  have h3 := hasPowersFrom_evalScaled 1 lam (hasWeight_vertexCoeff b ((k : ℕ) - (h + 1)))
  have h4 := h1.coeff_mul ((hp.mul h2).mul h3)
  rw [(hp.mul h2).coeff_mul h3, hp.coeff_mul h2, hc, hv, hv,
    (hasPowersFrom_inv_varsigma a).coeff_mul (hasPowersFrom_inv_varsigma b), hi ha, hi hb] at h4
  rw [map_mul, map_mul, evalScaled_C]
  refine h4.trans ?_
  field_simp

/-- The glued polynomial of the parts `m`, `k` at a framing with whole multiples. -/
theorem gluedPoly_two_point {f : ℂ} {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (m k : ℕ+)
    (hm : f * (m : ℕ) = M) (hk : f * (k : ℕ) = N) :
    gluedPoly f 0 m [k] = (∑ h ∈ range k, Polynomial.C ((h + 1 : ℕ) : ℚ) *
      (ratioPoly M (m + (h + 1)) * ratioPoly N (k - (h + 1)))).map (algebraMap ℚ ℂ) := by
  have hf : f ≠ 0 := fun h => hM.ne' (by rw [h, zero_mul] at hm; exact_mod_cast hm.symm)
  refine polynomial_eq_map_of_eval fun q hq => ?_
  have h := eval_coeff_evalSigma (isWeightedHomogeneous_cumulant_gPos f m [k]) 1
    (inv_mul_cancel₀ hq) (2 * ((0 : ℕ) : ℤ) - 1 + [k].length)
  rw [gluedPoly, h, show (2 * ((0 : ℕ) : ℤ) - 1 + ([k].length : ℤ)) = 0 by simp,
    coeff_zero_evalScaled_cumulant_two hf, mul_sum, map_sum]
  refine sum_congr rfl fun h hh => ?_
  have hs : (m : ℕ) + ([k].map PNat.val).sum = (m + (h + 1)) + (k - (h + 1)) := by
    have := mem_range.1 hh
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  rw [hm, hk, map_mul, map_mul, Polynomial.aeval_C, map_natCast,
    ← pow_mul_coeff_completeSeries hq hM, ← pow_mul_coeff_completeSeries hq hN, hs, Units.val_one,
    one_mul, pow_add]
  ring

variable {P Q : ℕ}

/-- **The annulus invariants in closed form.** -/
theorem openInvariant_annulus (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {μ ν : ℕ}
    (hμ : 0 < μ) (hν : 0 < ν) (d : ℕ) :
    openInvariant P Q 0 d ![μ, ν] = -(-1) ^ ((P + Q) * (μ + ν)) / (μ * ν) *
      ∑ h ∈ range (Q * ν), ((h + 1 : ℕ) : ℚ) *
        (ratioPoly (P * μ) (Q * μ + (h + 1)) * ratioPoly (P * ν) (Q * ν - (h + 1))).coeff d := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  set w : Fin 2 → ℕ+ := ![μ.toPNat hμ, ν.toPNat hν] with hw
  have hd := congrArg (PowerSeries.coeff d) (isGlued_zero hP hQ hPQ 1 w)
  have hv : (fun i => (w i : ℕ)) = ![μ, ν] := by
    ext i
    fin_cases i <;> rfl
  have hl : (List.ofFn fun i : Fin 1 => Q.toPNat hQ * w i.succ) =
      [Q.toPNat hQ * ν.toPNat hν] := by
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  have hg := coeff_evalSigma_cumulant ((P : ℂ) / Q) 0 (Q.toPNat hQ * μ.toPNat hμ)
    [Q.toPNat hQ * ν.toPNat hν] d
  rw [gluedPoly_two_point (Nat.mul_pos hP hμ) (Nat.mul_pos hP hν) _ _
    (by rw [PNat.mul_coe]; simp only [PNat.mk_coe, Nat.toPNat]; push_cast; field_simp)
    (by rw [PNat.mul_coe]; simp only [PNat.mk_coe, Nat.toPNat]; push_cast; field_simp),
    Polynomial.coeff_map, Polynomial.finsetSum_coeff] at hg
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, hv, hl] at hd
  have hd' : ((openInvariant P Q 0 d ![μ, ν] : ℚ) : ℂ) = _ := hd.trans (congrArg _ hg)
  have hs : univ.sum ![μ, ν] = μ + ν := by simp
  have hp : (∏ i, (w i : ℂ)) = μ * ν := by
    rw [Fin.prod_univ_two]
    rfl
  rw [← Rat.cast_inj (α := ℂ), hd', hs, hp, eq_ratCast]
  simp only [Polynomial.coeff_C_mul]
  push_cast
  norm_num
  left
  rfl

end FurtherTheory.TorusKnotBrane

/-
The lowest part of the connected shift of one vertex operator.
-/
import Canon.Lemmas.Homfly.TorusKnot.Weight

/-!
# The annulus vertex

The connected part of the shift by `a` of one vertex operator is a vertex series times the pair
series `exp (∑ ς(k a) ς(k b) t^k / k)`, whose coefficient of `t^h`, `h ≥ 1`, starts with
`h a b ħ^2`.  So the evaluated part of order `ħ` is linear in `a`.

## Main results

* `Homfly.TorusKnot.coeff_two_pairCoeff`: the first coefficient of the pair series.
* `Homfly.TorusKnot.exists_coeff_one_evalScaled_shiftPart`: the linearity in `a`.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction

variable {R : Type*} [CommRing R]

/-- The first coefficients multiply in a product. -/
theorem HasPowersFrom.coeff_mul {c c' : LaurentSeries R} {d e : ℤ} (hc : HasPowersFrom d c)
    (hc' : HasPowersFrom e c') : (c * c').coeff (d + e) = c.coeff d * c'.coeff e := by
  classical
  rw [HahnSeries.coeff_mul]
  refine (Finset.sum_eq_single (d, e) (fun x hx hne => ?_) fun hd => ?_).trans rfl
  · refine absurd (Finset.mem_antidiagonal.1 hx) fun h => ?_
    obtain ⟨k, hk⟩ := hc x.1 h.1
    obtain ⟨k', hk'⟩ := hc' x.2 h.2.1
    have h2 := h.2.2
    exact hne (Prod.ext (by omega) (by omega))
  · by_contra h
    exact hd (Finset.mem_antidiagonal.2
      ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, rfl⟩)

variable [Algebra ℚ R]

/-- The coefficients of the pair series have powers from `2`, and the first is `h a b`. -/
theorem coeff_two_pairCoeff (a b : R) : ∀ {h : ℕ}, 0 < h →
    HasPowersFrom 2 (pairCoeff a b h) ∧ (pairCoeff a b h).coeff 2 = (h : R) * (a * b) := by
  intro h hh
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  clear hh
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set p := fun k : ℕ => varsigma ((k : R) * a) * varsigma ((k : R) * b) with hp
    have hp2 : ∀ k, HasPowersFrom 2 (p k) := fun k => by
      simpa using (HasPowersFrom.varsigma ((k : R) * a)).mul (.varsigma ((k : R) * b))
    have hpc : ∀ k, (p k).coeff 2 = (k : R) ^ 2 * (a * b) := fun k => by
      rw [show (2 : ℤ) = 1 + 1 from rfl, hp, HasPowersFrom.coeff_mul (.varsigma _) (.varsigma _)]
      have e := coeff_varsigma_one ((k : R) * a)
      have e' := coeff_varsigma_one ((k : R) * b)
      rw [Nat.cast_one] at e e'
      rw [e, e']
      ring
    have hterm : ∀ i ∈ Finset.range (n + 1),
        HasPowersFrom 2 (p (i + 1) * pairCoeff a b (n - i)) ∧
        (p (i + 1) * pairCoeff a b (n - i)).coeff 2 =
          if i = n then ((n + 1 : ℕ) : R) ^ 2 * (a * b) else 0 := fun i hi => by
      rw [Finset.mem_range] at hi
      rcases eq_or_ne i n with rfl | hne
      · rw [Nat.sub_self, pairCoeff_zero, mul_one, if_pos rfl]
        exact ⟨hp2 _, hpc _⟩
      · obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
        have h := (hp2 (i + 1)).mul (ih j (by omega)).1
        rw [hj, if_neg hne]
        have h4 : HasPowersFrom 4 (p (i + 1) * pairCoeff a b (j + 1)) := h
        refine ⟨fun m hm => ?_, ?_⟩
        · obtain ⟨k, hk⟩ := h4 m hm
          exact ⟨k + 1, by push_cast; omega⟩
        · by_contra hc
          obtain ⟨k, hk⟩ := h4 2 hc
          omega
    have hrec : ∀ m : ℤ, ((n + 1 : ℕ) : R) * (pairCoeff a b (n + 1)).coeff m =
        (∑ i ∈ Finset.range (n + 1), p (i + 1) * pairCoeff a b (n - i)).coeff m := fun m => by
      have h := succ_mul_completeOfPowerSum p n
      rw [show pairCoeff a b = completeOfPowerSum p from rfl, ← h, ← Nat.cast_add_one,
        ← map_natCast (HahnSeries.C : R →+* LaurentSeries R), HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul]
    have hsum : (∑ i ∈ Finset.range (n + 1), p (i + 1) * pairCoeff a b (n - i)).coeff 2 =
        ((n + 1 : ℕ) : R) ^ 2 * (a * b) := by
      rw [HahnSeries.coeff_sum, Finset.sum_congr rfl fun i hi => (hterm i hi).2,
        Finset.sum_ite_eq' _ _ fun _ => ((n + 1 : ℕ) : R) ^ 2 * (a * b),
        if_pos (Finset.self_mem_range_succ n)]
    refine ⟨fun m hm => HasPowersFrom.sum (fun i hi => (hterm i hi).1) m ?_, ?_⟩
    · rw [← hrec]
      exact fun hc => hm (eq_zero_of_natCast_mul n.succ_ne_zero hc)
    · refine sub_eq_zero.1 (eq_zero_of_natCast_mul n.succ_ne_zero ?_)
      rw [mul_sub, hrec, hsum]
      ring

/-- **The annulus vertex is linear in `a`.** -/
theorem exists_coeff_one_evalScaled_shiftPart (f : ℂ) (l : ℂˣ) (lam : ℂ) (k : ℕ+) (j : ℕ) :
    ∃ e : ℂ, ∀ a : ℂ,
      (evalScaled l lam ((shiftPart a (framedProduct f) [((k : ℕ) : ℤ)]).coeff j)).coeff 1 =
        a * e := by
  set b := f * ((k : ℕ) : ℂ) with hb
  have hκ : cumulant (framedProduct f) ((k : ℕ) : ℤ) [] =
      MvPolynomial.C (varsigma b)⁻¹ * vertexCoeff b k := by
    rw [cumulant_framedProduct, shiftPart_nil _ (framedProduct_nil f), Int.cast_natCast, ← hb,
      ← Polynomial.C_1]
    congr 1
    show Polynomial.sum _ _ = _
    rw [Polynomial.sum_C_index, Nat.cast_zero, add_zero, vertexCoeffInt_natCast, mul_one]
    simp
  have hpart : ∀ a : ℂ, (shiftPart a (framedProduct f) [((k : ℕ) : ℤ)]).coeff j =
      if 0 < j ∧ j ≤ k then
        MvPolynomial.C ((varsigma b)⁻¹ * pairCoeff a b j) * vertexCoeff b (k - j) else 0 := by
    intro a
    rw [shiftPart_cons _ (framedProduct_nil f), splitSum_nil, shiftPart_nil _ (framedProduct_nil f),
      mul_one, hκ, map_mul, show shift a (MvPolynomial.C (varsigma b)⁻¹) =
        Polynomial.C (MvPolynomial.C (varsigma b)⁻¹) by simp [shift], Polynomial.C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ← mul_sub,
      shift_vertexCoeff, Polynomial.finsetSum_coeff,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, Finset.sum_ite_eq,
      Finset.mem_range]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [if_neg hj.ne', sub_zero]
      by_cases hjk : j ≤ k
      · rw [if_pos (by omega), if_pos ⟨hj, hjk⟩, map_mul, mul_assoc]
      · rw [if_neg (by omega), if_neg (fun h => hjk h.2), mul_zero]
  refine ⟨if 0 < j ∧ j ≤ k then (varsigma b)⁻¹.coeff (-1) * ((j : ℂ) * b) *
    (evalScaled l lam (vertexCoeff b (k - j))).coeff 0 else 0, fun a => ?_⟩
  rw [hpart]
  split_ifs with h
  · obtain ⟨hP, hc⟩ := coeff_two_pairCoeff a b h.1
    have hS := hasPowersFrom_inv_varsigma b
    have h1 := (hS.mul hP).coeff_mul
      (hasPowersFrom_evalScaled l lam (hasWeight_vertexCoeff b ((k : ℕ) - j)))
    rw [hS.coeff_mul hP, hc] at h1
    rw [map_mul, evalScaled, MvPolynomial.eval_C, ← evalScaled]
    refine Eq.trans h1 ?_
    ring
  · simp

end Homfly.TorusKnot

end

/-
Sums over the roots of polynomials with continuous coefficients.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum

/-!
# Sums over the roots of a polynomial

## Main results

* `GromovWitten.continuous_powerSum_roots`: the power sums of the roots of polynomials of one degree
  are continuous in the coefficients.
-/

open Polynomial Finset HasAntidiagonal

noncomputable section

namespace GromovWitten

/-- **Newton's identities** for a multiset of complex numbers. -/
private theorem powerSum_eq_mul_esymm_sub_sum (B : Multiset ℂ) {k : ℕ} (hk : 0 < k) :
    powerSum k B = (-1) ^ (k + 1) * k * B.esymm k - ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
      (-1) ^ a.1 * B.esymm a.1 * powerSum a.2 B := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep B
  have hL : univ.val.map L.get = (L : Multiset ℂ) :=
    (Fin.univ_val_map L.get).trans (congrArg _ (List.ofFn_get L))
  have hp : ∀ m, powerSum m (L : Multiset ℂ) = ∑ i, L.get i ^ m := fun m => by
    rw [← hL, powerSum_apply, Multiset.map_map]
    rfl
  have h := congrArg (MvPolynomial.aeval L.get)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin L.length) ℂ k hk)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, map_sub, MvPolynomial.psum,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm, hL, ← hp] at h
  exact h

variable {T : Type*} [TopologicalSpace T]

/-- **The power sums of the roots** of polynomials of one degree with a fixed leading coefficient
are continuous in the coefficients. -/
theorem continuous_powerSum_roots {P : T → ℂ[X]} {d : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hd : ∀ x, (P x).natDegree = d) (hlead : ∀ x, (P x).leadingCoeff = c)
    (hP : ∀ j, Continuous fun x => (P x).coeff j) (m : ℕ) :
    Continuous fun x => powerSum m (P x).roots := by
  have he : ∀ l, Continuous fun x => (P x).roots.esymm l := fun l => by
    have hcard : ∀ x, Multiset.card (P x).roots = d := fun x =>
      IsAlgClosed.card_roots_eq_natDegree.trans (hd x)
    rcases le_or_gt l d with hl | hl
    · refine ((hP (d - l)).const_mul (c⁻¹ * (-1) ^ l)).congr fun x => ?_
      have h1 : (-1 : ℂ) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; simp
      rw [coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree (by rw [hd]; omega), hd,
        hlead, Nat.sub_sub_self hl]
      linear_combination (c⁻¹ * c * (P x).roots.esymm l) * h1 +
        (P x).roots.esymm l * inv_mul_cancel₀ hc
    · refine continuous_const (y := 0).congr fun x => ?_
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ ((hcard x).trans_lt hl)]
      simp
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [powerSum_zero, IsAlgClosed.card_roots_eq_natDegree, hd]
      exact continuous_const
    simp only [powerSum_eq_mul_esymm_sub_sum _ hm]
    refine (continuous_const.mul (he m)).sub (continuous_finsetSum _ fun a ha => ?_)
    obtain ⟨ha, h1, h2⟩ := mem_filter.1 ha
    have ha := mem_antidiagonal.1 ha
    exact (continuous_const.mul (he a.1)).mul (ih a.2 (by omega))

end GromovWitten

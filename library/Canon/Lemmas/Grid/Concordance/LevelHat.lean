/-
Classes of small weights and hat cycles.
-/
import Canon.Lemmas.Grid.Concordance.Endpoints
import Canon.Lemmas.Grid.Concordance.WeightCycle
import Canon.Lemmas.Grid.HatTau

/-!
# Classes of small weights

For small `t` a class of the generator in the region `(t / 2) j + (1 - t / 2) i ≤ s` has `i ≤ 0`,
and its part with `i = 0` is a cycle modulo the variable, of level at most `2 s / t`, that does not
bound.  So the least weight of small `t` is at least `t / 2` times `τ`.

## Main results

* `Grid.Diagram.HasLevelClass.hasHatCycle`.
-/

open Finset MvPolynomial

namespace Grid.Diagram

variable {m : ℕ} {G : Diagram (m + 2)} {μ : Fin (m + 2)}

/-- **A class of small weight gives a hat cycle**, `2 C` being a bound on `|2 A - M|`. -/
theorem HasLevelClass.hasHatCycle (hG : ∀ i j, G.comp i = G.comp j) {t s : ℝ} (ht : 0 < t)
    (ht2 : t ≤ 2) {C : ℕ} (hC : ∀ x, |2 * G.totalAlexander x - G.maslov x| ≤ 2 * (C : ℤ))
    (hs : s + t / 2 * (C + 1) < 1) (h : G.HasLevelClass μ t s) :
    G.HasHatCycle μ ⌊2 * s / t⌋ := by
  classical
  obtain ⟨p, z₀, b, hd₀, hM₀, ht₀, hbM, hw⟩ := h
  set U : MvPolynomial (Fin (m + 2)) (ZMod 2) := MvPolynomial.X μ
  set d := G.differential (ZMod 2) fun _ => 1
  set w := U ^ p • z₀ + d b with hwdef
  have hwM : w ∈ G.maslovPiece (ZMod 2) (-2 * (p : ℤ)) := by
    refine add_mem ?_ ?_
    · convert (X_pow_smul_mem μ p (G.mem_totalLevel_sum_abs z₀) hM₀).2 using 2
      ring
    · convert G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hbM using 2
      ring
  -- all monomials contain the power `p` of the variable
  have hbig : ∀ x, ∀ a ∈ (w x).support, p ≤ a μ := fun x a ha => by
    by_contra hlt
    have h1 := G.mem_maslovPiece_iff.1 hwM x a ha
    have h2 := hw x a ha
    have h3 := abs_le.1 (hC x)
    have hj : -(C : ℝ) ≤ ((G.totalAlexander x - ∑ i, (a i : ℤ) + p : ℤ) : ℝ) := by
      rw [← Int.cast_natCast C, ← Int.cast_neg, Int.cast_le]
      omega
    have hi : (1 : ℝ) ≤ (p : ℝ) - a μ := by
      have : ((a μ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : a μ + 1 ≤ p)
      push_cast at this
      linarith
    have h4 := mul_le_mul_of_nonneg_left hj (by linarith : (0 : ℝ) ≤ t / 2)
    have h5 := mul_le_mul_of_nonneg_left hi (by linarith : (0 : ℝ) ≤ 1 - t / 2)
    linarith
  set w' := divPow μ p w
  have hww : U ^ p • w' = w := Finsupp.ext fun x => MvPolynomial.ext _ _ fun a => by
    rw [Finsupp.smul_apply, smul_eq_mul, X_pow_eq_monomial, coeff_monomial_mul']
    split_ifs with hle
    · rw [coeff_divPow, add_tsub_cancel_of_le hle, one_mul]
    · by_contra hne
      exact hle (Finsupp.single_le_iff.2 (hbig x a (mem_support_iff.2 (Ne.symm hne))))
  have hdd : ∀ v, d (d v) = 0 := G.differential_differential_two
  have hdw' : d w' = 0 := by
    have h0 : U ^ p • d w' = 0 := by
      rw [← map_smul, hww, hwdef, map_add, map_smul, hd₀, smul_zero, zero_add, hdd]
    refine Finsupp.ext fun x => ?_
    have := DFunLike.congr_fun h0 x
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  obtain ⟨v, hv⟩ := G.mem_range_differential_of_X_pow_smul μ p (c := w' - z₀)
    (by rw [map_sub, hdw', hd₀, sub_zero])
    ⟨b, by rw [smul_sub, hww, hwdef, add_sub_cancel_left]⟩
  have htop : G.topCoeff w' = 1 := by
    rw [show w' = z₀ + d v by rw [hv, add_sub_cancel], map_add, ht₀, topCoeff_differential,
      add_zero]
  -- the part without the variable
  set c := divPow μ p w + U • divPow μ (p + 1) w
  refine ⟨c, (G.mem_alexanderFiltration_iff_mem_totalLevel hG).2
    (G.mem_totalLevel_iff.2 fun x a ha => ?_), ⟨d (divPow μ (p + 1) w), by
      rw [map_add, map_smul, hdw', zero_add]⟩, fun e f hef => ?_⟩
  · obtain ⟨h0, h1⟩ := support_part ha
    have h2 := hw x _ h1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, h0, add_zero, Finsupp.single_apply,
      Nat.cast_add, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h2
    rw [Int.le_floor, le_div_iff₀ ht]
    push_cast at h2 ⊢
    linarith
  · have h1 := congrArg G.topCoeff hef
    rw [map_sub, map_add, topCoeff_X_smul, topCoeff_X_smul, topCoeff_differential, sub_zero,
      add_zero] at h1
    exact one_ne_zero (htop.symm.trans h1)

end Grid.Diagram

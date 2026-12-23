import Canon.Lemmas.LaurentPolynomial.FiniteRange
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Canon.Lemmas.FurtherProofs.QDifference.Field
import Canon.Lemmas.FurtherProofs.QDifference.Residue

/-!
# The degree of a `q`-holonomic sequence

A sequence of rational Laurent polynomials is `q`-holonomic if it satisfies a linear recursion whose
coefficients are polynomials in the variable and in its powers `t ^ (2 * n)`.  By a theorem of
Garoufalidis its degree is eventually a quadratic quasi-polynomial.  The proof evaluates the
variable at an element of an algebraically closed complete ultrametric field, where the degree is
read off from the norm.

## Main results

* `FurtherProofs.QDifference.exists_forall_degree_eq_quadratic`: the degree.
* `FurtherProofs.QDifference.exists_forall_degree_invert_eq_quadratic`: the degree in the inverse
  of the variable.
-/

open Filter Topology Finset LaurentPolynomial

namespace FurtherProofs.QDifference

section Evaluation

variable {K : Type*} [NormedField K]

/-- If the nonzero natural numbers have norm one, so have the nonzero rational numbers. -/
theorem norm_ratCast_eq_one [CharZero K] (hQ : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1) {q : ℚ}
    (hq : q ≠ 0) : ‖(q : K)‖ = 1 := by
  have h1 : ∀ m : ℤ, m ≠ 0 → ‖(m : K)‖ = 1 := by
    intro m hm
    obtain h | h := Int.natAbs_eq m
    · rw [h, Int.cast_natCast, hQ _ (Int.natAbs_ne_zero.2 hm)]
    · rw [h, Int.cast_neg, norm_neg, Int.cast_natCast, hQ _ (Int.natAbs_ne_zero.2 hm)]
  rw [Rat.cast_def, norm_div, h1 _ (Rat.num_ne_zero.2 hq), hQ _ q.den_nz, div_one]

/-- The norm of the value of a rational Laurent polynomial at an element of norm greater than one
is determined by the degree. -/
theorem norm_eval₂_eq_zpow [CharZero K] [IsUltrametricDist K]
    (hQ : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1) {u : Kˣ} (hu : 1 < ‖(u : K)‖) {F : ℚ[T;T⁻¹]} {d : ℤ}
    (hF : F.degree = d) : ‖eval₂ (algebraMap ℚ K) u F‖ = ‖(u : K)‖ ^ d := by
  have hmono : StrictMono fun i : ℤ => ‖(u : K)‖ ^ i := zpow_right_strictMono₀ hu
  have h2 : ∀ i ∈ F.coeff.support,
      ‖algebraMap ℚ K (F.coeff i) * ((u ^ i : Kˣ) : K)‖ = ‖(u : K)‖ ^ i := fun i hi => by
    rw [norm_mul, eq_ratCast, norm_ratCast_eq_one hQ (Finsupp.mem_support_iff.1 hi), one_mul,
      Units.val_zpow_eq_zpow_val, norm_zpow]
  have hd : d ∈ F.coeff.support := Finset.mem_of_max hF
  have h3 : Set.Pairwise (F.coeff.support : Set ℤ) fun i j =>
      ‖algebraMap ℚ K (F.coeff i) * ((u ^ i : Kˣ) : K)‖ ≠
        ‖algebraMap ℚ K (F.coeff j) * ((u ^ j : Kˣ) : K)‖ := fun i hi j hj hij => by
    beta_reduce
    rw [h2 i hi, h2 j hj]
    exact hmono.injective.ne hij
  rw [eval₂_eq_sum, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨d, hd⟩ h3]
  refine le_antisymm (Finset.sup'_le _ _ fun i hi => ?_) ?_
  · rw [h2 i hi]
    exact hmono.monotone (Finset.le_max_of_eq hi hF)
  · rw [← h2 d hd]
    exact Finset.le_sup' (fun i => ‖algebraMap ℚ K (F.coeff i) * ((u ^ i : Kˣ) : K)‖) hd

/-- The norm of the value of a rational Laurent polynomial at the inverse of an element of norm less
than one is determined by the degree. -/
theorem norm_eval₂_inv_eq_zpow [CharZero K] [IsUltrametricDist K]
    (hQ : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1) {θ : Kˣ} (hθ : ‖(θ : K)‖ < 1) {F : ℚ[T;T⁻¹]}
    (hF : F ≠ 0) :
    ‖eval₂ (algebraMap ℚ K) θ⁻¹ F‖ = ‖(θ : K)‖ ^ (-(F.degree.unbotD 0)) := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 (fun h => hF (degree_eq_bot_iff.1 h))
  have hu : 1 < ‖((θ⁻¹ : Kˣ) : K)‖ := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 θ.ne_zero)).2 hθ
  rw [norm_eval₂_eq_zpow hQ hu hd.symm, ← hd, WithBot.unbotD_coe, Units.val_inv_eq_inv_val,
    norm_inv, inv_zpow, zpow_neg]

/-- The value at an element is the value of the inverted Laurent polynomial at the inverse. -/
theorem eval₂_inv_invert (u : Kˣ) [CharZero K] (F : ℚ[T;T⁻¹]) :
    eval₂ (algebraMap ℚ K) u⁻¹ (invert F) = eval₂ (algebraMap ℚ K) u F := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, eval₂_C_mul_T, eval₂_C_mul_T, inv_zpow', neg_neg]

end Evaluation

section Germs

variable {K : Type*} [NontriviallyNormedField K] {θ u : Kˣ}

/-- The values of a polynomial at the powers of `θ ^ 2`, or of its inverse, are a sequence of the
ring `germs θ`. -/
theorem eval_mem_germs (hu : u = θ ∨ u = θ⁻¹) (p : Polynomial K) :
    (fun n : ℕ => p.eval ((u : K) ^ (2 * n))) ∈ germs θ := by
  have h1 : (fun n : ℕ => (θ : K) ^ (2 * n)) ∈ germs θ :=
    ⟨id, .id 0, .of_forall fun _ => rfl⟩
  have h2 : (fun n : ℕ => (u : K) ^ (2 * n)) ∈ germs θ := by
    obtain rfl | rfl := hu
    · exact h1
    · refine mem_germs_congr (inv_mem_germs h1) (.of_forall fun n => ?_)
      beta_reduce
      rw [Pi.inv_apply, Units.val_inv_eq_inv_val, inv_pow]
  have h3 : (fun n : ℕ => p.eval ((u : K) ^ (2 * n))) =
      ∑ i ∈ range (p.natDegree + 1),
        (fun _ => p.coeff i) * (fun n : ℕ => (u : K) ^ (2 * n)) ^ i := by
    funext n
    rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
    rfl
  rw [h3]
  exact sum_mem fun i _ => mul_mem ⟨fun _ => p.coeff i, .const _ 0, .of_forall fun _ => rfl⟩
    (pow_mem h2 i)

end Germs

/-- Let `J` be a sequence of rational Laurent polynomials with a nonzero recurrence ideal, and let
`o F` be the exponent of `‖θ‖` in the norm of the value of `F` at `θ`, or at its inverse.  On every
residue class modulo some `N`, the sequence is eventually zero, or eventually nonzero with `o (J n)`
a quadratic polynomial. -/
theorem exists_forall_quadratic_of_recurrenceIdeal_ne_bot {K : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
    (hQ : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1)
    (hres : ∀ α : K, ‖α‖ ≤ 1 → ∃ γ, IsAlgebraic ℚ γ ∧ ‖α - γ‖ < 1) {θ u : Kˣ}
    (hθ : ‖(θ : K)‖ < 1) (hu : u = θ ∨ u = θ⁻¹) {o : ℚ[T;T⁻¹] → ℤ}
    (ho : ∀ F, F ≠ 0 → ‖eval₂ (algebraMap ℚ K) u F‖ = ‖(θ : K)‖ ^ o F) {t : ℚ[T;T⁻¹]ˣ}
    (ht : (t : ℚ[T;T⁻¹]) = T 1) {J : ℤ → ℚ[T;T⁻¹]} (hJ : QHolonomic.recurrenceIdeal t J ≠ ⊥) :
    ∃ N, 0 < N ∧ ∀ r, (∀ᶠ m in atTop, J (r + N * m : ℕ) = 0) ∨
      ∃ A B C : ℚ, ∀ᶠ m in atTop,
        J (r + N * m : ℕ) ≠ 0 ∧ (o (J (r + N * m : ℕ)) : ℚ) = A * m ^ 2 + B * m + C := by
  set φ := eval₂ (algebraMap ℚ K) u with hφ
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
    by_contra h
    have h1 := ho F h
    rw [hF, norm_zero] at h1
    exact zpow_ne_zero _ (norm_ne_zero_iff.2 θ.ne_zero) h1.symm
  obtain ⟨α, hα⟩ := (QHolonomic.exists_isRecurrencePolynomial_laurent_iff_ne_bot t J).2 hJ
  obtain ⟨s, hs, hmem⟩ := hα.exists_polyOp_C_mul_mem
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hα.constantCoeff_ne_zero (Polynomial.coeff_zero 0)
  set β := Polynomial.C s * α with hβ
  have hβ0 : β ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.2 hs) hα0
  have htu : ∀ k : ℤ, φ ((t ^ k : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = ((u ^ k : Kˣ) : K) := fun k => by
    have h1 : Units.map φ.toMonoidHom t = u := by
      ext
      rw [Units.coe_map]
      change φ (t : ℚ[T;T⁻¹]) = u
      rw [ht, hφ, eval₂_T, zpow_one]
    rw [← h1, ← map_zpow]
    rfl
  have hcoeff : ∀ j n : ℕ, φ ((β.coeff j).eval ((t ^ (2 * (n : ℤ)) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹])) =
      ((β.coeff j).map φ).eval ((u : K) ^ (2 * n)) := fun j n => by
    rw [← Polynomial.eval₂_at_apply, htu, Polynomial.eval_map, ← Units.val_pow_eq_pow_val]
    congr 2
  have hrec : ∀ n : ℕ, ∑ i ∈ range (β.natDegree + 1),
      ((β.coeff i).map φ).eval ((u : K) ^ (2 * n)) * φ (J (n + i : ℕ)) = 0 := fun n => by
    have h1 := congrArg φ (congrFun ((QHolonomic.mem_recurrenceIdeal t J _).1 hmem) n)
    rw [QHolonomic.torusAction_polyOp_range t β J n _ (Nat.lt_succ_self _), map_sum, Pi.zero_apply,
      map_zero] at h1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
    rw [map_mul, hcoeff, Nat.cast_add]
  have hlead : ¬ ∀ᶠ n : ℕ in atTop,
      ((β.coeff β.natDegree).map φ).eval ((u : K) ^ (2 * n)) = 0 := by
    intro h
    have h1 : (β.coeff β.natDegree).map φ ≠ 0 :=
      (Polynomial.map_ne_zero_iff hinj).2 (Polynomial.leadingCoeff_ne_zero.2 hβ0)
    have h2 : Function.Injective fun n : ℕ => (u : K) ^ (2 * n) := by
      have h3 : Function.Injective fun n : ℕ => (θ : K) ^ (2 * n) := fun m n h => by
        have h4 := congrArg norm h
        simp only [norm_pow] at h4
        exact Nat.eq_of_mul_eq_mul_left two_pos
          (pow_right_injective₀ (norm_pos_iff.2 θ.ne_zero) hθ.ne h4)
      obtain rfl | rfl := hu
      · exact h3
      · intro m n h
        simp only [Units.val_inv_eq_inv_val, inv_pow] at h
        exact h3 (inv_injective h)
    obtain ⟨k, hk⟩ := eventually_atTop.1 h
    refine (Polynomial.finite_setOfPred_isRoot h1).not_infinite ?_
    refine ((Set.Ici_infinite k).image h2.injOn).mono ?_
    rintro - ⟨n, hn, rfl⟩
    exact hk n hn
  obtain ⟨N, hN, h⟩ := exists_forall_quadratic hQ hres hθ (d := β.natDegree)
    (a := fun i n => ((β.coeff i).map φ).eval ((u : K) ^ (2 * n)))
    (fun i _ => eval_mem_germs hu _) hlead (f := fun n => φ (J n)) (.of_forall hrec)
    (o := fun n => o (J n)) fun n hn => ho _ (fun h0 => hn (by rw [h0, map_zero]))
  refine ⟨N, hN, fun r => (h r).imp (fun h1 => ?_) ?_⟩
  · exact h1.mono fun m hm => hinj (hm.trans (map_zero φ).symm)
  · rintro ⟨A, B, C, h1⟩
    exact ⟨A, B, C, h1.mono fun m hm => ⟨fun h0 => hm.1 (by rw [h0, map_zero]), hm.2⟩⟩

section Theorems

variable {t : ℚ[T;T⁻¹]ˣ} {J : ℤ → ℚ[T;T⁻¹]}

/-- **The degree of a `q`-holonomic sequence.**  Let `J` be a sequence of rational Laurent
polynomials with a nonzero recurrence ideal.  There is an `N` such that, on every residue class
modulo `N`, the sequence is eventually zero, or eventually nonzero with a degree that is a quadratic
polynomial. -/
theorem exists_forall_degree_eq_quadratic (ht : (t : ℚ[T;T⁻¹]) = T 1)
    (hJ : QHolonomic.recurrenceIdeal t J ≠ ⊥) :
    ∃ N, 0 < N ∧ ∀ r, (∀ᶠ m in atTop, J (r + N * m : ℕ) = 0) ∨
      ∃ A B C : ℚ, ∀ᶠ m in atTop, J (r + N * m : ℕ) ≠ 0 ∧
        (((J (r + N * m : ℕ)).degree.unbotD 0 : ℤ) : ℚ) = A * m ^ 2 + B * m + C := by
  obtain ⟨K, i1, i2, i3, i4, i5, θ, hQ, hres, hθ⟩ := exists_field
  obtain ⟨N, hN, h⟩ := exists_forall_quadratic_of_recurrenceIdeal_ne_bot hQ hres hθ (.inr rfl)
    (fun F hF => norm_eval₂_inv_eq_zpow hQ hθ hF) ht hJ
  refine ⟨N, hN, fun r => (h r).imp_right ?_⟩
  rintro ⟨A, B, C, h1⟩
  refine ⟨-A, -B, -C, h1.mono fun m hm => ⟨hm.1, ?_⟩⟩
  have h2 := hm.2
  rw [Int.cast_neg] at h2
  linear_combination -h2

/-- **The lowest exponent of a `q`-holonomic sequence.**  The same for the degree in the inverse of
the variable. -/
theorem exists_forall_degree_invert_eq_quadratic (ht : (t : ℚ[T;T⁻¹]) = T 1)
    (hJ : QHolonomic.recurrenceIdeal t J ≠ ⊥) :
    ∃ N, 0 < N ∧ ∀ r, (∀ᶠ m in atTop, J (r + N * m : ℕ) = 0) ∨
      ∃ A B C : ℚ, ∀ᶠ m in atTop, J (r + N * m : ℕ) ≠ 0 ∧
        (((invert (J (r + N * m : ℕ))).degree.unbotD 0 : ℤ) : ℚ) = A * m ^ 2 + B * m + C := by
  obtain ⟨K, i1, i2, i3, i4, i5, θ, hQ, hres, hθ⟩ := exists_field
  obtain ⟨N, hN, h⟩ := exists_forall_quadratic_of_recurrenceIdeal_ne_bot hQ hres hθ (.inl rfl)
    (fun F hF => (congrArg norm (eval₂_inv_invert θ F).symm).trans
      (norm_eval₂_inv_eq_zpow hQ hθ ((map_ne_zero_iff _ invert.injective).2 hF))) ht hJ
  refine ⟨N, hN, fun r => (h r).imp_right ?_⟩
  rintro ⟨A, B, C, h1⟩
  refine ⟨-A, -B, -C, h1.mono fun m hm => ⟨hm.1, ?_⟩⟩
  have h2 := hm.2
  rw [Int.cast_neg] at h2
  linear_combination -h2

end Theorems

end FurtherProofs.QDifference

/-
Sums of two commuting operators with the largest possible eigenvalue.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Growth

/-!
# The largest eigenvalue of a sum

If the numbers of insertions of `m x + y` grow as fast as the bounds for the eigenvalues of `x` and
of `y` allow, then the largest eigenvalues of `x` contribute.

## Main results

* `FurtherProofs.PropertyP.exists_top`
-/

open Filter Finset Asymptotics MvPolynomial

noncomputable section

namespace FurtherProofs.PropertyP

variable {S T : Finset ℂ} {φ : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ}
  (h0 : ∀ p, φ ((∏ l ∈ S, (X 0 - C l)) * p) = 0) (h1 : ∀ p, φ ((∏ l ∈ T, (X 1 - C l)) * p) = 0)

include h0 h1

/-- A linear form on polynomials in two operators, as a sum over pairs of eigenvalues. -/
theorem map_eq_sum_sum (hS : S.Nonempty) (hT : T.Nonempty) (p : MvPolynomial (Fin 2) ℂ) :
    φ p = ∑ l ∈ S, ∑ m ∈ T, eval ![l, m] p *
      φ (Polynomial.aeval (X 0) (Lagrange.basis S id l) *
        Polynomial.aeval (X 1) (Lagrange.basis T id m)) := by
  have hb : ∀ (U : Finset ℂ) (i : Fin 2) (l : ℂ) (x : Fin 2 → ℂ), eval x
      (Polynomial.aeval (X i) (Lagrange.basis U id l)) = (Lagrange.basis U id l).eval (x i) :=
    fun U i l x => by
      have h := Polynomial.aeval_algHom_apply (aeval x : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) (X i)
        (Lagrange.basis U id l)
      rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h
      exact h.symm
  have key := map_eq_of_eval_eq (S := ![S, T]) (Fin.forall_fin_two.2 ⟨hS, hT⟩) φ
    (Fin.forall_fin_two.2 ⟨h0, h1⟩) (p := p) (q := ∑ l ∈ S, ∑ m ∈ T, C (eval ![l, m] p) *
      (Polynomial.aeval (X 0) (Lagrange.basis S id l) *
        Polynomial.aeval (X 1) (Lagrange.basis T id m))) fun x hx => by
    have hx0 : x 0 ∈ S := hx 0
    have hx1 : x 1 ∈ T := hx 1
    have e : ∀ (U : Finset ℂ) (y l : ℂ), y ∈ U → l ∈ U →
        (Lagrange.basis U id l).eval y = if l = y then 1 else 0 := fun U y l hy hl => by
      split_ifs with h
      · subst h
        exact Lagrange.eval_basis_self (v := (id : ℂ → ℂ)) Function.injective_id.injOn hl
      · exact Lagrange.eval_basis_of_ne (v := (id : ℂ → ℂ)) h hy
    simp only [map_sum, map_mul, eval_C, hb]
    rw [Finset.sum_eq_single (x 0), Finset.sum_eq_single (x 1)]
    · rw [e S _ _ hx0 hx0, e T _ _ hx1 hx1, if_pos rfl, if_pos rfl, mul_one, mul_one]
      congr 1
      congr 1
      ext i
      fin_cases i <;> rfl
    · intro m hm hm1
      rw [e T _ _ hx1 hm, if_neg hm1, mul_zero, mul_zero]
    · exact fun h => absurd hx1 h
    · intro l hl hl0
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [e S _ _ hx0 hl, if_neg hl0, zero_mul, mul_zero]
    · exact fun h => absurd hx0 h
  rw [key, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [C_mul', map_smul, smul_eq_mul]

/-- **The largest eigenvalue of a sum.** -/
theorem exists_top {r s : ℝ} {m : ℕ} (hm : 0 < m) (hr : 0 < r) (hs : 0 ≤ s) (hS : ∀ l ∈ S, ‖l‖ ≤ r)
    (hT : ∀ l ∈ T, ‖l‖ ≤ s)
    (h : HasGrowth (m * r + s) fun n => φ (((m : MvPolynomial (Fin 2) ℂ) * X 0 + X 1) ^ n)) :
    ∃ l ∈ S, ‖l‖ = r ∧ ∃ j, φ (Polynomial.aeval (X 0) (Lagrange.basis S id l) * X 1 ^ j) ≠ 0 := by
  have hpos : 0 < m * r + s := add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.2 hm) hr) hs
  have hne : φ ≠ 0 := by
    rintro rfl
    refine h 0 le_rfl hpos ?_
    simpa using isBigO_zero _ _
  have hSne : S.Nonempty := by
    by_contra hS0
    rw [not_nonempty_iff_eq_empty] at hS0
    exact hne (LinearMap.ext fun p => by simpa [hS0] using h0 p)
  have hTne : T.Nonempty := by
    by_contra hT0
    rw [not_nonempty_iff_eq_empty] at hT0
    exact hne (LinearMap.ext fun p => by simpa [hT0] using h1 p)
  -- the sum as one operator
  let w : MvPolynomial (Fin 2) ℂ := (m : MvPolynomial (Fin 2) ℂ) * X 0 + X 1
  let ψ : Polynomial ℂ →ₗ[ℂ] ℂ := φ ∘ₗ (Polynomial.aeval w).toLinearMap
  let U : Finset ℂ := (S ×ˢ T).image fun l => m * l.1 + l.2
  have hmem : ∀ l ∈ S, ∀ k ∈ T, m * l + k ∈ U := fun l hl k hk =>
    mem_image.2 ⟨(l, k), mem_product.2 ⟨hl, hk⟩, rfl⟩
  have hw : ∀ (p : Polynomial ℂ) (l k : ℂ),
      eval ![l, k] (Polynomial.aeval w p) = p.eval (m * l + k) := fun p l k => by
    have h := Polynomial.aeval_algHom_apply (aeval ![l, k] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) w p
    have h' : (aeval ![l, k] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) w = m * l + k := by
      simp [w]
    rw [h', Polynomial.coe_aeval_eq_eval] at h
    exact h.symm
  have hψ : ∀ p, ψ p = ∑ l ∈ S, ∑ k ∈ T, p.eval (m * l + k) *
      φ (Polynomial.aeval (X 0) (Lagrange.basis S id l) *
        Polynomial.aeval (X 1) (Lagrange.basis T id k)) := fun p => by
    refine (map_eq_sum_sum h0 h1 hSne hTne (Polynomial.aeval w p)).trans ?_
    simp only [hw]
  have hU : ∀ p, ψ ((∏ l ∈ U, (Polynomial.X - Polynomial.C l)) * p) = 0 := fun p => by
    rw [hψ]
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero (hmem l hl k hk) (by simp),
      zero_mul, zero_mul]
  have hg : HasGrowth (m * r + s) fun n => ψ (Polynomial.X ^ n) := by
    simpa [ψ, w] using h
  obtain ⟨u, -, hur, hu⟩ := (hasGrowth_iff ψ hU hpos).1 hg
  rw [hψ] at hu
  obtain ⟨l, hl, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨k, hk, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hlk : u = m * l + k := by
    by_contra hne
    refine left_ne_zero_of_mul hu ?_
    exact Lagrange.eval_basis_of_ne (v := (id : ℂ → ℂ)) hne (hmem l hl k hk)
  refine ⟨l, hl, (hS l hl).antisymm ?_, ?_⟩
  · have h2 : m * r + s ≤ m * ‖l‖ + s := by
      refine hur.trans (hlk ▸ (norm_add_le _ _).trans ?_)
      rw [norm_mul, Complex.norm_natCast]
      exact add_le_add_right (hT k hk) _
    exact le_of_mul_le_mul_left (le_of_add_le_add_right h2) (Nat.cast_pos.2 hm)
  · by_contra! h3
    refine right_ne_zero_of_mul hu ?_
    rw [Polynomial.aeval_eq_sum_range (p := Lagrange.basis T id k), Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mul_smul_comm, map_smul, h3, smul_zero]

end FurtherProofs.PropertyP

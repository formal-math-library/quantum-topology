/-
The number `Γ` of a Laurent polynomial read from a quotient of exponential sums.
-/
import Canon.Casson.Walker
import Canon.Lemmas.Lescop.Series

/-!
# The second-order expansion of a Laurent polynomial

Along a line `t ↦ t u` an exponential sum `p` has the expansion `∑ t ^ k p_k(u)`, with `p_k` the
component of degree `k`.  If `p [e] = c exp (t s) Δ(exp t) [a₀] ⋯ [aₙ]`, where `[a]` is the bracket
`2 sinh (t a / 2)` and `e` is one on `u`, then `p` starts in degree `n` and its next two
coefficients give `Γ(Δ)`.

Route: multiply the expansions of the brackets, `a t + a³ t³ / 24 + ⋯`.

## Main results

* `Lescop.gamma_eq_of_mul_bracket`
-/

noncomputable section

namespace Lescop

open MvPolynomial AddMonoidAlgebra

variable {ι : Type*} [Fintype ι]

/-- The second component above the order of `p` in a product with a bracket. -/
theorem component_add_two_bracket_mul (v : ι → ℚ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) {d : ℕ}
    (hp : ∀ j < d, component j p = 0) :
    component (d + 2) (bracket v * p) = linForm v * component (d + 1) p := by
  rw [component_mul, show d + 2 + 1 = 3 + d by omega, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    component_zero_bracket, component_one_bracket, component_two_bracket,
    Finset.sum_eq_zero fun j hj => by
      rw [hp _ (by have := Finset.mem_range.mp hj; omega), mul_zero]]
  rw [show d + 2 - 1 = d + 1 by omega]
  ring

/-- The value of a component on a vector, as a sum over the exponents. -/
theorem eval_component (u : ι → ℚ) (d : ℕ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    eval u (component d p) =
      p.coeff.sum fun v c => (c : ℚ) * (∑ i, v i * u i) ^ d / (d.factorial : ℚ) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [component_zero_right]
  | add p q hp hq =>
    rw [component_add, map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;>
      simp [add_mul, add_div]
  | single v c =>
    rw [component_single, coeff_single, Finsupp.sum_single_index (by simp)]
    simp [linForm, div_mul_eq_mul_div]

/-- The value of a component of `c exp (s) Δ(exp e)` on a vector on which `e` is one. -/
theorem eval_component_single_mul_mapDomain (u : ι → ℚ) {e : ι → ℚ} (he : ∑ i, e i * u i = 1)
    (s : ι → ℚ) (c : ℤ) (Δ : AddMonoidAlgebra ℤ ℤ) (d : ℕ) :
    eval u (component d (single s c * AddMonoidAlgebra.mapDomain (fun t : ℤ => (t : ℚ) • e) Δ)) =
      Δ.coeff.sum fun t x => (c : ℚ) * x * (∑ i, s i * u i + t) ^ d / (d.factorial : ℚ) := by
  induction Δ using AddMonoidAlgebra.induction_linear with
  | zero => simp [component_zero_right]
  | add p q hp hq =>
    rw [AddMonoidAlgebra.mapDomain_add, mul_add, component_add, map_add, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp [mul_add, add_mul, add_div]
  | single t x =>
    rw [AddMonoidAlgebra.mapDomain_single, single_mul_single, eval_component, coeff_single,
      coeff_single, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, he]

/-- The components of a product of brackets with `q` in the three lowest degrees. -/
theorem component_prod_bracket_mul {n : ℕ} (a : Fin n → ι → ℚ)
    (q : AddMonoidAlgebra ℤ (ι → ℚ)) :
    (∀ j < n, component j ((∏ i, bracket (a i)) * q) = 0) ∧
      component n ((∏ i, bracket (a i)) * q) = (∏ i, linForm (a i)) * component 0 q ∧
      component (n + 1) ((∏ i, bracket (a i)) * q) = (∏ i, linForm (a i)) * component 1 q ∧
      component (n + 2) ((∏ i, bracket (a i)) * q) = (∏ i, linForm (a i)) *
        (component 2 q + C (1 / 24) * (∑ i, linForm (a i) ^ 2) * component 0 q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih fun i => a i.succ
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]
    refine ⟨fun j hj => component_bracket_mul_eq_zero _ _ h0 (by omega), ?_, ?_, ?_⟩
    · rw [component_succ_bracket_mul _ _ h0, h1]
    · rw [component_add_two_bracket_mul _ _ h0, h2]
    · rw [component_add_three_bracket_mul _ _ h0, h3, h1]
      ring

/-- **The number `Γ` from a quotient of exponential sums.**  Let `p [e] = c exp (s) Δ [a₀] ⋯ [aₙ]`
with `e` one on `u`, and let the component of degree `n` of `p` not vanish on `u`.  With the next
two components it gives `Γ(Δ)`. -/
theorem gamma_eq_of_mul_bracket {n : ℕ} (u : ι → ℚ) {e s : ι → ℚ} (he : ∑ i, e i * u i = 1)
    {a : Fin (n + 1) → ι → ℚ} {c : ℤ} {Δ : AddMonoidAlgebra ℤ ℤ}
    {p : AddMonoidAlgebra ℤ (ι → ℚ)} (hpn : eval u (component n p) ≠ 0)
    (h : p * bracket e = single s c *
      AddMonoidAlgebra.mapDomain (fun t : ℤ => (t : ℚ) • e) Δ * ∏ j, bracket (a j)) :
    Casson.IsWalkerInvariant.gamma Δ = 2 * eval u (component (n + 2) p) / eval u (component n p) +
        1 / 12 - (∑ j, (∑ i, a j i * u i) ^ 2) / 12 -
          (eval u (component (n + 1) p) / eval u (component n p)) ^ 2 := by
  have hl : ∀ v, eval u (linForm v) = ∑ i, v i * u i := fun v => by simp [linForm]
  set q := single s c * AddMonoidAlgebra.mapDomain (fun t : ℤ => (t : ℚ) • e) Δ with hq
  -- the expansion of the right-hand side
  have hle : linForm e ≠ 0 := fun h0 => by simpa [hl, he] using congrArg (eval u) h0
  obtain ⟨hR0, hR1, hR2, hR3⟩ := component_prod_bracket_mul a q
  rw [mul_comm (∏ j, bracket (a j)) q, ← h, mul_comm p] at hR0 hR1 hR2 hR3
  have hp : ∀ j < n, component j p = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h0 := hR0 (j + 1) (by omega)
      rw [component_succ_bracket_mul e p fun i hi => ih i hi (hi.trans hj)] at h0
      exact (mul_eq_zero.1 h0).resolve_left hle
  rw [component_succ_bracket_mul e p hp] at hR1
  rw [component_add_two_bracket_mul e p hp] at hR2
  rw [component_add_three_bracket_mul e p hp] at hR3
  have E1 := congrArg (eval u) hR1
  have E2 := congrArg (eval u) hR2
  have E3 := congrArg (eval u) hR3
  simp only [map_mul, map_add, map_pow, map_prod, map_sum, eval_C, hl, he] at E1 E2 E3
  -- the expansion of `c exp (s) Δ`
  set σ := ∑ i, s i * u i
  set S₀ := Δ.coeff.sum fun _ x => (x : ℚ)
  set S₁ := Δ.coeff.sum fun t x => (x : ℚ) * (t : ℚ)
  set S₂ := Δ.coeff.sum fun t x => (x : ℚ) * (t : ℚ) ^ 2
  have hmom : ∀ d : ℕ, eval u (component d q) =
      Δ.coeff.sum fun t x => (c : ℚ) * x * (σ + t) ^ d / (d.factorial : ℚ) := fun d =>
    eval_component_single_mul_mapDomain u he s c Δ d
  have hq0 : eval u (component 0 q) = c * S₀ := by
    rw [hmom]
    simp [S₀, Finsupp.mul_sum]
  have hq1 : eval u (component 1 q) = c * (σ * S₀ + S₁) := by
    rw [hmom]
    simp only [S₀, S₁, Finsupp.sum, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [pow_one, Nat.factorial_one, Nat.cast_one]
    ring
  have hq2 : eval u (component 2 q) = c * (σ ^ 2 * S₀ + 2 * σ * S₁ + S₂) / 2 := by
    rw [hmom]
    simp only [S₀, S₁, S₂, Finsupp.sum, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    ring
  rw [hq0] at E1 E3
  rw [hq1] at E2
  rw [hq2] at E3
  set A := ∏ j, ∑ i, a j i * u i
  have hP0 : eval u (component n p) = A * (c * S₀) := by simpa using E1
  obtain ⟨hA, hc', hS₀⟩ : A ≠ 0 ∧ (c : ℚ) ≠ 0 ∧ S₀ ≠ 0 := by
    rw [hP0] at hpn
    simpa [not_or] using hpn
  have hP1 : eval u (component (n + 1) p) = A * (c * (σ * S₀ + S₁)) := by simpa using E2
  have hP2 : eval u (component (n + 2) p) = A * (c * (σ ^ 2 * S₀ + 2 * σ * S₁ + S₂) / 2 +
      1 / 24 * (∑ j, (∑ i, a j i * u i) ^ 2) * (c * S₀)) - 1 / 24 * (A * (c * S₀)) := by
    rw [← hP0, eq_sub_iff_add_eq]
    simpa using E3
  rw [hP0, hP1, hP2, Casson.IsWalkerInvariant.gamma]
  change S₂ / S₀ - (S₁ / S₀) ^ 2 = _
  field_simp
  ring

end Lescop

end

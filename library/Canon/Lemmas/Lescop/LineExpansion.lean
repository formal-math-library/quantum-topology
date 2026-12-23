/-
Exponential sums read along a line, and the number `Γ`.
-/
import Canon.Lemmas.Lescop.Components
import Canon.Lemmas.Lescop.GammaExpansion

/-!
# Exponential sums along a line

Read along the line `t ↦ t u`, a sum in several variables is a sum in one, with the values on `u`
of the components as components.  An identity of such sums with a Laurent polynomial `Δ` times
brackets gives `Γ(Δ)`.

## Main definitions

* `Lescop.lineExponent u`: the exponent along the line.

## Main results

* `Lescop.gamma_eq_of_line`.
-/

noncomputable section

namespace Lescop

open MvPolynomial AddMonoidAlgebra

variable {ι : Type*} [Fintype ι]

/-- The exponent `v · u` along the line of `u`. -/
def lineExponent (u : ι → ℚ) : (ι → ℚ) →+ (Fin 1 → ℚ) :=
  AddMonoidHom.mk' (fun v _ => ∑ i, v i * u i) fun v w =>
    funext fun _ => by simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem lineExponent_apply (u v : ι → ℚ) (j : Fin 1) : lineExponent u v j = ∑ i, v i * u i :=
  rfl

/-- The components along a line are the values of the components on its direction. -/
theorem eval_component_lineExponent (u : ι → ℚ) (d : ℕ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    eval 1 (component d (mapDomain (lineExponent u) p)) = eval u (component d p) := by
  rw [eval_component, eval_component, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun v a b => by push_cast; ring]
  simp

/-- The value of a component on a multiple of a vector. -/
theorem eval_smul_component (r : ℚ) (u : ι → ℚ) (d : ℕ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    eval (r • u) (component d p) = r ^ d * eval u (component d p) := by
  rw [eval_component, eval_component, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, mul_pow]
  ring

/-- A symmetric sum has no component of degree one. -/
theorem eval_component_one_eq_zero (u : ι → ℚ) {p : AddMonoidAlgebra ℤ (ι → ℚ)}
    (hp : mapDomain (fun v => -v) p = p) : eval u (component 1 p) = 0 := by
  have h : eval u (component 1 p) = -eval u (component 1 p) := by
    conv_lhs => rw [← hp]
    rw [eval_component, eval_component, AddMonoidAlgebra.mapDomain,
      AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index (by simp) fun v a b => by push_cast; ring, Finsupp.sum,
      Finsupp.sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp [Finset.sum_neg_distrib]
  linarith

/-- **`Γ` from a line.**  Let `p` times `[1]` along the line of `r u` be `c exp (s) Δ [a₀] ⋯ [aₘ]`,
let the component of degree `m` of `p` not vanish on `u` and let the next one vanish there.  Then
`Γ(Δ)` is read from the components of degree `m` and `m + 2`. -/
theorem gamma_eq_of_line {m : ℕ} {p : AddMonoidAlgebra ℤ (ι → ℚ)} (u : ι → ℚ) {r : ℚ}
    (hr : r ≠ 0) {s : Fin 1 → ℚ} {c : ℤ} {Δ : AddMonoidAlgebra ℤ ℤ} {a : Fin (m + 1) → ℚ}
    (h : mapDomain (lineExponent (r • u)) p * bracket (fun _ => 1) =
      single s c * mapDomain (fun t : ℤ => (t : ℚ) • fun _ => (1 : ℚ)) Δ *
        ∏ j, bracket (fun _ => a j))
    (hlow : eval u (component m p) ≠ 0) (hmid : eval u (component (m + 1) p) = 0) :
    Casson.IsWalkerInvariant.gamma Δ =
      2 * r ^ 2 * eval u (component (m + 2) p) / eval u (component m p) + 1 / 12 -
        (∑ j, a j ^ 2) / 12 := by
  have h' := gamma_eq_of_mul_bracket (1 : Fin 1 → ℚ) (by simp)
    (by rw [eval_component_lineExponent, eval_smul_component]
        exact mul_ne_zero (pow_ne_zero _ hr) hlow) h
  simp only [eval_component_lineExponent, eval_smul_component, hmid, Fintype.sum_unique,
    Pi.one_apply, mul_one, mul_zero, zero_div] at h'
  rw [h', pow_add, show 2 * (r ^ m * r ^ 2 * eval u (component (m + 2) p)) =
      r ^ m * (2 * r ^ 2 * eval u (component (m + 2) p)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero m hr)]
  ring

end Lescop

end

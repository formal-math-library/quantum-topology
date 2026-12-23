import Canon.Lemmas.Cluster.Scattering.LineSum
import Canon.Lemmas.Cluster.Scattering.TruncSeries

/-!
# The recursive sum over broken lines and quantum theta functions

The recursion on the last bend, `Cluster.ScatteringDiagram.lineSum`, gives the coefficients of the
official quantum theta function `Cluster.ScatteringDiagram.quantumTheta`, for all exponents and all
end points that lie on no rational hyperplane, when different degrees have different exponents.

## Main results

* `Published2.Links.Scattering.quantumTheta_ne_lineSum`: the condition on the degrees matters.
* `Published2.Links.Scattering.quantumTheta_eq_lineSum`: the coefficients that can occur.
* `Published2.Links.Scattering.quantumTheta_eq_extend`: the whole theta function.
-/

namespace Published2.Links.Scattering

open Cluster Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
  {𝔇 : ScatteringDiagram B k} {q : kˣ}

/-- The monomial `1` does not bend. -/
theorem bendCoeff_zero (x : ι → ℝ) (n : ex →₀ ℕ) {j : ℕ} (hj : 0 < j) :
    𝔇.bendCoeff q x n 0 j = 0 := by
  simp [bendCoeff, wallHeight_zero_right, wallFactor, PowerSeries.coeff_one, hj.ne']

variable [DecidableEq ι]

/-- For the exponent `0` the recursion gives the coefficients of the constant `1`. -/
theorem lineSum_zero (y : ι → ℝ) (ν : ex →₀ ℕ) :
    𝔇.lineSum q 0 y ν = if ν = 0 then 1 else 0 := by
  induction hd : ν.degree using Nat.strong_induction_on generalizing ν y with
  | _ d ih =>
    rw [lineSum, add_eq_left]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h
    · rw [ih _ (hd ▸ degree_sub_lt_of_mem_bendDegrees p.2) _ _ rfl]
      split_ifs with h0
      · rw [h0, wallExponent_zero, add_zero, bendCoeff_zero _ _ (mem_bendDegrees.1 p.2).1, mul_zero]
      · rw [zero_mul]
    · rfl

/-- Different degrees need different exponents: if some degree `ν ≠ 0` has the exponent `0`, the
recursion does not give the coefficient `1` of the constant function. -/
theorem quantumTheta_ne_lineSum [Nontrivial k] (Q : ι → ℝ) {ν : ex →₀ ℕ} (hν : ν ≠ 0)
    (h : wallExponent B ν = 0) : 𝔇.quantumTheta q Q 0 (wallExponent B ν) ≠ 𝔇.lineSum q 0 Q ν := by
  rw [lineSum_zero, if_neg hν, quantumTheta, if_pos rfl, if_pos h]
  exact one_ne_zero

variable (𝔇 q) (hinj : Function.Injective (wallExponent B)) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
  (m₀ : ι → ℤ)

include hinj hQ

/-- The sum `lineSum` over the broken lines, by recursion on the last bend, is the coefficient of
`z ^ (m₀ + p*(ν))` in the official quantum theta function of `m₀`, for every exponent `m₀` and every
end point `Q` on no rational hyperplane, when the map `p*` from degrees to exponents is
injective. -/
theorem quantumTheta_eq_lineSum (ν : ex →₀ ℕ) :
    𝔇.quantumTheta q Q m₀ (m₀ + wallExponent B ν) = 𝔇.lineSum q m₀ Q ν := by
  by_cases hm : m₀ = 0
  · subst hm
    have h : wallExponent B ν = 0 ↔ ν = 0 := by rw [← wallExponent_zero B, hinj.eq_iff]
    rw [lineSum_zero, quantumTheta, if_pos rfl, zero_add]
    simp only [h]
  · exact Cluster.ScatteringDiagram.quantumTheta_eq_lineSum hinj hQ hm ν

/-- The official quantum theta function of `m₀` is the function that `lineSum` defines: its value is
`lineSum` of `ν` at the exponents `m₀ + p*(ν)` and zero elsewhere. -/
theorem quantumTheta_eq_extend :
    𝔇.quantumTheta q Q m₀ =
      Function.extend (fun ν => m₀ + wallExponent B ν) (𝔇.lineSum q m₀ Q) 0 := by
  have hinj' : Function.Injective fun ν : ex →₀ ℕ => m₀ + wallExponent B ν :=
    (add_right_injective m₀).comp hinj
  funext a
  by_cases ha : ∃ ν : ex →₀ ℕ, m₀ + wallExponent B ν = a
  · obtain ⟨ν, rfl⟩ := ha
    rw [hinj'.extend_apply, quantumTheta_eq_lineSum 𝔇 q hinj hQ]
  · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply]
    by_cases hm : m₀ = 0
    · subst hm
      rw [quantumTheta, if_pos rfl, if_neg]
      rintro rfl
      exact ha ⟨0, by rw [wallExponent_zero, add_zero]⟩
    · exact quantumTheta_eq_zero hm fun ν h => ha ⟨ν, h.symm⟩

end Published2.Links.Scattering

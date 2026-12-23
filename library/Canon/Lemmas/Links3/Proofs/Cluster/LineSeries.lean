import Canon.Lemmas.Cluster.Scattering.ThetaProduct

/-!
# The series of sums over broken lines and the quantum theta function

`Cluster.ScatteringDiagram.lineSeries q m Q` collects, degree by degree, the sums over the broken
lines for `m` that end at `Q`, computed by recursion on the last bend. For an end point on no
rational hyperplane and an injective matrix `p*`, its coefficient at a degree `ν` is the coefficient
of the official quantum theta function at the exponent `m + p*(ν)`, and the theta function has no
other coefficients. This holds for every exponent `m`, the exponent `0` included.

## Main results

* `Published3.Links.LineSeries.coeff_lineSeries_eq_quantumTheta`
* `Published3.Links.LineSeries.quantumTheta_eq_extend`
-/

namespace Published3.Links.LineSeries

open Cluster ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*}
  [CommRing k] (𝔇 : ScatteringDiagram B k) (q : kˣ)

omit [DecidableEq ι] in
/-- The monomial `1` does not bend. -/
theorem bendCoeff_zero (x : ι → ℝ) (n : ex →₀ ℕ) {j : ℕ} (hj : 0 < j) :
    𝔇.bendCoeff q x n 0 j = 0 := by
  have h : wallHeight n (0 : ι → ℤ) = 0 := by simp [wallHeight]
  have hone : (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)),
      wallFactor q W.series (wallHeight n (0 : ι → ℤ))) = 1 :=
    finprod_eq_one_of_forall_eq_one fun W => by
      classical
      rw [finprod_eq_if, h]
      simp [wallFactor]
  rw [bendCoeff, hone, PowerSeries.coeff_one, if_neg hj.ne', mul_zero]

/-- The only line for the exponent `0` is the constant one. -/
theorem lineSum_zero (Q : ι → ℝ) (ν : ex →₀ ℕ) :
    𝔇.lineSum q 0 Q ν = if ν = 0 then 1 else 0 := by
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν Q with
  | _ N ih =>
    subst hN
    rw [lineSum, add_eq_left]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs
    · rw [ih _ (degree_sub_lt_of_mem_bendDegrees p.2) _ _ rfl]
      split_ifs with h0
      · rw [h0, wallExponent_zero, add_zero,
          bendCoeff_zero 𝔇 q _ _ (mem_bendDegrees.1 p.2).1, mul_zero]
      · rw [zero_mul]
    · rfl

/-- For an end point on no rational hyperplane, the coefficient of the series at a degree `ν` is the
coefficient of the quantum theta function at the exponent `m + p*(ν)`. -/
theorem coeff_lineSeries_eq_quantumTheta (hinj : Function.Injective (wallExponent B)) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (m : ι → ℤ) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (𝔇.lineSeries q m Q) = 𝔇.quantumTheta q Q m (m + wallExponent B ν) := by
  rw [coeff_lineSeries]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [lineSum_zero, quantumTheta, if_pos rfl, zero_add]
    refine if_congr ⟨fun h => by rw [h, wallExponent_zero], fun h => hinj ?_⟩ rfl rfl
    rw [h, wallExponent_zero]
  · exact (quantumTheta_eq_lineSum hinj hQ hm ν).symm

/-- **The sums over broken lines are the quantum theta function.** For an end point on no rational
hyperplane, the quantum theta function of `m` has the coefficients of the series at the exponents
`m + p*(ν)` and no others. -/
theorem quantumTheta_eq_extend (hinj : Function.Injective (wallExponent B)) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (m : ι → ℤ) :
    𝔇.quantumTheta q Q m = Function.extend (fun ν : ex →₀ ℕ => m + wallExponent B ν)
      (fun ν => MvPowerSeries.coeff ν (𝔇.lineSeries q m Q)) 0 := by
  funext a
  by_cases ha : ∃ ν : ex →₀ ℕ, m + wallExponent B ν = a
  · obtain ⟨ν, rfl⟩ := ha
    have hi : Function.Injective fun ν : ex →₀ ℕ => m + wallExponent B ν :=
      (add_right_injective m).comp hinj
    rw [hi.extend_apply, coeff_lineSeries_eq_quantumTheta 𝔇 q hinj hQ]
  · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply]
    rcases eq_or_ne m 0 with rfl | hm
    · exact (if_pos rfl).trans (if_neg fun h => ha ⟨0, by rw [h, wallExponent_zero, add_zero]⟩)
    · exact quantumTheta_eq_zero hm fun ν h => ha ⟨ν, h.symm⟩

end Published3.Links.LineSeries

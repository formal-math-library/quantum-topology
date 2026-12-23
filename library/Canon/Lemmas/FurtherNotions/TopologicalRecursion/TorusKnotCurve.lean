/-
For which parameters the curve of a torus knot is a spectral curve.
-/
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.CurveExists
import Canon.Lemmas.StatementNotions.TorusKnotCurve.Exists

/-!
# The parameters of the spectral curve of a torus knot

For `λ ≠ 1` the functions of the curve of the torus knot `T(P, Q)` belong to a spectral curve unless
`(P + Q)² λ = (P - Q)²`. Then the two zeros of `dX / X` coincide.

## Main results

* `Homfly.TorusKnot.exists_genusZeroCurve_iff`
-/

open TopologicalRecursion FurtherNotions.TopologicalRecursion
open scoped Topology

namespace Homfly.TorusKnot

variable {P Q : ℕ} {l : ℂˣ}

/-- If `(P + Q)² λ = (P - Q)²`, the two zeros of `dX / X` coincide: it has a double zero. -/
theorem exists_spectralDx_eq_zero_and_deriv_eq_zero (hP : 0 < P) (hQ : 0 < Q)
    (hl : (l : ℂ) ^ 2 ≠ 1) (hD : ((P : ℂ) + Q) ^ 2 * (l : ℂ) ^ 2 = (P - Q) ^ 2) :
    ∃ a, AnalyticAt ℂ (spectralDx P Q l) a ∧ spectralDx P Q l a = 0 ∧
      deriv (spectralDx P Q l) a = 0 := by
  have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hl0 : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 l.ne_zero
  have hl1 : 1 - (l : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 hl.symm
  generalize hL : (l : ℂ) ^ 2 = L at *
  obtain ⟨a, ha⟩ : ∃ a, 2 * P * L * a = P * (1 + L) - Q * (1 - L) :=
    ⟨(P * (1 + L) - Q * (1 - L)) / (2 * P * L), by field_simp⟩
  -- the numerator of the differential is `P L (s - a) ^ 2`
  have hN (s : ℂ) : P * (1 - s) * (1 - L * s) + Q * s * (1 - L) = P * L * (s - a) ^ 2 := by
    have h4 : 4 * (P * L) * (P * L * a ^ 2) = 4 * (P * L) * P := by
      linear_combination (2 * P * L * a + P * (1 + L) - Q * (1 - L)) * ha + (L - 1) * hD
    have h5 := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (mul_ne_zero hP' hl0)) h4
    linear_combination s * ha - h5
  have h0 : a ≠ 0 := fun h => hP' (by simpa [h] using hN 0)
  have h1 : a ≠ 1 := fun h => mul_ne_zero hQ' hl1 (by simpa [h] using hN 1)
  have h2 : L * a ≠ 1 := fun h => mul_ne_zero (mul_ne_zero hQ' h0) hl1 (by simpa [h] using hN a)
  have he : spectralDx P Q l =ᶠ[𝓝 a] fun t =>
      (t - a) ^ 2 * (P * L / (t * (1 - t) * (1 - L * t))) := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1,
      (continuousAt_const.mul continuousAt_id).eventually_ne h2] with t t0 t1 t2
    have e1 : 1 - t ≠ 0 := sub_ne_zero.2 (Ne.symm t1)
    have e2 : 1 - L * t ≠ 0 := sub_ne_zero.2 (Ne.symm t2)
    rw [spectralDx_eq t0 t1 (hL ▸ t2), hL, ← mul_div_assoc, div_add_div _ _ t0 e1,
      div_sub_div _ _ (mul_ne_zero t0 e1) e2]
    congr 1
    linear_combination hN t
  have hd : HasDerivAt (fun t => (t - a) ^ 2 * (P * L / (t * (1 - t) * (1 - L * t)))) 0 a := by
    have hg : DifferentiableAt ℂ (fun t => P * L / (t * (1 - t) * (1 - L * t))) a := by
      refine (differentiableAt_const _).div (by fun_prop) (mul_ne_zero (mul_ne_zero h0 ?_) ?_)
      exacts [sub_ne_zero.2 (Ne.symm h1), sub_ne_zero.2 (Ne.symm h2)]
    simpa using (((hasDerivAt_id a).sub_const a).fun_pow 2).fun_mul hg.hasDerivAt
  refine ⟨a, analyticAt_spectralDx h0 h1 (hL ▸ h2), ?_, ?_⟩
  · rw [he.eq_of_nhds]
    simp
  · rw [he.deriv_eq, hd.deriv]

/-- **For which parameters the torus knot has a spectral curve**: for `λ = l² ≠ 1` the functions `X`
and `Y` of the curve of `T(P, Q)` are those of a spectral curve unless `(P + Q)² λ = (P - Q)²`,
where the two ramification points coincide. -/
theorem exists_genusZeroCurve_iff (hP : 0 < P) (hQ : 0 < Q) {c d : ℤ}
    (hcd : (P : ℤ) * d + Q * c = 1) (hl : (l : ℂ) ^ 2 ≠ 1) {V : ℂ → ℂ}
    (hV : ∀ s, V s = (1 - s) / (1 - (l : ℂ) ^ 2 * s)) :
    (∃ S : GenusZeroCurve, S.X = (fun s => (l : ℂ) ^ ((P : ℤ) - Q) * s ^ P * V s ^ (-(Q : ℤ))) ∧
        S.Y = fun s => s ^ c * V s ^ d) ↔
      ((P : ℂ) + Q) ^ 2 * (l : ℂ) ^ 2 ≠ (P - Q) ^ 2 := by
  have hVi (s : ℂ) : V s = (conifoldV l s)⁻¹ := by rw [hV, conifoldV, inv_div]
  have hX : (fun s => (l : ℂ) ^ ((P : ℤ) - Q) * s ^ P * V s ^ (-(Q : ℤ))) = spectralX P Q l :=
    funext fun s => by rw [spectralX, hVi, inv_zpow', neg_neg, zpow_natCast, zpow_natCast]
  have hdy : logDeriv (fun s => s ^ c * V s ^ d) = spectralDy c d l := by
    funext s
    simp only [spectralDy, hVi]
  rw [hX]
  constructor
  · rintro ⟨S, hSX, -⟩ hD
    obtain ⟨a, h1, h2, h3⟩ := exists_spectralDx_eq_zero_and_deriv_eq_zero hP hQ hl hD
    refine (((GenusZeroCurve.exists_iff S.isMeromorphic_X S.isMeromorphic_Y).1
      ⟨S, rfl, rfl⟩).1 a ?_ ?_).1 ?_ <;> rw [hSX]
    exacts [h1, h2, h3]
  · intro hD
    obtain ⟨S, hSX, hSY⟩ := exists_genusZeroCurve (γ := c) (δ := -d) hP hQ hl
      (fun h => hD (mul_left_cancel₀ (sub_ne_zero.2 hl) (by linear_combination h)))
      (by rw [neg_neg, hcd]; exact one_ne_zero)
    have h := (GenusZeroCurve.exists_iff S.isMeromorphic_X S.isMeromorphic_Y).1 ⟨S, rfl, rfl⟩
    rw [hSY, logDeriv_spectralY, neg_neg, ← hdy, hSX] at h
    have hY : IsMeromorphic fun s => s ^ c * V s ^ d := by
      obtain rfl : V = fun s => (1 - s) / (1 - (l : ℂ) ^ 2 * s) := funext hV
      exact isMeromorphic_iff.2 ⟨fun a => by fun_prop, by fun_prop⟩
    exact (GenusZeroCurve.exists_iff (hSX ▸ S.isMeromorphic_X) hY).2 h

end Homfly.TorusKnot

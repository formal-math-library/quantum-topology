/-
The brane of a torus knot in the whole resolved conifold.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneTangent

/-!
# The brane of a torus knot in the whole resolved conifold

The brane is written in the chart `t ≠ 0` of the resolved conifold `xs = wt`, `ys = zt`.  Nothing is
lost by this: a point with `t = 0` lies over `x = y = 0`, where the covector is negative on the
velocity of the knot, whereas the covector of the lifted knot is positive on it.

## Main results

* `FurtherNotions.TorusKnotBrane.toCotangent_mem_shiftedConormal_iff_mem_brane`: the brane is the
  preimage of the translated conormal bundle.
-/

noncomputable section

namespace FurtherNotions.TorusKnotBrane

open Complex ComplexConjugate GromovWitten.TorusKnotBrane

/-- Over `x = y = 0` the covector is a negative multiple of `i` times the base point. -/
theorem exists_toCotangent_snd_eq_smul (z w : ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (toCotangent ![0, 0, z, w]).2 = (-(r * I) : ℂ) • (toCotangent ![0, 0, z, w]).1 := by
  refine ⟨√(‖z‖ ^ 2 + ‖w‖ ^ 2) ^ 2 / 4, by positivity, ?_⟩
  rw [toCotangent_eq]
  rcases eq_or_ne √(‖z‖ ^ 2 + ‖w‖ ^ 2) 0 with h | h
  · simp [h]
  · have h' : (√(‖z‖ ^ 2 + ‖w‖ ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

/-- The velocity of the knot is a positive rotation of the base point. -/
theorem inner_velocity (P Q : ℕ) (r θ : ℝ) :
    inner ℂ !₂[exp (Q * θ * I), -(r * exp (P * θ * I))]
        !₂[Q * I * exp (Q * θ * I), -(r * (P * I * exp (P * θ * I)))] =
      ((Q + P * r ^ 2 : ℝ) : ℂ) * I := by
  have he (k : ℕ) : exp (k * θ * I) * conj (exp (k * θ * I)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, ← ofReal_natCast, ← ofReal_mul, norm_exp_ofReal_mul_I,
      one_pow, ofReal_one]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_mul,
    conj_ofReal]
  push_cast
  linear_combination Q * I * he Q + r ^ 2 * P * I * he P

/-- **The brane is the preimage of the translated conormal bundle** in the resolved conifold
`xs = wt`, `ys = zt`, wherever the radial map is defined. -/
theorem toCotangent_mem_shiftedConormal_iff_mem_brane {P Q : ℕ} (hQ : 0 < Q) (ε : ℝ)
    {x y z w s t : ℂ} (hx : x * s = w * t) (hy : y * s = z * t) (hst : s ≠ 0 ∨ t ≠ 0)
    (hyz : y ≠ 0 ∨ z ≠ 0) :
    toCotangent (radialMap ε ![x, y, z, w]) ∈
        shiftedConormal (fun θ => cotangentPoint ε (discMap P Q 1 (exp (θ * I)))) ↔
      t ≠ 0 ∧ ![x, y, s / t] ∈ brane P Q ε := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hs : s ≠ 0 := hst.resolve_right (by simp)
    obtain rfl : x = 0 := by simpa [hs] using hx
    obtain rfl : y = 0 := by simpa [hs] using hy
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    rintro ⟨θ, h1, -, h3⟩
    obtain ⟨z', hr⟩ : ∃ z' : ℂ, radialMap ε ![0, 0, z, w] = ![0, 0, z', w] :=
      ⟨_, by simp [radialMap]; rfl⟩
    obtain ⟨r, hr0, h2⟩ := exists_toCotangent_snd_eq_smul z' w
    obtain ⟨hA, hB, hs'⟩ := base_discMap P Q ε θ
    have hK : 0 < Q + P * √(1 + ε ^ 2) ^ 2 := by positivity
    rw [hr] at h1 h3
    rw [h2, h1, deriv_cotangentPoint_discMap, inner_sub_left, sub_re,
      re_inner_velocity one_pos (by simpa using hA) (by simpa using hB), hs',
      cotangentPoint_discMap_fst, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_velocity] at h3
    generalize hKe : (Q + P * √(1 + ε ^ 2) ^ 2 : ℝ) = K at h3 hK
    simp [discMap, hKe] at h3
    have h4 : 0 ≤ r * ((√(2 + ε ^ 2))⁻¹ * ((√(2 + ε ^ 2))⁻¹ * K)) := by positivity
    linarith
  · have hz : y * (s / t) = z := by rw [← mul_div_assoc, hy, mul_div_cancel_right₀ _ ht]
    have hw : x * (s / t) = w := by rw [← mul_div_assoc, hx, mul_div_cancel_right₀ _ ht]
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp_all
    simp [brane, cotangentPoint, hz, hw, ht, hy0]

end FurtherNotions.TorusKnotBrane

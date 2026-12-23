import Canon.Lemmas.Kontsevich.Link.Picture
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Links whose heights are `-2 cos (N t)`

The components of the link of a closed braid laid along a round track run `N` times around the
track while the parameter runs once through the circle, at the height `-2 cos (N t)`. Such a
link is a Morse link, and the critical parameters of a component are the multiples of `π / N`.

* `Kontsevich.Plat.isMorse_of_height_eq`: a link whose heights are `-2 cos (N t)` is a Morse
  link.
* `Kontsevich.Plat.deriv_height_eq_zero_iff`: the critical parameters of a knot whose height is
  `-2 cos (N t)` are the `2 N` multiples `e π / N`, `0 ≤ e < 2 N`, up to full turns.
-/

open scoped Manifold ContDiff

namespace Kontsevich.Plat

/-- The derivative of the height `-2 cos (N t)`. -/
theorem hasDerivAt_neg_two_mul_cos (N t : ℝ) :
    HasDerivAt (fun t : ℝ => -(2 * Real.cos (N * t))) (2 * N * Real.sin (N * t)) t := by
  have hlin : HasDerivAt (fun t : ℝ => N * t) N t := by
    simpa using (hasDerivAt_id t).const_mul N
  have h := (((Real.hasDerivAt_cos (N * t)).comp t hlin).const_mul 2).neg
  have e : -(2 * (-Real.sin (N * t) * N)) = 2 * N * Real.sin (N * t) := by ring
  rw [e] at h
  exact h

/-- The second derivative of the height `-2 cos (N t)`. -/
theorem hasDerivAt_two_mul_mul_sin (N t : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * N * Real.sin (N * t)) (2 * N * (N * Real.cos (N * t))) t := by
  have hlin : HasDerivAt (fun t : ℝ => N * t) N t := by
    simpa using (hasDerivAt_id t).const_mul N
  have h := ((Real.hasDerivAt_sin (N * t)).comp t hlin).const_mul (2 * N)
  rw [mul_comm (Real.cos (N * t)) N] at h
  exact h

/-- A link whose heights are `-2 cos (N t)`, each component with its own number `N` of turns,
is a Morse link: the height is critical where `sin (N t) = 0`, and there its second derivative
is `± 2 N²`. -/
theorem isMorse_of_height_eq {m : ℕ} {L : Link3 m} {N : Fin m → ℕ} (hN : ∀ i, 0 < N i)
    (hL : ∀ i t, L i t 2 = -(2 * Real.cos (N i * t))) : L.IsMorse := by
  intro i t h0
  have hN' : (0 : ℝ) < N i := Nat.cast_pos.2 (hN i)
  have hd : deriv (L.height i) = fun t : ℝ => 2 * N i * Real.sin (N i * t) := by
    rw [show L.height i = fun t : ℝ => -(2 * Real.cos (N i * t)) from funext (hL i)]
    exact funext fun t => (hasDerivAt_neg_two_mul_cos _ t).deriv
  rw [hd] at h0 ⊢
  have hs : Real.sin (N i * t) = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (by positivity)
    · exact h
  have hc : Real.cos (N i * t) ≠ 0 := by
    intro hc
    have h1 := Real.sin_sq_add_cos_sq (N i * t)
    rw [hs, hc] at h1
    norm_num at h1
  rw [(hasDerivAt_two_mul_mul_sin _ t).deriv]
  exact mul_ne_zero (by positivity) (mul_ne_zero hN'.ne' hc)

/-- The critical parameters of a knot whose height is `-2 cos (N t)` are the `2 N` multiples
`e π / N` of `π / N` with `0 ≤ e < 2 N`, up to full turns of the parameter. -/
theorem deriv_height_eq_zero_iff {K : Link3 1} {N c : ℕ} (hN : 0 < N) (hc : c = 2 * N)
    (hK : ∀ t, K 0 t 2 = -(2 * Real.cos (N * t))) (x : ℝ) :
    deriv (K.height 0) x = 0 ↔
      ∃ (e : Fin c) (k : ℤ), x = ((e : ℕ) : ℝ) * (Real.pi / N) + k * (2 * Real.pi) := by
  subst hc
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : 2 * (N : ℝ) * Real.sin (N * x) = 0 ↔ Real.sin (N * x) = 0 := by
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by positivity)
      · exact h
    · intro h
      rw [h, mul_zero]
  rw [show K.height 0 = fun t : ℝ => -(2 * Real.cos (N * t)) from funext hK,
    (hasDerivAt_neg_two_mul_cos _ x).deriv, h1, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨l, hl⟩
    have h2N : (0 : ℤ) < 2 * N := by positivity
    have hnn := Int.emod_nonneg l h2N.ne'
    have hlt := Int.emod_lt_of_pos l h2N
    refine ⟨⟨(l % (2 * N : ℤ)).toNat, by omega⟩, l / (2 * N : ℤ), ?_⟩
    have he : (((l % (2 * N : ℤ)).toNat : ℕ) : ℝ) = ((l % (2 * N : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    have hdiv : (l : ℝ) =
        ((l % (2 * N : ℤ) : ℤ) : ℝ) + (2 * N) * ((l / (2 * N : ℤ) : ℤ) : ℝ) := by
      have h := Int.emod_add_mul_ediv l (2 * N)
      exact_mod_cast h.symm
    rw [hdiv] at hl
    simp only [he]
    field_simp
    linarith
  · rintro ⟨e, k, rfl⟩
    refine ⟨(e : ℕ) + 2 * N * k, ?_⟩
    push_cast
    field_simp

end Kontsevich.Plat

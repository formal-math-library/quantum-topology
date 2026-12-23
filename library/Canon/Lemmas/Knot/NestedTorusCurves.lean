/-
Torus curves of one type on nested tori in the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereCable

/-!
# Parallel torus curves on nested tori

For coprime integers `m`, `n` the curves `t ↦ (cos φ e^{imt}, sin φ e^{int})`, one for each of
finitely many latitudes `φ` between `0` and `π / 2`, form a link of the 3-sphere. Moving the
latitudes without changing their order is an isotopy.

## Main result

* `Knot.Link.isotopicB_of_torusPoint_latitudes`
-/

open scoped Manifold ContDiff
open Metric Real Set

namespace Knot.Link

/-- **Parallel torus curves on nested tori.**  Two links of torus curves of one type whose
latitudes decrease from each component to the next are isotopic. -/
theorem isotopicB_of_torusPoint_latitudes {k : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {a b : Fin k → ℝ} {m n : ℤ}
    (hmn : IsCoprime m n) (ha : ∀ j, a j ∈ Ioo 0 (π / 2)) (hb : ∀ j, b j ∈ Ioo 0 (π / 2))
    (ha' : StrictAnti a) (hb' : StrictAnti b)
    (h : ∀ j t, (L j t : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (cos (a j)) (sin (a j)) (m * t) (n * t))
    (h' : ∀ j t, (L' j t : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (cos (b j)) (sin (b j)) (m * t) (n * t)) : L.IsotopicB L' := by
  set c : ℝ → Fin k → ℝ := fun u j => (1 - u) * a j + u * b j with hc
  have hc' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, c u j ∈ Ioo 0 (π / 2) := fun u hu j =>
    (convex_Ioo 0 (π / 2)) (ha j) (hb j) (by linarith [hu.2]) hu.1 (by ring)
  have hanti : ∀ u ∈ Icc (0 : ℝ) 1, StrictAnti (c u) := fun u hu i j hij => by
    have h1 := ha' hij
    have h2 := hb' hij
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa [hc] using h1
    · have := mul_lt_mul_of_pos_left h2 hu0
      have := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hu.2)
      simp only [hc]
      linarith
  have hcos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, 0 < cos (c u j) := fun u hu j =>
    cos_pos_of_mem_Ioo ⟨by linarith [(hc' u hu j).1, pi_pos], (hc' u hu j).2⟩
  have hsin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, 0 < sin (c u j) := fun u hu j =>
    sin_pos_of_pos_of_lt_pi (hc' u hu j).1 (by linarith [(hc' u hu j).2, pi_pos])
  refine isotopic_of_sphereCurveFamily L L'
    (fun u j t => torusPoint (cos (c u j)) (sin (c u j)) (m * t) (n * t)) (fun j => ?_)
    (fun u _ j t => torusPoint.mem_sphere _ _ (cos_sq_add_sin_sq _)) (fun u _ j t => ?_)
    (fun u hu j t => ?_) (fun u hu i j s t hst => ?_) (fun j t => ?_) fun j t => ?_
  · have hcj : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 j := by
      simp only [hc]
      fun_prop
    exact torusPoint.contDiff hcj.cos hcj.sin (contDiff_const.mul contDiff_snd)
      (contDiff_const.mul contDiff_snd)
  · show torusPoint _ _ (m * (t + 2 * π)) (n * (t + 2 * π)) = torusPoint _ _ (m * t) (n * t)
    rw [← torusPoint.add_int_mul_two_pi (cos (c u j)) (sin (c u j)) (m * t) (n * t) m n]
    congr 1 <;> ring
  · have hf : HasDerivAt (fun s : ℝ => (m : ℝ) * s) m t := by
      simpa using (hasDerivAt_id t).const_mul (m : ℝ)
    have hg : HasDerivAt (fun s : ℝ => (n : ℝ) * s) n t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    refine torusPoint.deriv_ne_zero hf hg ?_
    rcases eq_or_ne m 0 with rfl | hm
    · refine Or.inr (mul_ne_zero (hsin u hu j).ne' (Int.cast_ne_zero.2 ?_))
      rintro rfl
      exact not_isUnit_zero (isCoprime_zero_left.1 hmn)
    · exact Or.inl (mul_ne_zero (hcos u hu j).ne' (Int.cast_ne_zero.2 hm))
  · have hsq : cos (c u i) ^ 2 = cos (c u j) ^ 2 := by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0 ^ 2 + x 1 ^ 2) hst
      simp only [torusPoint.apply_zero, torusPoint.apply_one] at h0
      linear_combination h0 - cos (c u i) ^ 2 * sin_sq_add_cos_sq (m * s) +
        cos (c u j) ^ 2 * sin_sq_add_cos_sq (m * t)
    have hcos' := (sq_eq_sq₀ (hcos u hu i).le (hcos u hu j).le).1 hsq
    obtain rfl : i = j := (hanti u hu).injective (injOn_cos
      ⟨(hc' u hu i).1.le, by linarith [(hc' u hu i).2, pi_pos]⟩
      ⟨(hc' u hu j).1.le, by linarith [(hc' u hu j).2, pi_pos]⟩ hcos')
    obtain ⟨e₁, e₂⟩ := torusPoint.eq_iff.1 hst
    obtain ⟨k₁, h₁⟩ := e₁.resolve_left (hcos u hu i).ne'
    obtain ⟨k₂, h₂⟩ := e₂.resolve_left (hsin u hu i).ne'
    exact ⟨rfl, exists_int_mul_two_pi_of_isCoprime hmn ⟨k₁, by rw [← h₁]; ring⟩
      ⟨k₂, by rw [← h₂]; ring⟩⟩
  · simp [hc, h]
  · simp [hc, h']

end Knot.Link

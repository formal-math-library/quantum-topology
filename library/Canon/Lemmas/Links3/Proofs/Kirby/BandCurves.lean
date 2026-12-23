import Canon.Bridge.Proofs.Kirby.HandleSlideOriented

/-!
# Band sums of closed curves of period one

The predicate `Kirby.BandCurves` says that a closed curve of period one is a band sum of two others
along an embedded square and runs along both in their directions; it does not ask that the curve
avoid the two open edges of the square on the other curves.  For knots of `ℝ³` it therefore agrees
with the official relation `Kirby.IsBandSum` for the sums that run in the directions of both knots,
once this is added.

## Main results

* `Published3.Links.BandCurves.bandCurves_iff_isBandSum`: the two notions agree.
-/

open scoped Manifold ContDiff
open Kirby Real Set

namespace Published3.Links.BandCurves

variable {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {J K K₁ K₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The points of a knot are the values of the knot run through in time one. -/
theorem range_periodOne (J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    range (fun t => J 0 (2 * π * t)) = J.carrier := by
  have hp : Function.Surjective fun t : ℝ => 2 * π * t :=
    fun y => ⟨y / (2 * π), mul_div_cancel₀ y (by positivity)⟩
  rw [show (fun t => J 0 (2 * π * t)) = J 0 ∘ fun t => 2 * π * t from rfl, hp.range_comp,
    Knot.Link.carrier, iUnion_eq_const fun a : Fin 1 => by rw [Fin.fin_one_eq_zero a]]

/-- Knots that run in the same direction when run through in time one do so in their own time. -/
theorem codirected_of_periodOne
    (h : ∀ s t, K 0 (2 * π * s) = J 0 (2 * π * t) → ∃ c : ℝ, 0 < c ∧
      deriv (fun t => K 0 (2 * π * t)) s = c • deriv (fun t => J 0 (2 * π * t)) t) :
    Codirected K J := by
  have hpi : (2 * π) ≠ 0 := by positivity
  intro s t e
  obtain ⟨c, hc, hv⟩ := h (s / (2 * π)) (t / (2 * π))
    (by rwa [mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi])
  refine ⟨c, hc, ?_⟩
  rw [Knot.Link.deriv_curve_comp_const_mul, Knot.Link.deriv_curve_comp_const_mul, smul_comm c,
    mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi] at hv
  have hv' := smul_right_injective (EuclideanSpace ℝ (Fin 3)) hpi hv
  simp only [mfderiv_eq_fderiv]
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv] at hv'
  exact hv'

/-- **The two notions agree.**  Three knots of `ℝ³`, run through in time one, form a band sum of
curves along the square `b` that avoids the open edges of the square on the two knots exactly when
the third is a band sum of the first two along `b` and runs in the directions of both. -/
theorem bandCurves_iff_isBandSum :
    (Kirby.BandCurves (fun t => K₁ 0 (2 * π * t)) (fun t => K₂ 0 (2 * π * t))
        (fun t => K 0 (2 * π * t)) b ∧
      Disjoint K.carrier (b '' {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Ioo 0 1})) ↔
    IsBandSum b K₁ K₂ K ∧ Codirected K K₁ ∧ Codirected K K₂ := by
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨⟨⟨h.smooth.contMDiff, h.injOn, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, ?_, ?_,
      ?_, ?_, hd⟩, codirected_of_periodOne h.left_codirected,
      codirected_of_periodOne h.right_codirected⟩
    · rw [mfderiv_eq_fderiv]
      exact h.injective_fderiv p hp
    · rw [← range_periodOne]
      exact h.mem_left p hp
    · rw [← range_periodOne]
      exact h.mem_right p hp
    · rw [← range_periodOne K₁, ← range_periodOne K₂, Set.disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      exact h.ne s t e.symm
    · rw [← range_periodOne K₁, ← range_periodOne K₂, ← range_periodOne K]
      rintro _ ⟨θ, rfl⟩
      exact h.sum_subset θ
    · rw [← range_periodOne K₁, ← range_periodOne K]
      rintro _ ⟨⟨t, rfl⟩, ht⟩
      exact h.left_subset t ht
    · rw [← range_periodOne K₂, ← range_periodOne K]
      rintro _ ⟨⟨t, rfl⟩, ht⟩
      exact h.right_subset t ht
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨h.bandCurves h₁ h₂, h.2.2.2.2.2⟩

end Published3.Links.BandCurves

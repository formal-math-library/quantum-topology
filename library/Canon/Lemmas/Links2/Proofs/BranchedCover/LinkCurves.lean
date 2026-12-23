/-
Families of closed curves that form a link in the proofs.
-/
import Canon.Knot.Basic
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Curves

/-!
# Families of curves that form a link

The proofs about branched coverings describe a link in `ℂ × ℝ` by a family of closed curves of
period one, `BranchedCover.IsLinkCurves`.  The finite ones of these families are the official links
in `ℂ × ℝ`, whose components have period `2π`.

## Main statement

* `Published2.Links.BranchedCover.isLinkCurves_iff`
-/

open Real
open scoped Manifold

namespace Published2.Links.BranchedCover

/-- **Families of curves that form a link.**  A finite family of curves in `ℂ × ℝ`, numbered by `e`,
satisfies the condition of the proofs exactly when it consists of the components of an official link
in `ℂ × ℝ`, run through with period one. -/
theorem isLinkCurves_iff {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) (c : ι → ℝ → ℂ × ℝ) :
    BranchedCover.IsLinkCurves c ↔
      ∃ L : Knot.Link 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) n, ∀ i t, L i (2 * π * t) = c (e i) t := by
  have hπ : (2 * π) ≠ 0 := by positivity
  constructor
  · intro h
    refine ⟨Knot.Link.ofContDiff (fun i t => c (e i) ((2 * π)⁻¹ * t))
      (fun i => (h.contDiff _).comp (contDiff_const.mul contDiff_id)) (fun i t => ?_)
      (fun i t => ?_) (fun i j s t hst => ?_), fun i t => ?_⟩
    · simp only [mul_add, inv_mul_cancel₀ hπ]
      exact h.periodic _ _
    · rw [deriv_comp_mul_left (2 * π)⁻¹ (c (e i)) t]
      exact smul_ne_zero (inv_ne_zero hπ) (h.deriv_ne_zero _ _)
    · obtain ⟨hij, k, hk⟩ := h.eq_imp _ _ _ _ hst
      refine ⟨e.injective hij, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk
    · exact congrArg (c (e i)) (inv_mul_cancel_left₀ hπ t)
  · rintro ⟨L, hL⟩
    have hc (i : ι) : c i = fun t => L (e.symm i) (2 * π * t) := funext fun t => by
      rw [hL, e.apply_symm_apply]
    refine ⟨fun i => ?_, fun i t => ?_, fun i t => ?_, fun i j s t hst => ?_⟩
    · rw [hc]
      exact (L.contDiff _).comp (contDiff_const.mul contDiff_id)
    · simp only [hc, mul_add, mul_one]
      exact L.periodic _ _
    · rw [hc, deriv_comp_mul_left (2 * π) (L (e.symm i)) t]
      exact smul_ne_zero hπ (L.deriv_ne_zero _ _)
    · rw [hc, hc] at hst
      obtain ⟨hij, k, hk⟩ := L.injective hst
      refine ⟨e.symm.injective hij, -k, mul_left_cancel₀ hπ ?_⟩
      push_cast
      linear_combination -hk

end Published2.Links.BranchedCover

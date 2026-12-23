/-
The immersed plane of the proofs is an immersion with a single double point.
-/
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Canon.Published2.SingleDoublePoint

/-!
# The immersed plane with one double point

## Main results

* `Published2.Links.Manifold.hasSingleDoublePoint_whitneyPlane`: the plane
  `(x, y) ↦ (x² - 1, y, x³ - x, x y)` in four-space, the example of the proofs, is officially an
  immersion with a single double point, at the origin.
-/

open Set Manifold
open scoped ContDiff Manifold

namespace Published2.Links.Manifold

open WhitneyPlane

/-- The immersed plane of the proofs has the origin as its only double point. -/
theorem hasSingleDoublePoint_whitneyPlane :
    HasSingleDoublePoint 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) whitneyPlane 0 where
  contMDiff := by
    have h : ContDiff ℝ ∞ whitneyPlane := by
      unfold whitneyPlane
      fun_prop
    exact h.contMDiff
  injective_mfderiv a := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_whitneyPlane a).fderiv]
    refine (injective_iff_map_eq_zero (whitneyDeriv a)).2 fun w hw => ?_
    obtain ⟨⟨h1, h2⟩, h3, -⟩ : (2 * a.1 * w.1 = 0 ∧ w.2 = 0) ∧
        (3 * (a.1 * a.1) - 1) * w.1 = 0 ∧ a.2 * w.1 + a.1 * w.2 = 0 := by
      simpa [whitneyDeriv, Prod.ext_iff] using hw
    exact Prod.ext (show w.1 = 0 by linear_combination 3 / 2 * a.1 * h1 - h3) h2
  exists_pair := by
    refine ⟨(1, 0), (-1, 0), by norm_num, ?_,
      (_root_.Manifold.intersectionSign_ne_zero_iff.1
        (intersectionSign_whitneyPlane.trans_ne (by norm_num))).2.2⟩
    ext a
    have h0 : whitneyPlane (1, 0) = 0 := by simp [whitneyPlane]
    have h1 : whitneyPlane (-1, 0) = 0 := by simp [whitneyPlane]
    constructor
    · intro ha
      by_contra hn
      obtain ⟨h, -⟩ | ⟨h, -⟩ := (whitneyPlane_eq_iff fun h => hn (Or.inl h)).1
        ((mem_singleton_iff.1 ha).trans h0.symm)
      · exact hn (Or.inl h)
      · exact hn (Or.inr h)
    · rintro (rfl | rfl)
      · exact h0
      · exact h1
  injOn_compl a ha b hb h := by
    by_contra hab
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := (whitneyPlane_eq_iff hab).1 h
    · exact ha (by simp [h1, whitneyPlane])
    · exact ha (by simp [h1, whitneyPlane])

end Published2.Links.Manifold

/-
Orbifold metrics on ℝ × S³ multiplied by functions.
-/
import Canon.InstantonFloer.Cobordism

/-!
# Conformal change of an orbifold metric

The product of an orbifold metric along a surface in `ℝ × S³` with a positive smooth function is
again one: the function is multiplied into the metric of the double cover.

## Main result

* `SingularInstanton.IsOrbifoldMetricAlong.smul`
-/

open scoped ContDiff Quaternion

namespace SingularInstanton

/-- A positive smooth multiple of an orbifold metric is an orbifold metric. -/
theorem IsOrbifoldMetricAlong.smul {S : Set (ℝ × ℍ[ℝ])} {G : Gram4} (h : IsOrbifoldMetricAlong S G)
    {r : ℝ → ℍ[ℝ] → ℝ} (hr : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => r p.1 p.2) (h0 : ∀ t x, 0 < r t x) :
    IsOrbifoldMetricAlong S fun t x => r t x • G t x := by
  refine ⟨fun t x hx hS => (h.1 t x hx hS).smul _, fun t x hx => ?_⟩
  obtain ⟨U, ζ, Q, hU, hζ, hQ, h1, h2, h3⟩ := h.2 t x hx
  refine ⟨U, ζ, fun q => r q.1.1 q.1.2.1 * Q q, hU, hζ, ?_, fun p ξ s => ?_, fun t x w hw hw0 c => ?_,
    fun t x w hw c z hz hc => mul_pos (h0 t x) (h3 t x w hw c z hz hc)⟩
  · exact (hr.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.fst)).mul hQ
  · dsimp only
    rw [h1]
    ring
  · dsimp only
    rw [← h2 t x w hw hw0 c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    ring

end SingularInstanton

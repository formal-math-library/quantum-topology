/-
Metric spaces that resemble a hyperbolic group.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Boundary

/-!
# Metric spaces on which a hyperbolic group acts

A hyperbolic group acts on a metric space with a set that meets every orbit.  If the distance
between two translates of the set differs from the distance of the elements by a bounded amount, the
space is hyperbolic and the orbits resemble the group.

## Main results

* `FurtherNotions.FlowSpace.IsHyperbolicMetric.exists_fourPoint`
* `FurtherNotions.FlowSpace.IsHyperbolicMetric.exists_abs_dist_smul_sub_le`
-/

namespace FurtherNotions.FlowSpace.IsHyperbolicMetric

variable {G X : Type*} [Group G] [PseudoMetricSpace G] [PseudoMetricSpace X] [MulAction G X]
  {δ c : ℝ} {K : Set X}

theorem exists_fourPoint (hG : IsHyperbolicMetric G δ) (hK : ∀ x : X, ∃ g : G, g⁻¹ • x ∈ K)
    (hc : ∀ (g h : G) (x y : X), x ∈ K → y ∈ K → |dist (g • x) (h • y) - dist g h| ≤ c) :
    ∃ δ', ∀ w x y z : X,
      dist w y + dist x z ≤ max (dist w x + dist y z) (dist w z + dist x y) + δ' := by
  choose g hg using hK
  have h (x y : X) : dist x y ≤ dist (g x) (g y) + c ∧ dist (g x) (g y) ≤ dist x y + c := by
    have := abs_le.1 (hc (g x) (g y) _ _ (hg x) (hg y))
    rw [smul_inv_smul, smul_inv_smul] at this
    constructor <;> linarith
  refine ⟨δ + 4 * c, fun w x y z => ?_⟩
  have h1 : max (dist (g w) (g x) + dist (g y) (g z)) (dist (g w) (g z) + dist (g x) (g y)) ≤
      max (dist w x + dist y z) (dist w z + dist x y) + 2 * c :=
    max_le (by linarith [h w x, h y z, le_max_left (dist w x + dist y z) (dist w z + dist x y)])
      (by linarith [h w z, h x y, le_max_right (dist w x + dist y z) (dist w z + dist x y)])
  linarith [h w y, h x z, hG.fourPoint (g w) (g x) (g y) (g z)]

theorem exists_abs_dist_smul_sub_le (hG : IsHyperbolicMetric G δ)
    (hK : ∀ x : X, ∃ g : G, g⁻¹ • x ∈ K)
    (hc : ∀ (g h : G) (x y : X), x ∈ K → y ∈ K → |dist (g • x) (h • y) - dist g h| ≤ c) (x : X) :
    ∃ C, ∀ g : G, |dist x (g • x) - dist 1 g| ≤ C := by
  obtain ⟨h, hh⟩ := hK x
  refine ⟨c + 2 * dist h 1, fun g => ?_⟩
  have h1 := hc h (g * h) _ _ hh hh
  have h2 := hG.dist_mul g h 1
  have h3 := dist_dist_dist_le h (g * h) 1 g
  rw [mul_smul, smul_inv_smul] at h1
  rw [mul_one] at h2
  rw [Real.dist_eq, h2] at h3
  linarith [abs_sub_le (dist x (g • x)) (dist h (g * h)) (dist 1 g)]

end FurtherNotions.FlowSpace.IsHyperbolicMetric

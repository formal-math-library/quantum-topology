/-
Chains with long steps and small turns.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse

/-!
# Local-to-global for chains

In a space with the four-point condition, a chain whose steps are long compared with the Gromov
products at its points moves away from its first point linearly.

## Main results

* `Metric.FourPoint.le_dist_of_long_steps`: the linear bound, for every subchain.
* `Metric.FourPoint.product_le_product_add`: the Gromov product is Lipschitz in its arguments.
-/

namespace Metric.FourPoint

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- Moving the two points changes their Gromov product by at most the distances moved. -/
theorem product_le_product_add (p x x' y y' : X) :
    product p x y ≤ product p x' y' + (dist x x' + dist y y') := by
  simp only [product]
  linarith [dist_triangle p x' x, dist_triangle p y' y, dist_triangle4 x' x y y',
    dist_comm x x', dist_comm y y', dist_comm p x, dist_comm p y]

/-- Let each step of a chain have length at least `M` and let the Gromov product of the
neighbours of each point, seen from it, be at most `E`, where `M ≥ 2 E + δ + 1`.  Then two
points of the chain are at least as far apart as their indices. -/
theorem le_dist_of_long_steps
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) {M E : ℝ}
    (hM : 2 * E + δ + 1 ≤ M) (hE : 0 ≤ E) {n : ℕ} {c : ℕ → X}
    (hlong : ∀ i, i < n → M ≤ dist (c i) (c (i + 1)))
    (hturn : ∀ i, i + 1 < n → product (c (i + 1)) (c i) (c (i + 2)) ≤ E) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : ((j - i : ℕ) : ℝ) ≤ dist (c i) (c j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  suffices h : ∀ k, i + k ≤ n →
      (k : ℝ) ≤ dist (c i) (c (i + k)) ∧
        (i + k + 1 ≤ n → product (c (i + k)) (c i) (c (i + k + 1)) ≤ E + δ / 2) from (h k hj).1
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, fun _ => ?_⟩
    simp only [add_zero, product, dist_self, dist_comm (c i)]
    linarith
  | succ k ih =>
    intro hk
    obtain ⟨hd, hp⟩ := ih (by omega)
    have hp' := hp (by omega)
    have hstep := hlong (i + k) (by omega)
    refine ⟨?_, fun hk2 => ?_⟩
    · simp only [product] at hp'
      rw [← Nat.add_assoc]
      push_cast
      linarith [dist_comm (c (i + k)) (c i)]
    · have hp2 := hturn (i + k) (by omega)
      rw [← Nat.add_assoc]
      have hm := min_product_le hδ (c (i + k + 1)) (c (i + k)) (c i) (c (i + k + 2))
      have hbig : E + δ / 2 < product (c (i + k + 1)) (c (i + k)) (c i) := by
        simp only [product] at hp' ⊢
        linarith [dist_comm (c (i + k)) (c (i + k + 1)), dist_comm (c (i + k)) (c i),
          dist_comm (c (i + k + 1)) (c i)]
      by_contra hlt
      rw [not_le] at hlt
      have : E + δ / 2 < min (product (c (i + k + 1)) (c (i + k)) (c i))
          (product (c (i + k + 1)) (c i) (c (i + k + 2))) := lt_min hbig hlt
      linarith

end Metric.FourPoint

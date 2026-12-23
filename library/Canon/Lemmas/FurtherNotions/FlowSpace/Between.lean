/-
Points near a line in a space with the four-point condition.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse

/-!
# Points near a line

In a space with the four-point condition a point `p` is near the segments from `x` to `y` if the
Gromov product `product p x y` is small.  The lemmas say how such points are ordered.

## Main results

* `Metric.FourPoint.product_le_of_between`: a segment between two points near a line is near it.
* `Metric.FourPoint.product_le_or_product_le`: of two points near a line one lies between the other
  and the end.
-/

namespace Metric.FourPoint

variable {X : Type*} [PseudoMetricSpace X] {δ M N R r : ℝ} {g g' h x y z : X}

theorem product_add_product (x y z : X) : product x y z + product y x z = dist x y := by
  simp only [product, dist_comm y x]
  ring

theorem product_nonneg (x y z : X) : 0 ≤ product x y z := by
  simp only [product]
  linarith [dist_triangle_left y z x]

theorem product_le_dist (x y z : X) : product x y z ≤ dist x y := by
  linarith [product_add_product x y z, product_nonneg y x z]

/-- The products at two points differ by at most the distance of the points. -/
theorem product_le_add_dist (p q x y : X) : product p x y ≤ product q x y + dist p q := by
  simp only [product]
  linarith [dist_triangle p q x, dist_triangle p q y]

variable (hδ : ∀ x y z w : X, dist x z + dist y w ≤
  max (dist x y + dist z w) (dist x w + dist y z) + δ)

include hδ

theorem delta_nonneg (x : X) : 0 ≤ δ := by
  simpa using hδ x x x x

/-- A point far out on the segment between two points near a line is near the line. -/
theorem product_le_of_between (hg : product g x y ≤ M) (hg' : product g' x y ≤ M)
    (hz : dist g z + dist z g' = dist g g') (h1 : M + 2 * δ < dist g z)
    (h2 : M + 2 * δ < dist z g') : product z x y ≤ 2 * δ := by
  have h0 := delta_nonneg hδ x
  have hz : product z g g' = 0 := by simp only [product, dist_comm z g]; linarith
  -- neither end sees both ends of the line beyond the point
  have key : ∀ {p : X}, product p x y ≤ M → M + 2 * δ < dist z p → product z p x ≤ δ →
      product z p y ≤ δ → False := by
    intro p hp hd h3 h4
    have h5 := min_product_le hδ p x z y
    have h6 := product_add_product z p x
    have h7 := product_add_product z p y
    rw [product_comm p x z] at h5
    rcases min_le_iff.1 h5 with h5 | h5 <;> linarith
  have h1 : M + 2 * δ < dist z g := by rwa [dist_comm]
  by_contra! h3
  have h4 := min_product_le hδ z g x g'
  have h5 := min_product_le hδ z g y g'
  have h6 := min_product_le hδ z g y x
  have h7 := min_product_le hδ z g x y
  have h8 := min_product_le hδ z g' y x
  have h9 := min_product_le hδ z g' x y
  rw [hz, product_comm z _ g'] at h4 h5
  rw [product_comm z y x] at h6 h8
  rcases min_le_iff.1 h4 with h4 | h4 <;> rcases min_le_iff.1 h5 with h5 | h5
  · exact key hg h1 (by linarith) (by linarith)
  · refine key hg h1 (by linarith) ((min_le_iff.1 h6).elim (fun h => by linarith) fun h => ?_)
    linarith
  · refine key hg h1 ((min_le_iff.1 h7).elim (fun h => by linarith) fun h => ?_) (by linarith)
    linarith
  · exact key hg' h2 (by linarith) (by linarith)

/-- Of two points near a line one lies between the other and the second end of the line. -/
theorem product_le_or_product_le (hg : product g x y ≤ M) (hg' : product g' x y ≤ M) :
    product g' g y ≤ 2 * M + δ ∨ product g g' y ≤ 2 * M + δ := by
  have h0 := delta_nonneg hδ x
  have h1 := min_product_le hδ g x g' y
  have h2 := min_product_le hδ g' x g y
  have h3 := product_add_product g g' x
  have h4 := product_add_product g g' y
  have h5 := product_nonneg g x y
  have h6 := product_nonneg g g' y
  have h7 := product_nonneg g' g y
  rw [product_comm g x g'] at h1
  rw [product_comm g' x g] at h2
  rcases min_le_iff.1 h1 with h1 | h1
  · rcases min_le_iff.1 h2 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- A point is near a discrete segment, up to the product of the ends. -/
theorem exists_dist_le_product_add {n : ℕ} {c : ℕ → X}
    (hc : ∀ i ≤ n, ∀ j ≤ n, dist (c i) (c j) = |(i : ℝ) - j|) (p : X) :
    ∃ i ≤ n, dist p (c i) ≤ product p (c 0) (c n) + 1 + δ := by
  have h0 := product_nonneg (c 0) p (c n)
  have hn : dist (c 0) (c n) = n := by
    rw [hc 0 n.zero_le n le_rfl, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
  obtain ⟨i, h1, h2, h3⟩ : ∃ i ≤ n, (i : ℝ) ≤ product (c 0) p (c n) ∧
      product (c 0) p (c n) < i + 1 := by
    refine ⟨_, Nat.floor_le_of_le ?_, Nat.floor_le h0, Nat.lt_floor_add_one _⟩
    rw [product_comm, ← hn]
    exact product_le_dist _ _ _
  refine ⟨i, h1, ?_⟩
  have h4 : dist (c i) (c n) = n - i := by
    rw [hc i h1 n le_rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h1))]
  have h5 : dist (c 0) (c i) = i := by
    rw [hc 0 n.zero_le i h1, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
  have h6 := hδ p (c 0) (c i) (c n)
  simp only [product] at *
  rw [dist_comm (c 0) p] at *
  rcases le_total (dist p (c 0) + dist (c i) (c n)) (dist p (c n) + dist (c 0) (c i)) with h | h
  · rw [max_eq_right h] at h6
    linarith
  · rw [max_eq_left h] at h6
    linarith

end Metric.FourPoint

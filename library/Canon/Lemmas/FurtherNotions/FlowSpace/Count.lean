/-
Counting the points of a line between two points.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Between

/-!
# The signed number of points between two points near a line

Let `x` and `y` be the ends of a line in a space with the four-point condition and with finite
balls.  The points `h` near the line that have `g` behind them and `g'` in front of them, counted
with continuous weights, minus those that have `g'` behind them and `g` in front of them, are about
as many as the distance from `g` to `g'`, if `g'` is in front of `g`.

## Main results

* `Metric.FourPoint.count_eq_zero`: far from `g` nothing is counted.
* `Metric.FourPoint.le_sum_count`: the lower bound for the sum.
-/

open Set

namespace Metric.FourPoint

variable {X : Type*} [PseudoMetricSpace X]

/-- A weight for the Gromov products that is one where the product is at most `R` and zero where it
is at least `R'`. -/
structure IsCutoff (u : X → X → X → ℝ) (R R' : ℝ) : Prop where
  mem (h x y : X) : u h x y ∈ Icc 0 1
  one (h x y : X) : product h x y ≤ R → u h x y = 1
  zero (h x y : X) : R' ≤ product h x y → u h x y = 0

/-- The weight with which `h` is counted as a point of the line from `x` to `y` that lies between
`g` and `g'`. -/
def count (u v : X → X → X → ℝ) (g g' x y h : X) : ℝ :=
  u h x y * (v h g y - v h g' y)

variable {u v : X → X → X → ℝ} {δ M N R₀ R₁ R₂ r : ℝ} {g g' h x y z : X}

theorem count_mem (hu : IsCutoff u R₀ R₁) (hv : IsCutoff v (R₁ + δ) R₂) :
    count u v g g' x y h ∈ Icc (-1) 1 := by
  have h1 := hu.mem h x y
  have h2 := hv.mem h g y
  have h3 := hv.mem h g' y
  simp only [count, mem_Icc] at *
  constructor <;> nlinarith

variable (hδ : ∀ x y z w : X, dist x z + dist y w ≤
  max (dist x y + dist z w) (dist x w + dist y z) + δ)

include hδ

/-- Points far from `g` are not counted. -/
theorem count_eq_zero (hu : IsCutoff u R₀ R₁) (hv : IsCutoff v (R₁ + δ) R₂) (hR : R₁ ≤ R₂)
    (hg : product g x y ≤ M) (hgg' : dist g g' ≤ r) (hh : M + r + R₂ + 2 * δ < dist g h) :
    count u v g g' x y h = 0 := by
  have h0 := delta_nonneg hδ x
  have hr := dist_nonneg.trans hgg'
  rcases le_or_gt R₁ (product h x y) with h1 | h1
  · simp [count, hu.zero _ _ _ h1]
  have h2 := min_product_le hδ g x h y
  have h3 : ∀ z, |product h g' z - product h g z| ≤ r := fun z => by
    simp only [product, abs_le]
    constructor <;> linarith [dist_triangle h g' g, dist_triangle h g g', dist_triangle g g' z,
      dist_triangle g' g z, dist_comm g g']
  rcases min_le_iff.1 h2 with h2 | h2
  · have h4 := product_add_product g h x
    have h5 := abs_le.1 (h3 x)
    have h6 := min_product_le hδ h x g y
    have h7 := min_product_le hδ h x g' y
    rw [product_comm g x h] at h2
    rw [product_comm h x g] at h6
    rw [product_comm h x g'] at h7
    rw [count, hv.one, hv.one, sub_self, mul_zero]
    · exact (min_le_iff.1 h7).elim (fun h => by linarith) fun h => by linarith
    · exact (min_le_iff.1 h6).elim (fun h => by linarith) fun h => by linarith
  · have h4 := product_add_product g h y
    have h5 := abs_le.1 (h3 y)
    rw [count, hv.zero, hv.zero, sub_self, mul_zero] <;> linarith

/-- The points of a segment from `g` to `g'` are counted fully, except near the ends. -/
theorem count_eq_one (hu : IsCutoff u R₀ R₁) (hv : IsCutoff v (R₁ + δ) R₂) (hR₀ : 2 * δ ≤ R₀)
    (hR₁ : 0 ≤ R₁) (hR : R₁ + δ < R₂) (hg : product g x y ≤ M) (hg' : product g' x y ≤ M)
    (hgg' : product g' g y ≤ N) (hz : dist g z + dist z g' = dist g g')
    (h1 : M + 2 * δ < dist g z) (h2 : M + 2 * δ < dist z g') (h3 : R₂ + N + δ < dist z g') :
    count u v g g' x y z = 1 := by
  have h0 := delta_nonneg hδ x
  have h4 := min_product_le hδ g' g z y
  have h5 : product g' g z = dist z g' := by
    simp only [product, dist_comm g' z, dist_comm g' g]
    linarith
  have h6 := product_add_product z g' y
  have h7 := min_product_le hδ z g y g'
  have h8 : product z g g' = 0 := by simp only [product, dist_comm z g]; linarith
  have h9 : R₂ < product z g' y := by rcases min_le_iff.1 h4 with h4 | h4 <;> linarith
  rw [product_comm z y g'] at h7
  rw [count, hu.one _ _ _ ((product_le_of_between hδ hg hg' hz h1 h2).trans hR₀), hv.one,
    hv.zero _ _ _ h9.le, sub_zero, mul_one]
  rcases min_le_iff.1 h7 with h7 | h7 <;> linarith

/-- Only points near `g` are counted with the wrong sign. -/
theorem dist_le_of_count_neg (hu : IsCutoff u R₀ R₁) (hv : IsCutoff v (R₁ + δ) R₂)
    (hg : product g x y ≤ M) (hgg' : product g' g y ≤ N) (hh : count u v g g' x y h < 0) :
    dist g h ≤ M + N + R₂ + δ := by
  have h0 := delta_nonneg hδ x
  have hN := (product_nonneg g' g y).trans hgg'
  have h1 : product h x y < R₁ := by
    by_contra! h1
    simp [count, hu.zero _ _ _ h1] at hh
  have h2 : R₁ + δ < product h g y := by
    by_contra! h2
    rw [count, hv.one _ _ _ h2] at hh
    nlinarith [(hu.mem h x y).1, (hv.mem h g' y).2]
  have h3 : product h g' y < R₂ := by
    by_contra! h3
    rw [count, hv.zero _ _ _ h3] at hh
    nlinarith [(hu.mem h x y).1, (hv.mem h g y).1]
  have h4 : product h g y ≤ product h g' y + product g' g y := by
    have := product_nonneg g' h g
    simp only [product] at *
    linarith [dist_comm h g', dist_comm h g, dist_comm g g']
  have h5 := min_product_le hδ h x g y
  have h6 := min_product_le hδ g x h y
  have h7 := product_add_product g h x
  have h8 := product_add_product g h y
  rw [product_comm g x h] at h6
  rw [product_comm h x g] at h5
  rcases min_le_iff.1 h5 with h5 | h5 <;> rcases min_le_iff.1 h6 with h6 | h6 <;> linarith

/-- If `g'` is in front of `g`, then the number of counted points is at least the distance from `g`
to `g'`, up to a constant. -/
theorem le_sum_count (hu : IsCutoff u R₀ R₁) (hv : IsCutoff v (R₁ + δ) R₂) (hR₀ : 2 * δ ≤ R₀)
    (hR₁ : 0 ≤ R₁) (hR : R₁ + δ < R₂) (hg : product g x y ≤ M) (hg' : product g' x y ≤ M)
    (hgg' : product g' g y ≤ N) {F B : Finset X} (hF : ∀ h ∉ F, count u v g g' x y h = 0)
    (hB : ∀ h, dist g h ≤ M + N + R₂ + δ → h ∈ B) {n k : ℕ} {c : ℕ → X} (hc0 : c 0 = g)
    (hcn : c n = g') (hc : ∀ i ≤ n, ∀ j ≤ n, dist (c i) (c j) = |(i : ℝ) - j|)
    (hk : M + N + R₂ + 2 * δ < k) :
    n - (2 * k + B.card) ≤ ∑ h ∈ F, count u v g g' x y h := by
  classical
  have h0 := delta_nonneg hδ x
  have hM := (product_nonneg g x y).trans hg
  have hN := (product_nonneg g' g y).trans hgg'
  set P := (Finset.Icc k (n - k)).image c
  have hP : P.card = n - k + 1 - k := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    intro i hi j hj hij
    simp only [Finset.coe_Icc, mem_Icc] at hi hj
    have := hc i (by omega) j (by omega)
    rw [hij, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at this
    exact_mod_cast this
  have h1 : ∀ h ∈ P, count u v g g' x y h = 1 := fun h hh => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hh
    rw [Finset.mem_Icc] at hi
    have hki : (k : ℝ) ≤ i := Nat.cast_le.2 hi.1
    have hkn : (i : ℝ) + k ≤ n := by exact_mod_cast (by omega : i + k ≤ n)
    have h2 : dist g (c i) = i := by
      rw [← hc0, hc 0 (by omega) i (by omega), Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
    have h3 : dist (c i) g' = n - i := by
      rw [← hcn, hc i (by omega) n le_rfl, abs_sub_comm, abs_of_nonneg (by linarith)]
    have h4 : dist g g' = n := by
      rw [← hc0, ← hcn, hc 0 (by omega) n le_rfl, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
    exact count_eq_one hδ hu hv hR₀ hR₁ hR hg hg' hgg' (by rw [h2, h3, h4]; ring)
      (by linarith) (by linarith) (by linarith)
  have hPF : P ⊆ F := fun h hh => by
    by_contra h2
    simpa [h1 h hh] using hF h h2
  have h2 : ∀ h ∈ F, (if h ∈ P then 1 else 0) - (if h ∈ B then 1 else 0) ≤
      count u v g g' x y h := fun h _ => by
    have h3 := (count_mem (g := g) (g' := g') (x := x) (y := y) (h := h) hu hv).1
    split_ifs with h4 h5 h5
    · rw [h1 h h4]; norm_num
    · rw [h1 h h4]; norm_num
    · linarith
    · by_contra! h6
      exact h5 (hB h (dist_le_of_count_neg hδ hu hv hg hgg' (by linarith)))
  refine le_trans ?_ (Finset.sum_le_sum h2)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_const,
    Finset.sum_const, Finset.inter_eq_right.2 hPF, hP]
  have h3 : ((F ∩ B).card : ℝ) ≤ B.card := Nat.cast_le.2 (Finset.card_le_card
    Finset.inter_subset_right)
  have h4 : (n : ℝ) ≤ (n - k + 1 - k : ℕ) + 2 * k := by exact_mod_cast (by omega)
  simp only [nsmul_eq_mul, mul_one]
  linarith

end Metric.FourPoint

/-
Gromov products of points that tend to different points at infinity.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.HalfSpace
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse

/-!
# Gromov products near the boundary

## Main results

* `Hyperbolic.product_le_of_euclidean_bound`: the Gromov product of two points at `o` is bounded
  when the product of their Euclidean distances from `o` is bounded by a multiple of their
  Euclidean distance.
* `Hyperbolic.eventually_product_le_of_tendsto`: points with different limits in Euclidean space
  have bounded products.
* `Hyperbolic.eventually_product_le_of_tendsto_atTop`: a point escaping upwards and a point with a
  limit have bounded products.
-/

open Real Filter Topology Metric.FourPoint

namespace Hyperbolic

open UpperHalfSpace

/-- The Gromov product at `o` is bounded in terms of a bound for the ratio of Euclidean
distances. -/
theorem product_le_of_euclidean_bound {o p q : UpperHalfSpace} {C : ℝ} (hC : 0 ≤ C)
    (h : dist (euclideanPoint p) (euclideanPoint o) * dist (euclideanPoint q) (euclideanPoint o) ≤
      C * dist (euclideanPoint p) (euclideanPoint q)) :
    product o p q ≤ 5 * (C / o.t) + 2 := by
  have key : ∀ p q : UpperHalfSpace,
      sinh (dist p q / 2) = dist (euclideanPoint p) (euclideanPoint q) / (2 * √p.t * √q.t) := by
    intro p q
    rw [sinh_half_dist, ← dist_euclideanPoint_sq, Real.sqrt_sq dist_nonneg,
      Real.sqrt_mul p.t_pos.le, mul_assoc]
  have hCo : 0 ≤ C / o.t := div_nonneg hC o.t_pos.le
  rcases le_or_gt (dist o p) 2 with hp | hp
  · simp only [product]
    linarith [dist_triangle o p q]
  rcases le_or_gt (dist o q) 2 with hq | hq
  · simp only [product]
    linarith [dist_triangle o q p, dist_comm p q]
  -- the hyperbolic form of the bound
  have hs : sinh (dist p o / 2) * sinh (dist q o / 2) ≤ C / (2 * o.t) * sinh (dist p q / 2) := by
    rw [key, key, key]
    have hop := Real.sqrt_pos.2 p.t_pos
    have hoq := Real.sqrt_pos.2 q.t_pos
    have hoo := Real.sqrt_pos.2 o.t_pos
    have ho := o.t_pos
    have hsq : √o.t * √o.t = o.t := Real.mul_self_sqrt ho.le
    rw [div_mul_div_comm, div_mul_div_comm,
      show 2 * √p.t * √o.t * (2 * √q.t * √o.t) = 2 * o.t * (2 * √p.t * √q.t) by
        rw [show 2 * √p.t * √o.t * (2 * √q.t * √o.t) = 2 * (√o.t * √o.t) * (2 * √p.t * √q.t) by
          ring, hsq]]
    gcongr
  have lower : ∀ u : ℝ, 1 ≤ u → exp u / 3 ≤ sinh u := by
    intro u hu
    have h1 : exp (-u) ≤ exp u / 3 := by
      have h2 : (3 : ℝ) ≤ exp (2 * u) := by linarith [add_one_le_exp (2 * u)]
      have h3 : exp (2 * u) * exp (-u) = exp u := by rw [← exp_add]; ring_nf
      nlinarith [exp_pos (-u)]
    rw [Real.sinh_eq]
    linarith
  have hmul := mul_le_mul (lower (dist p o / 2) (by linarith [dist_comm p o]))
    (lower (dist q o / 2) (by linarith [dist_comm q o])) (by positivity)
    (le_trans (by positivity) (lower (dist p o / 2) (by linarith [dist_comm p o])))
  have hup : sinh (dist p q / 2) ≤ exp (dist p q / 2) / 2 := by
    rw [Real.sinh_eq]
    linarith [exp_pos (-(dist p q / 2))]
  have hfin : exp (product o p q) ≤ 9 / 4 * (C / o.t) := by
    have h1 : exp (product o p q) * exp (dist p q / 2) =
        exp (dist p o / 2) * exp (dist q o / 2) := by
      rw [← exp_add, ← exp_add, product, dist_comm p o, dist_comm q o]
      ring_nf
    have h2 : exp (dist p o / 2) * exp (dist q o / 2) ≤
        9 / 4 * (C / o.t) * exp (dist p q / 2) := by
      have h3 := mul_le_mul_of_nonneg_left hup (div_nonneg hC (by linarith [o.t_pos]) : 0 ≤ C / (2 * o.t))
      have h4 : C / (2 * o.t) * (exp (dist p q / 2) / 2) =
          1 / 4 * (C / o.t) * exp (dist p q / 2) := by ring
      linarith
    exact le_of_mul_le_mul_right (h1.trans_le h2) (exp_pos _)
  linarith [add_one_le_exp (product o p q)]

/-- Points tending to two different points of Euclidean space have bounded Gromov products. -/
theorem eventually_product_le_of_tendsto {ι : Type*} {l : Filter ι} {p q : ι → UpperHalfSpace}
    {P Q : EuclideanSpace ℝ (Fin 3)} (hp : Tendsto (fun i => euclideanPoint (p i)) l (𝓝 P))
    (hq : Tendsto (fun i => euclideanPoint (q i)) l (𝓝 Q)) (hPQ : P ≠ Q) (o : UpperHalfSpace) :
    ∃ E : ℝ, ∀ᶠ i in l, product o (p i) (q i) ≤ E := by
  have hpos : 0 < dist P Q := dist_pos.2 hPQ
  set e := euclideanPoint o
  set C := (dist P e + 1) * (dist Q e + 1) / (dist P Q / 2)
  refine ⟨5 * (C / o.t) + 2, ?_⟩
  filter_upwards [(hp.dist tendsto_const_nhds).eventually_le_const (lt_add_one (dist P e)),
    (hq.dist tendsto_const_nhds).eventually_le_const (lt_add_one (dist Q e)),
    (hp.dist hq).eventually_const_le (half_lt_self hpos)] with i h1 h2 h3
  refine product_le_of_euclidean_bound (by positivity) ?_
  calc _ ≤ (dist P e + 1) * (dist Q e + 1) := mul_le_mul h1 h2 dist_nonneg (by positivity)
    _ = C * (dist P Q / 2) := by simp only [C]; field_simp
    _ ≤ C * dist (euclideanPoint (p i)) (euclideanPoint (q i)) := by gcongr

/-- A point on the vertical axis escaping upwards and a point with a limit have bounded Gromov
products. -/
theorem eventually_product_le_of_tendsto_atTop {ι : Type*} {l : Filter ι}
    {p q : ι → UpperHalfSpace} {Q : EuclideanSpace ℝ (Fin 3)}
    (hp : Tendsto (fun i => (p i).t) l atTop)
    (hq : Tendsto (fun i => euclideanPoint (q i)) l (𝓝 Q)) (o : UpperHalfSpace) :
    ∃ E : ℝ, ∀ᶠ i in l, product o (p i) (q i) ≤ E := by
  set e := euclideanPoint o
  set C := 3 * (dist Q e + 1) with hC
  refine ⟨5 * (C / o.t) + 2, ?_⟩
  filter_upwards [(hq.dist (tendsto_const_nhds (x := e))).eventually_le_const
    (lt_add_one (dist Q e)), hp.eventually_ge_atTop (|o.t| + dist Q e + 1 + dist Q e + 1)]
    with i h2 h1
  refine product_le_of_euclidean_bound (by positivity) ?_
  have h3 : |(p i).t - o.t| ≤ dist (euclideanPoint (p i)) e := by
    refine abs_le_of_sq_le_sq ?_ dist_nonneg
    rw [dist_euclideanPoint_sq]
    linarith [Complex.normSq_nonneg ((p i).z - o.z)]
  have h4 : 2 * (dist Q e + 1) ≤ dist (euclideanPoint (p i)) e := by
    linarith [le_abs_self ((p i).t - o.t), le_abs_self o.t]
  have h5 := dist_triangle (euclideanPoint (p i)) (euclideanPoint (q i)) e
  have h7 : dist (euclideanPoint (p i)) e ≤
      3 * dist (euclideanPoint (p i)) (euclideanPoint (q i)) := by
    linarith [dist_nonneg (x := euclideanPoint (p i)) (y := euclideanPoint (q i))]
  calc _ ≤ 3 * dist (euclideanPoint (p i)) (euclideanPoint (q i)) * (dist Q e + 1) :=
        mul_le_mul h7 h2 dist_nonneg (by positivity)
    _ = C * dist (euclideanPoint (p i)) (euclideanPoint (q i)) := by rw [hC]; ring

end Hyperbolic

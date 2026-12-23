/-
Nearest points of convex sets in spaces of curvature at most `-1`.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Displacement
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Feet on convex sets

A closed convex set of a complete space with hyperbolically convex balls has a nearest point to
every point, seen from there at an angle of at least a right one.  The Gromov products satisfy
the four-point condition with constant `1`.

## Main results

* `HypConvex.exists_foot`, `HypConvex.cosh_mul_cosh_le_of_foot`, `HypConvex.add_sub_two_le_foot`.
* `HypConvex.infDist_le_interp`: the distance from a convex set is convex.
* `HypConvex.min_product_le`: the four-point condition.
-/

open Real Set Metric Filter
open scoped Topology

namespace HypConvex

variable {X : Type*} [MetricSpace X]

/-- The Gromov product of `x` and `y` seen from `w`. -/
noncomputable def product (w x y : X) : ℝ := (dist w x + dist w y - dist x y) / 2

theorem product_comm (w x y : X) : product w x y = product w y x := by
  rw [product, product, dist_comm x y]; ring

theorem product_nonneg (w x y : X) : 0 ≤ product w x y := by
  rw [product]; linarith [dist_triangle x w y, dist_comm x w]

theorem product_le_dist_left (w x y : X) : product w x y ≤ dist w x := by
  rw [product]; linarith [dist_triangle w x y]

variable (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
include hX

/-- **The four-point condition.** -/
theorem min_product_le (w x y z : X) :
    min (product w x y) (product w y z) ≤ product w x z + 1 := by
  set s := min (product w x y) (product w y z) with hs
  have hs0 : 0 ≤ s := le_min (product_nonneg _ _ _) (product_nonneg _ _ _)
  have h1 : s ≤ product w x y := min_le_left _ _
  have h2 : s ≤ product w y z := min_le_right _ _
  have hx : s ≤ dist w x := h1.trans (product_le_dist_left _ _ _)
  have hz : s ≤ dist w z := by
    rw [product_comm] at h2; exact h2.trans (product_le_dist_left _ _ _)
  rcases hs0.eq_or_lt with hs' | hs'
  · linarith [product_nonneg w x z]
  obtain ⟨cx, hcx⟩ := exists_segment_of_forall hX w x
  obtain ⟨cy, hcy⟩ := exists_segment_of_forall hX w y
  obtain ⟨cz, hcz⟩ := exists_segment_of_forall hX w z
  have d1 := dist_le_one_of_le_product hX hcx hcy hs'.le h1
  have d2 := dist_le_one_of_le_product hX hcy hcz hs'.le h2
  have ex := hcx.dist_right (t := s / dist w x)
    ⟨by positivity, (div_le_one (hs'.trans_le hx)).2 hx⟩
  have ez := hcz.dist_right (t := s / dist w z)
    ⟨by positivity, (div_le_one (hs'.trans_le hz)).2 hz⟩
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (hs'.trans_le hx).ne'] at ex
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (hs'.trans_le hz).ne'] at ez
  have t1 := dist_triangle4 x (cx (s / dist w x)) (cz (s / dist w z)) z
  have t2 := dist_triangle (cx (s / dist w x)) (cy (s / dist w y)) (cz (s / dist w z))
  rw [dist_comm x (cx (s / dist w x))] at t1
  simp only [product]
  linarith

variable {K : Set X}
  (hK : ∀ {c : ℝ → X} {p q}, IsSegment c p q → p ∈ K → q ∈ K → MapsTo c (Icc 0 1) K)
include hK

/-- The distance from a convex set is convex along segments. -/
theorem infDist_le_interp (hne : K.Nonempty) {c : ℝ → X} {p q : X} (hc : IsSegment c p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    infDist (c t) K ≤ (1 - t) * infDist p K + t * infDist q K := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨p', hp', hpd⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist p K) hη)
  obtain ⟨q', hq', hqd⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist q K) hη)
  obtain ⟨c', hc'⟩ := exists_segment_of_forall hX p' q'
  refine (infDist_le_dist_of_mem (hK hc' hp' hq' ht)).trans
    ((dist_le_interp_of_forall hX hc hc' ht).trans ?_)
  linarith [mul_le_mul_of_nonneg_left hpd.le (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hqd.le ht.1]

/-- A nearest point sees the point at an angle of at least a right one from the convex set. -/
theorem cosh_mul_cosh_le_of_foot {x a y : X} (ha : a ∈ K) (hfoot : dist x a = infDist x K)
    (hy : y ∈ K) : cosh (dist x a) * cosh (dist a y) ≤ cosh (dist x y) := by
  rcases eq_or_ne a y with rfl | hne
  · simp
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX a y
  set L := dist a y with hL
  have hL0 : 0 < L := dist_pos.2 hne
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ))
    (f := fun s => cosh (dist x a) * (cosh L - sinh L * sinh (s / 2) / cosh (s / 2))) ?_ ?_
  · have h : Continuous fun s =>
        cosh (dist x a) * (cosh L - sinh L * sinh (s / 2) / cosh (s / 2)) :=
      continuous_const.mul (continuous_const.sub ((continuous_const.mul (by fun_prop)).div
        (by fun_prop) fun s => (cosh_pos _).ne'))
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hL0] with s hs
    have ht : s / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1.le hL0.le, (div_le_one hL0).2 hs.2.le⟩
    have h := below_of_forall hX hc x (s / L) ht
    rw [hc.zero, hc.one, ← hL, sub_mul, one_mul, div_mul_cancel₀ _ hL0.ne'] at h
    have hmin : dist x a ≤ dist x (c (s / L)) :=
      hfoot.trans_le (infDist_le_dist_of_mem (hK hc ha hy ht))
    have hge : cosh (dist x a) ≤ cosh (dist x (c (s / L))) :=
      cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
    set u := s / 2 with hu
    have hs2 : s = 2 * u := by rw [hu]; ring
    have hu0 : 0 < sinh u := sinh_pos_iff.2 (by linarith [hs.1])
    rw [hs2] at h hge
    rw [sinh_sub, sinh_two_mul, cosh_two_mul, cosh_sq u] at h
    refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos two_pos hu0) (cosh_pos u))
    have hcu : cosh u ≠ 0 := (cosh_pos u).ne'
    have e : 2 * sinh u * cosh u * (cosh (dist x a) * (cosh L - sinh L * sinh u / cosh u)) =
        cosh (dist x a) *
          (cosh L * (2 * sinh u * cosh u) - sinh L * (2 * sinh u ^ 2)) := by
      field_simp
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hge (sinh_pos_iff.2 hL0).le]

/-- Past a nearest point distances add up to a bounded error. -/
theorem add_sub_two_le_foot {x a y : X} (ha : a ∈ K) (hfoot : dist x a = infDist x K)
    (hy : y ∈ K) : dist x a + dist a y - 2 ≤ dist x y := by
  have h := cosh_mul_cosh_le_of_foot hX hK ha hfoot hy
  by_contra hlt
  rw [not_le] at hlt
  have e : ∀ r : ℝ, exp r ≤ 2 * cosh r := fun r => by
    rw [cosh_eq]; linarith [exp_pos (-r)]
  have h1 := mul_le_mul (e (dist x a)) (e (dist a y)) (exp_pos _).le (by positivity)
  have h2 : cosh (dist x y) ≤ exp (dist x y) := by
    linarith [cosh_add_sinh (dist x y), sinh_nonneg_iff.2 (dist_nonneg (x := x) (y := y))]
  have h3 : exp (dist x y) * exp 2 < exp (dist x a) * exp (dist a y) := by
    rw [← exp_add, ← exp_add]; exact exp_lt_exp.2 (by linarith)
  have h4 : (4 : ℝ) ≤ exp 2 := by
    have := quadratic_le_exp_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2); linarith
  linarith [mul_le_mul_of_nonneg_left h4 (exp_pos (dist x y)).le]

/-- Around a nearest point the product of any point of the convex set with it is large. -/
theorem sub_one_le_product_foot {x a y : X}
    (ha : a ∈ K) (hfoot : dist x a = infDist x K) (hy : y ∈ K) :
    dist x a - 1 ≤ product x a y := by
  rw [product]; linarith [add_sub_two_le_foot hX hK ha hfoot hy]

/-- **Feet**: a closed convex set of a complete space has a point nearest to a given point. -/
theorem exists_foot [CompleteSpace X] (hne : K.Nonempty) (hcl : IsClosed K) (x : X) :
    ∃ a ∈ K, dist x a = infDist x K := by
  set d := infDist x K with hd
  have hex : ∀ n : ℕ, ∃ a ∈ K, dist x a < d + 1 / (n + 1) := fun n =>
    (infDist_lt_iff hne).1 (lt_add_of_pos_right d (by positivity))
  choose a ha hdist using hex
  have hdlim : Tendsto (fun n => dist x (a n)) atTop (𝓝 d) := by
    have h0 : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ) + 1)) atTop (𝓝 d) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add d
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => infDist_le_dist_of_mem (ha n)) fun n => (hdist n).le
  have hcosh : ∀ m n, cosh d * cosh (dist (a m) (a n) / 2) ≤
      (cosh (dist x (a m)) + cosh (dist x (a n))) / 2 := fun m n => by
    obtain ⟨c, hc⟩ := exists_segment_of_forall hX (a m) (a n)
    have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have h := (below_of_forall hX hc x).half hc
    have hmin : cosh d ≤ cosh (dist x (c (1 / 2))) := cosh_le_cosh.2 <| by
      rw [abs_of_nonneg infDist_nonneg, abs_of_nonneg dist_nonneg]
      exact infDist_le_dist_of_mem (hK hc (ha m) (ha n) hh)
    linarith [mul_le_mul_of_nonneg_right hmin (cosh_pos (dist (a m) (a n) / 2)).le]
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hgt : cosh d < cosh d * cosh (η / 2) :=
      lt_mul_of_one_lt_right (cosh_pos d) (one_lt_cosh.2 (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (((continuous_cosh.tendsto d).comp hdlim).eventually_lt_const hgt)
    refine ⟨N, fun m hm n hn => lt_of_not_ge fun hge => ?_⟩
    have h1 : cosh (η / 2) ≤ cosh (dist (a m) (a n) / 2) := cosh_le_cosh.2 <| by
      rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (cosh_pos d).le
    have := hN m hm
    have := hN n hn
    simp only [Function.comp_apply] at *
    linarith [hcosh m n]
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨l, hcl.mem_of_tendsto hl (Eventually.of_forall ha),
    tendsto_nhds_unique ((continuous_const.dist continuous_id).tendsto l |>.comp hl) hdlim⟩

end HypConvex

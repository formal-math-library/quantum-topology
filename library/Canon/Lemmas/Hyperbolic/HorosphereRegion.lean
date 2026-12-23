/-
Paths below a horosphere of the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.ChartLength

/-!
# Paths below a horosphere of the upper half-space

Below the horosphere of height `1 / 2` of the upper half-space the hyperbolic metric is larger
than the Euclidean one, so a path that stays below this horosphere is at least as long as the
Euclidean distance of the coordinates of its end points. The hyperbolic distance of two points
at the same height grows only like the logarithm of their Euclidean distance, so two points of
the region below the horosphere that are far apart are much closer in hyperbolic space than
along the paths of the region.

## Main results

* `Hyperbolic.HalfSpaceModel.norm_sub_le_dist`: two nearby points below the horosphere are at
  least as far apart for the hyperbolic distance as for the Euclidean one.
* `Hyperbolic.HalfSpaceModel.edist_coord_le_eVariationOn`: the length of a path below the
  horosphere is at least the distance of the `i`-th coordinates of its end points.
* `Hyperbolic.HalfSpaceModel.connectedSpace_setOf_height_lt`: the region below a horosphere is
  connected.
* `Hyperbolic.HalfSpaceModel.dist_planePoint_lt`: the points `(-8, 1 / 4)` and `(8, 1 / 4)` of
  the hyperbolic plane are at distance less than 16.
-/

open Set Topology unitInterval

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- Two points of the upper half-space at heights at most `1 / 2` whose Euclidean distance is
at most 2 are at least as far apart for the hyperbolic distance as for the Euclidean one. -/
theorem norm_sub_le_dist {p q : HalfSpaceModel n} (hp : p.height ≤ 1 / 2)
    (hq : q.height ≤ 1 / 2) (h : ‖p.1 - q.1‖ ≤ 2) : ‖p.1 - q.1‖ ≤ dist p q := by
  rw [dist_eq]
  have hu0 : 0 ≤ ‖p.1 - q.1‖ := norm_nonneg _
  have hpos : 0 < √(p.height * q.height) := Real.sqrt_pos.2 (mul_pos p.2 q.2)
  have hs : √(p.height * q.height) ≤ 1 / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have hq0 : 0 < q.height := q.2
    nlinarith
  have h1 : ‖p.1 - q.1‖ ≤ ‖p.1 - q.1‖ / (2 * √(p.height * q.height)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : Real.sinh (‖p.1 - q.1‖ / 2) ≤ ‖p.1 - q.1‖ := by
    have h3 : |‖p.1 - q.1‖ / 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_le h3)).2
    rw [abs_of_nonneg (by positivity)] at h4
    have h5 := Real.add_one_le_exp (-(‖p.1 - q.1‖ / 2))
    rw [Real.sinh_eq]
    linarith
  have h3 : ‖p.1 - q.1‖ / 2 ≤ Real.arsinh (‖p.1 - q.1‖ / (2 * √(p.height * q.height))) := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact h2.trans h1
  linarith

/-- A path of the upper half-space at heights at most `1 / 2` is at least as long, for the
hyperbolic distance, as the distance between the `i`-th coordinates of its end points. -/
theorem edist_coord_le_eVariationOn {γ : I → HalfSpaceModel n} (hγ : Continuous γ)
    (hlow : ∀ t, (γ t).height ≤ 1 / 2) (i : Fin (n + 1)) :
    edist ((γ 0).1 i) ((γ 1).1 i) ≤ eVariationOn γ univ := by
  refine (eVariationOn.edist_le (fun t => (γ t).1 i) (mem_univ 0) (mem_univ 1)).trans
    (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
  have hc : Continuous fun s => (γ s).1 := continuous_subtype_val.comp hγ
  refine ⟨{s | dist (γ s).1 (γ t).1 < 1},
    (hc.tendsto t).eventually (Metric.ball_mem_nhds _ one_pos), fun s hs s' hs' => ?_⟩
  have hs1 : dist (γ s).1 (γ t).1 < 1 := hs
  have hs2 : dist (γ s').1 (γ t).1 < 1 := hs'
  have h2 : ‖(γ s).1 - (γ s').1‖ ≤ 2 := by
    have h3 := dist_triangle_right (γ s).1 (γ s').1 (γ t).1
    rw [dist_eq_norm] at h3
    linarith
  rw [edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  calc dist ((γ s).1 i) ((γ s').1 i) = ‖((γ s).1 - (γ s').1) i‖ := by
        rw [Real.dist_eq, PiLp.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖(γ s).1 - (γ s').1‖ := PiLp.norm_apply_le _ i
    _ ≤ dist (γ s) (γ s') := norm_sub_le_dist (hlow s) (hlow s') h2

/-- The region of the upper half-space below the horosphere of height `c` is connected. -/
theorem connectedSpace_setOf_height_lt {c : ℝ} (hc : 0 < c) :
    ConnectedSpace {p : HalfSpaceModel n | p.height < c} := by
  have hne : Nonempty {p : HalfSpaceModel n | p.height < c} :=
    ⟨⟨axisPoint n (c / 2) (half_pos hc), by
      change (axisPoint n (c / 2) (half_pos hc)).height < c
      rw [height_axisPoint]
      linarith⟩⟩
  have hpath : PathConnectedSpace {p : HalfSpaceModel n | p.height < c} := by
    refine ⟨hne, fun x y => ⟨?_⟩⟩
    have hseg : ∀ t, segment x.1 y.1 t ∈ {p : HalfSpaceModel n | p.height < c} := fun t => by
      change (segment x.1 y.1 t).height < c
      rw [height_segment]
      have hx : x.1.height < c := x.2
      have hy : y.1.height < c := y.2
      have h1 := mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 (le_max_left x.1.height y.1.height))
      have h2 := mul_nonneg t.2.1 (sub_nonneg.2 (le_max_right x.1.height y.1.height))
      have h3 := max_lt hx hy
      nlinarith
    exact
      { toFun := fun t => ⟨segment x.1 y.1 t, hseg t⟩
        continuous_toFun := (segment x.1 y.1).continuous.subtype_mk hseg
        source' := Subtype.ext (segment x.1 y.1).source
        target' := Subtype.ext (segment x.1 y.1).target }
  infer_instance

/-- The point of the hyperbolic plane, the upper half-space `U²`, with the horizontal coordinate
`a` at the height `h`. -/
def planePoint (a h : ℝ) (hh : 0 < h) : HalfSpaceModel 1 :=
  ⟨EuclideanSpace.single 0 a + EuclideanSpace.single 1 h, by simpa using hh⟩

/-- The height of the point `planePoint a h hh` of the upper half-plane is `h`. -/
theorem height_planePoint (a : ℝ) {h : ℝ} (hh : 0 < h) : (planePoint a h hh).height = h := by
  simp [planePoint, height]

/-- The horizontal coordinate of the point `planePoint a h hh` of the upper half-plane is `a`. -/
theorem planePoint_coe_zero (a : ℝ) {h : ℝ} (hh : 0 < h) : (planePoint a h hh).1 0 = a := by
  simp [planePoint]

/-- The points `(-8, 1 / 4)` and `(8, 1 / 4)` of the hyperbolic plane are at hyperbolic
distance less than 16, their Euclidean distance. -/
theorem dist_planePoint_lt :
    dist (planePoint (-8) (1 / 4) (by norm_num)) (planePoint 8 (1 / 4) (by norm_num)) < 16 := by
  have h1 : ‖(planePoint (-8) (1 / 4) (by norm_num)).1 -
      (planePoint 8 (1 / 4) (by norm_num)).1‖ ^ 2 = 256 := by
    have h0 : (planePoint (-8) (1 / 4) (by norm_num)).1 -
        (planePoint 8 (1 / 4) (by norm_num)).1 = EuclideanSpace.single 0 (-16 : ℝ) := by
      change EuclideanSpace.single 0 (-8 : ℝ) + EuclideanSpace.single 1 (1 / 4 : ℝ) -
        (EuclideanSpace.single 0 (8 : ℝ) + EuclideanSpace.single 1 (1 / 4 : ℝ)) = _
      ext i
      fin_cases i <;> simp
      norm_num
    rw [h0, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    norm_num
  have h2 : Real.cosh (dist (planePoint (-8) (1 / 4) (by norm_num))
      (planePoint 8 (1 / 4) (by norm_num))) = 2049 := by
    rw [cosh_dist, h1, height_planePoint, height_planePoint]
    norm_num
  have h3 : (2049 : ℝ) < Real.cosh 16 := by
    have h4 : (2 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 16
    have h5 : Real.exp 1 ^ 16 = Real.exp 16 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h6 : 0 < Real.exp (-16) := Real.exp_pos _
    rw [Real.cosh_eq]
    norm_num at h4
    linarith
  have h7 := Real.cosh_lt_cosh.1 (h2.trans_lt h3)
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (by norm_num)] at h7

end Hyperbolic.HalfSpaceModel

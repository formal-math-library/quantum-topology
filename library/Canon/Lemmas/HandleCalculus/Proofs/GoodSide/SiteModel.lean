/-
The height of the good domain of a slide in space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteShape
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Mathlib.Analysis.Complex.Basic

/-!
# The height of the good domain of a slide in space

In the thickened square less a disc of a slide the base is deeply negative inside, independently
of the graph, and positive near the boundary except about the ends of the tube which is slid. The
height is the blend of the base with the shape of a graph. It has the germ of the tubes about the
graph and about the circle, and one more critical point, a saddle on the axis `x = 0`.

## Main definitions and results

* `HandleCalculus.Site.IsSiteParam`, `siteBase`, `siteHeight`, `outBase`, `outHeight`;
* `critical_siteHeight`, `eq_zero_of_critical_outHeight`: the critical points.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.Site

open Cerf

/-- The margin `δ`, the level `b` of the squared radius and the depth `L`. -/
structure IsSiteParam (δ b L : ℝ) : Prop where
  margin : δ ∈ Ioo (0 : ℝ) (1 / 4)
  radius : b ∈ Ioo (1 / 4 : ℝ) 1
  depth : 1000 ≤ L
  deep : ∀ A, 0 ≤ A → A ≤ 20000000 → IsDeep L A

/-- One from the distance `8 - δ / 2` to the axis on, zero up to `8 - δ`. -/
def endWeight (δ x : ℝ) : ℝ :=
  smoothTransition ((x ^ 2 - (8 - δ) ^ 2) / ((8 - δ / 2) ^ 2 - (8 - δ) ^ 2))

/-- The wall about the tube of squared radius `b`. -/
def tubeWall (b u : ℝ) : ℝ := wall b ((1 + b) / 2) u

/-- The wall of the margin `δ` inside the distance `a`, in the square of a coordinate. -/
def sideWall (δ a u : ℝ) : ℝ := wall ((a - δ) ^ 2) ((a - δ / 2) ^ 2) u

/-- The wall about the hole, in the square of the radius. -/
def holeWall (δ u : ℝ) : ℝ := wall (-(1 / 2 + δ) ^ 2) (-(1 / 2 + δ / 2) ^ 2) (-u)

/-- The walls of the site. -/
def siteWalls (δ b : ℝ) (z : ℂ × ℝ) : ℝ :=
  endWeight δ z.1.re * tubeWall b (64 * ((z.1.im + 3) ^ 2 + z.2 ^ 2)) +
    sideWall δ 8 (z.1.im ^ 2) + holeWall δ (z.1.re ^ 2 + z.1.im ^ 2) + sideWall δ 1 (z.2 ^ 2)

/-- The base in the site. -/
def siteBase (δ b L : ℝ) (z : ℂ × ℝ) : ℝ := 64 * z.2 ^ 2 + L * (2 * siteWalls δ b z - 1)

/-- The height in the site. -/
def siteHeight (g : ℝ → ℝ) (δ b L : ℝ) (z : ℂ × ℝ) : ℝ :=
  blend L (siteBase δ b L z) (shape g b z.1.re z.1.im)

/-- The base in a tube outside the site. -/
def outBase (b L : ℝ) (w : ℂ) : ℝ := w.im ^ 2 + L * (2 * tubeWall b (‖w‖ ^ 2) - 1)

/-- The height in a tube outside the site. -/
def outHeight (b L : ℝ) (w : ℂ) : ℝ := blend L (outBase b L w) (w.re ^ 2)

variable {g : ℝ → ℝ} {δ b L x y t : ℝ} {z : ℂ × ℝ} {w : ℂ}

/-- A site graph is read off `slideGraph`. -/
theorem isSiteGraph_slideGraph : IsSiteGraph slideGraph := by
  have hS0 := smoothTransition.nonneg
  have hS1 := smoothTransition.le_one
  have hin : ∀ x : ℝ, |x| ≤ 2 → slideGraph x = 3 := fun x hx => by
    rw [slideGraph, smoothTransition.one_of_one_le (by
      rw [one_le_div (by norm_num)]; nlinarith [sq_abs x, abs_nonneg x])]
    norm_num
  refine ⟨contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))), fun x => ?_, fun x hx => ?_,
    fun x hx => by rw [hin x hx, hin 0 (by norm_num)], Or.inl (hin 0 (by norm_num)), fun x => ?_⟩
  · constructor <;> simp only [slideGraph] <;>
      linarith [hS0 ((9 - x ^ 2) / 5), hS1 ((9 - x ^ 2) / 5)]
  · rw [slideGraph, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs x]) (by norm_num))]
    norm_num
  · have h1 : HasDerivAt (fun x : ℝ => (9 - x ^ 2) / 5) (-(2 * x) / 5) x := by
      simpa using (((hasDerivAt_id' x).pow 2).const_sub 9).div_const 5
    have h2 : HasDerivAt slideGraph
        (6 * (deriv smoothTransition ((9 - x ^ 2) / 5) * (-(2 * x) / 5))) x :=
      ((((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp x
        h1).const_mul 6).const_add (-3)
    rw [h2.deriv]
    have := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := (9 - x ^ 2) / 5))
      (sq_nonneg x)
    linarith

/-- The line is a site graph. -/
theorem isSiteGraph_line : IsSiteGraph fun _ => -3 :=
  ⟨contDiff_const, fun _ => ⟨le_rfl, by norm_num⟩, fun _ _ => rfl, fun _ _ => rfl, Or.inr rfl,
    fun _ => by simp⟩

/-- Up to `b` the wall of a tube is zero. -/
theorem tubeWall_eq_zero (hb : b < 1) {u : ℝ} (hu : u ≤ b) : tubeWall b u = 0 :=
  wall_eq_zero (by linarith) hu

/-- Inside the margin a side wall is zero. -/
theorem sideWall_eq_zero {a : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) a) (h : |x| ≤ a - δ) :
    sideWall δ a (x ^ 2) = 0 :=
  wall_eq_zero (pow_lt_pow_left₀ (by linarith [hδ.1]) (by linarith [hδ.2]) two_ne_zero)
    (sq_le_sq' (by linarith [abs_le.1 h]) (by linarith [abs_le.1 h]))

/-- Outside the radius `1 / 2 + δ` the wall about the hole is zero. -/
theorem holeWall_eq_zero (hδ : 0 < δ) {u : ℝ} (h : (1 / 2 + δ) ^ 2 ≤ u) : holeWall δ u = 0 :=
  wall_eq_zero (neg_lt_neg (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero))
    (neg_le_neg h)

/-- Up to `8 - δ` the weight of the ends is zero. -/
theorem endWeight_eq_zero (hδ : δ ∈ Ioo (0 : ℝ) 8) (h : |x| ≤ 8 - δ) : endWeight δ x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (sq_le_sq' (by linarith [abs_le.1 h]) (by linarith [abs_le.1 h])))
    (sub_nonneg.2 (pow_le_pow_left₀ (by linarith [hδ.2]) (by linarith [hδ.1]) 2)))

/-- From `8 - δ / 2` on the weight of the ends is one. -/
theorem endWeight_eq_one (hδ : δ ∈ Ioo (0 : ℝ) 8) (h : 8 - δ / 2 ≤ |x|) : endWeight δ x = 1 := by
  have h1 : (8 - δ / 2) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (by linarith [hδ.2]) h 2
  have h2 : (8 - δ) ^ 2 < (8 - δ / 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith [hδ.1]) (by linarith [hδ.2]) two_ne_zero
  exact smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith)

variable (hP : IsSiteParam δ b L)
include hP

/-- The margins, for the lemmas on the walls. -/
theorem IsSiteParam.margin' : δ ∈ Ioo (0 : ℝ) 1 ∧ δ ∈ Ioo (0 : ℝ) 8 :=
  ⟨⟨hP.margin.1, by linarith [hP.margin.2]⟩, ⟨hP.margin.1, by linarith [hP.margin.2]⟩⟩

/-- A thin tube about a graph meets no wall. -/
theorem siteWalls_near_graph (hg : IsSiteGraph g) (hw : ‖w‖ ^ 2 ≤ b) :
    siteWalls δ b (⟨x, g x + w.re / 8⟩, w.im / 8) = 0 := by
  have hn : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, hP.radius.2]
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hn)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hn)
  have h1 : endWeight δ x * tubeWall b (64 * ((g x + w.re / 8 + 3) ^ 2 + (w.im / 8) ^ 2)) = 0 := by
    rcases le_or_gt |x| (8 - δ) with h | h
    · rw [endWeight_eq_zero hP.margin'.2 h, zero_mul]
    · rw [tubeWall_eq_zero hP.radius.2, mul_zero]
      refine le_of_eq_of_le ?_ hw
      rw [hg.outer x (by linarith [hP.margin.2]), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      ring
  have h2 : sideWall δ 8 ((g x + w.re / 8) ^ 2) = 0 :=
    sideWall_eq_zero hP.margin'.2 (abs_le.2
      ⟨by linarith [hP.margin.2, (hg.mem x).1], by linarith [hP.margin.2, (hg.mem x).2]⟩)
  have h3 : holeWall δ (x ^ 2 + (g x + w.re / 8) ^ 2) = 0 := by
    refine holeWall_eq_zero hP.margin.1 ?_
    rcases le_or_gt (√(x ^ 2 + (g x + w.re / 8) ^ 2)) (9 / 8) with h | h
    · have := (hg.dist_of_radius_le h).2.2.1
      rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at this
      linarith [(Complex.abs_re_le_norm w).trans hn]
    · rw [lt_sqrt (by norm_num)] at h
      nlinarith [hP.margin.1, hP.margin.2]
  have h4 : sideWall δ 1 ((w.im / 8) ^ 2) = 0 :=
    sideWall_eq_zero hP.margin'.1 (abs_le.2
      ⟨by linarith [hP.margin.2], by linarith [hP.margin.2]⟩)
  simp [siteWalls, h1, h2, h3, h4]

/-- Low down a blend is the sum. -/
theorem blend_of_low {R A : ℝ} (h : R ≤ 100 - L) : blend L R A = R + A := by
  rw [blend, forget_eq_zero (by linarith [hP.depth]) (by linarith [hP.depth])]
  ring

/-- In a thin tube about a graph the height is that of the tube less the depth. -/
theorem siteHeight_near_graph (hg : IsSiteGraph g) (hw : ‖w‖ ^ 2 ≤ b) :
    siteHeight g δ b L (⟨x, g x + w.re / 8⟩, w.im / 8) = ‖w‖ ^ 2 - L ∧
      siteBase δ b L (⟨x, g x + w.re / 8⟩, w.im / 8) < 0 := by
  have e : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hb := hP.radius.2
  have hs : siteBase δ b L (⟨x, g x + w.re / 8⟩, w.im / 8) = w.im ^ 2 - L := by
    rw [siteBase, siteWalls_near_graph hP hg hw]
    ring
  have him : w.im ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, by linarith [hP.depth]⟩
  rw [siteHeight, hs, blend_of_low hP (by linarith)]
  rw [shape_eq_of_near_graph hg hb (by show 64 * (g x + w.re / 8 - g x) ^ 2 ≤ b; nlinarith)]
  show _ + 64 * (g x + w.re / 8 - g x) ^ 2 = _
  rw [e]
  ring

/-- In a thin tube about the circle the height is that of the tube less the depth. -/
theorem siteHeight_near_circle (hg : IsSiteGraph g) {s : ℝ} (hw : ‖w‖ ^ 2 ≤ b) :
    siteHeight g δ b L (planarTube s w) = ‖w‖ ^ 2 - L ∧
      siteBase δ b L (planarTube s w) < 0 := by
  have hb := hP.radius.2
  have hn : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  have e : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hn)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hn)
  set z := (planarTube s w).1
  have hz : ‖z‖ = 1 + w.re / 8 := by
    simp only [z, planarTube, Complex.norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_of_pos (by linarith)
  have hzz : z.re ^ 2 + z.im ^ 2 = (1 + w.re / 8) ^ 2 := by
    rw [← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hzr := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
  have hzi := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
  have hδ := hP.margin
  have h2 : (planarTube s w).2 = w.im / 8 := rfl
  have hs : siteBase δ b L (planarTube s w) = w.im ^ 2 - L := by
    rw [siteBase, siteWalls,
      endWeight_eq_zero hP.margin'.2
        (abs_le.2 ⟨by linarith [hzr.1, hδ.2], by linarith [hzr.2, hδ.2]⟩),
      sideWall_eq_zero hP.margin'.2 (abs_le.2 ⟨by linarith [hzi.1, hδ.2],
        by linarith [hzi.2, hδ.2]⟩),
      holeWall_eq_zero hδ.1 (by
        show (1 / 2 + δ) ^ 2 ≤ z.re ^ 2 + z.im ^ 2
        rw [hzz]; exact pow_le_pow_left₀ (by linarith [hδ.1]) (by linarith [hδ.2]) 2),
      h2, sideWall_eq_zero hP.margin'.1 (abs_le.2 ⟨by linarith [hδ.2], by linarith [hδ.2]⟩)]
    ring
  have hr : √(z.re ^ 2 + z.im ^ 2) - 1 = w.re / 8 := by
    rw [hzz, sqrt_sq (by linarith)]; ring
  refine ⟨?_, by nlinarith [hP.depth]⟩
  rw [siteHeight, hs, blend_of_low hP (by nlinarith)]
  rw [shape_eq_of_near_circle hg hb (by show 64 * (√(z.re ^ 2 + z.im ^ 2) - 1) ^ 2 ≤ b
                                        rw [hr]; nlinarith)]
  show _ + 64 * (√(z.re ^ 2 + z.im ^ 2) - 1) ^ 2 = _
  rw [hr, e]
  ring

omit hP in
/-- The points of the region of a slide are off the origin, in the square and in the layer. -/
theorem slideDomain_bounds (hz : z ∈ slideDomain) :
    |z.1.re| < 8 ∧ |z.1.im| < 8 ∧ |z.2| < 1 ∧ 1 / 2 < √(z.1.re ^ 2 + z.1.im ^ 2) := by
  refine ⟨hz.2.1, hz.2.2.1, hz.2.2.2, ?_⟩
  have h := hz.1
  rwa [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq] at h

/-- In the region of a slide the shape is deep. -/
theorem isDeep_shape (hg : IsSiteGraph g) (hz : z ∈ slideDomain) :
    IsDeep L (shape g b z.1.re z.1.im) := by
  obtain ⟨hx, hy, -⟩ := slideDomain_bounds hz
  have := shape_mem hg hP.radius.2 hx.le hy.le
  exact hP.deep _ this.1 this.2

omit hP in
/-- The base is smooth. -/
theorem contDiff_siteBase (δ b L : ℝ) : ContDiff ℝ ∞ (siteBase δ b L) := by
  have hx : ContDiff ℝ ∞ fun z : ℂ × ℝ => z.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ fun z : ℂ × ℝ => z.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun z : ℂ × ℝ => z.2 := contDiff_snd
  exact (contDiff_const.mul (ht.pow 2)).add (contDiff_const.mul ((contDiff_const.mul
    (((((smoothTransition.contDiff.comp (((hx.pow 2).sub contDiff_const).div_const _)).mul
      ((contDiff_wall _ _).comp (contDiff_const.mul (((hy.add contDiff_const).pow 2).add
        (ht.pow 2))))).add ((contDiff_wall _ _).comp (hy.pow 2))).add
      ((contDiff_wall _ _).comp ((hx.pow 2).add (hy.pow 2)).neg)).add
      ((contDiff_wall _ _).comp (ht.pow 2)))).sub contDiff_const))

omit hP in
/-- The shape is smooth in the region of a slide. -/
theorem contDiffAt_shape_re_im (hg : IsSiteGraph g) (hz : z ∈ slideDomain) (b : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℂ × ℝ => shape g b z.1.re z.1.im) z := by
  have h : ContDiff ℝ ∞ fun z : ℂ × ℝ => (z.1.re, z.1.im) :=
    (Complex.reCLM.contDiff.comp contDiff_fst).prodMk (Complex.imCLM.contDiff.comp contDiff_fst)
  have hp : 0 < z.1.re ^ 2 + z.1.im ^ 2 := by
    have := (slideDomain_bounds hz).2.2.2
    rw [lt_sqrt (by norm_num)] at this
    linarith
  exact (contDiffAt_shape hg (p := (z.1.re, z.1.im)) hp b).comp z h.contDiffAt

/-- A point is inside the margins or the base is positive. -/
theorem bounds_of_siteBase_nonpos (h : siteBase δ b L z ≤ 0) :
    |z.1.im| < 8 - δ / 2 ∧ |z.2| < 1 - δ / 2 ∧ (1 / 2 + δ / 2) ^ 2 < z.1.re ^ 2 + z.1.im ^ 2 ∧
      (|z.1.re| < 8 - δ / 2 ∨ 64 * ((z.1.im + 3) ^ 2 + z.2 ^ 2) < (1 + b) / 2) := by
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  have hW : siteWalls δ b z < 1 := by
    by_contra! hge
    have : L * 1 ≤ L * (2 * siteWalls δ b z - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [hP.depth])
    rw [siteBase] at h
    linarith [hP.depth, sq_nonneg z.2]
  have h1 : 0 ≤ endWeight δ z.1.re * tubeWall b (64 * ((z.1.im + 3) ^ 2 + z.2 ^ 2)) :=
    mul_nonneg (smoothTransition.nonneg _) (wall_nonneg _ _ _)
  have h2 : 0 ≤ sideWall δ 8 (z.1.im ^ 2) := wall_nonneg _ _ _
  have h3 : 0 ≤ holeWall δ (z.1.re ^ 2 + z.1.im ^ 2) := wall_nonneg _ _ _
  have h4 : 0 ≤ sideWall δ 1 (z.2 ^ 2) := wall_nonneg _ _ _
  rw [siteWalls] at hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hc
    have : 1 ≤ sideWall δ 8 (z.1.im ^ 2) := one_le_wall
      (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
      (by rw [← sq_abs z.1.im]; exact pow_le_pow_left₀ (by linarith) hc 2)
    linarith
  · by_contra! hc
    have : 1 ≤ sideWall δ 1 (z.2 ^ 2) := one_le_wall
      (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
      (by rw [← sq_abs z.2]; exact pow_le_pow_left₀ (by linarith) hc 2)
    linarith
  · by_contra! hc
    have : 1 ≤ holeWall δ (z.1.re ^ 2 + z.1.im ^ 2) := one_le_wall
      (neg_lt_neg (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)) (neg_le_neg hc)
    linarith
  · by_contra! hc
    have : 1 ≤ tubeWall b (64 * ((z.1.im + 3) ^ 2 + z.2 ^ 2)) :=
      one_le_wall (by linarith [hP.radius.2]) hc.2
    rw [endWeight_eq_one hP.margin'.2 hc.1, one_mul] at hW h1
    linarith

/-- At the ends of the tube which is slid the site agrees with the tube. -/
theorem site_eq_out (hg : IsSiteGraph g) (hx : 8 - δ / 2 ≤ |x|) (hw : ‖w‖ ≤ 1) :
    siteBase δ b L (⟨x, -3 + w.re / 8⟩, w.im / 8) = outBase b L w ∧
      shape g b x (-3 + w.re / 8) = w.re ^ 2 := by
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  refine ⟨?_, ?_⟩
  · rw [siteBase, siteWalls, endWeight_eq_one hP.margin'.2 hx,
      sideWall_eq_zero hP.margin'.2 (abs_le.2 ⟨by show _ ≤ -3 + w.re / 8; linarith,
        by show -3 + w.re / 8 ≤ _; linarith⟩),
      holeWall_eq_zero hδ0 (by
        show (1 / 2 + δ) ^ 2 ≤ x ^ 2 + (-3 + w.re / 8) ^ 2
        nlinarith [sq_abs x]),
      sideWall_eq_zero hP.margin'.1 (abs_le.2 ⟨by linarith, by linarith⟩), outBase,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    show 64 * (w.im / 8) ^ 2 +
      L * (2 * (1 * tubeWall b (64 * ((-3 + w.re / 8 + 3) ^ 2 + (w.im / 8) ^ 2)) + 0 + 0 + 0) - 1)
        = _
    ring_nf
  · rw [shape_eq_of_far hg (by linarith)]
    ring

/-- At a critical point of the height the layer coordinate is zero. -/
theorem layer_eq_zero_of_critical (hg : IsSiteGraph g) (hz : z ∈ slideDomain)
    (hd : HasFDerivAt (siteHeight g δ b L) (0 : ℂ × ℝ →L[ℝ] ℝ) z) : z.2 = 0 := by
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  by_contra ht
  have hl : HasDerivAt (fun s : ℝ => siteHeight g δ b L (z.1, s)) 0 z.2 :=
    (hd.comp_hasDerivAt_of_eq z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl).congr_deriv (by simp)
  set u := 64 * ((z.1.im + 3) ^ 2 + z.2 ^ 2)
  set η' := deriv (wall b ((1 + b) / 2)) u
  set τ' := deriv (wall ((1 - δ) ^ 2) ((1 - δ / 2) ^ 2)) (z.2 ^ 2)
  have hu : HasDerivAt (fun s : ℝ => 64 * ((z.1.im + 3) ^ 2 + s ^ 2)) (128 * z.2) z.2 :=
    ((((hasDerivAt_id' z.2).pow 2).const_add _).const_mul 64).congr_deriv (by simp; ring)
  have hbase : HasDerivAt (fun s : ℝ => siteBase δ b L (z.1, s))
      (z.2 * (128 + 2 * L * (128 * (endWeight δ z.1.re * η') + 2 * τ'))) z.2 :=
    (((hasDerivAt_id' z.2).pow 2).const_mul 64).add
      (((((((hasDerivAt_wall _ _ u).comp z.2 hu).const_mul (endWeight δ z.1.re)).add_const
        (sideWall δ 8 (z.1.im ^ 2))).add_const (holeWall δ (z.1.re ^ 2 + z.1.im ^ 2))).add
        ((hasDerivAt_wall _ _ (z.2 ^ 2)).comp z.2 ((hasDerivAt_id' z.2).pow 2))).const_mul 2
        |>.sub_const 1 |>.const_mul L) |>.congr_deriv (by simp [η', τ']; ring)
  have h := hl.unique (hasDerivAt_blend L hbase (hasDerivAt_const z.2 (shape g b z.1.re z.1.im)))
  have hA := isDeep_shape hP hg hz
  have hη : 0 ≤ endWeight δ z.1.re * η' :=
    mul_nonneg (smoothTransition.nonneg _) (deriv_wall_nonneg (by linarith [hP.radius.2]))
  have hτ : 0 ≤ τ' :=
    deriv_wall_nonneg (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  have hL : 0 ≤ 2 * L := by linarith [hP.depth]
  have h1 := sub_pos.2 (hA.2.2 (siteBase δ b L z))
  have h2 : 0 < 128 + 2 * L * (128 * (endWeight δ z.1.re * η') + 2 * τ') := by positivity
  simp only [mul_zero, add_zero] at h
  exact (mul_ne_zero h1.ne' (mul_ne_zero ht h2.ne')) h.symm

/-- Near the circle the height is critical only on the circle. -/
theorem norm_eq_one_of_critical (hg : IsSiteGraph g) (hz : z ∈ slideDomain) (ht : z.2 = 0)
    (hd : HasFDerivAt (siteHeight g δ b L) (0 : ℂ × ℝ →L[ℝ] ℝ) z)
    (hr : √(z.1.re ^ 2 + z.1.im ^ 2) < 9 / 8) : √(z.1.re ^ 2 + z.1.im ^ 2) = 1 := by
  by_contra hq
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  obtain ⟨-, -, -, hr0⟩ := slideDomain_bounds hz
  set x := z.1.re
  set y := z.1.im
  set r := √(x ^ 2 + y ^ 2)
  obtain ⟨d, hd', hqd⟩ := exists_hasDerivAt_shape_radial hg hP.radius.2 hr0 hr hq
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt (by positivity)
  have hev : (fun s : ℝ => siteBase δ b L (s • z.1, (0 : ℝ))) =ᶠ[𝓝 1]
      fun s => L * (2 * holeWall δ (s ^ 2 * r ^ 2) - 1) := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 1, |s| * r < 9 / 8 :=
      ((continuous_abs.mul continuous_const).tendsto' _ _ (by simp only [Pi.mul_apply, abs_one, one_mul]; rfl)).eventually
        (eventually_lt_nhds hr)
    filter_upwards [h1] with s hs
    have hsx : |s * x| ≤ |s| * r := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_sqrt (by nlinarith)) (abs_nonneg s)
    have hsy : |s * y| ≤ |s| * r := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_sqrt (by nlinarith)) (abs_nonneg s)
    simp only [siteBase, siteWalls, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [endWeight_eq_zero hP.margin'.2 (x := s * x) (by linarith),
      sideWall_eq_zero hP.margin'.2 (x := s * y) (by linarith),
      sideWall_eq_zero hP.margin'.1 (x := 0) (by simp; linarith), hr2]
    simp only [x, y]
    ring_nf
  set H := deriv (wall (-(1 / 2 + δ) ^ 2) (-(1 / 2 + δ / 2) ^ 2)) (-r ^ 2)
  have hbase : HasDerivAt (fun s : ℝ => siteBase δ b L (s • z.1, (0 : ℝ)))
      (2 * L * (H * -(2 * r ^ 2))) 1 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have := ((((hasDerivAt_wall (-(1 / 2 + δ) ^ 2) (-(1 / 2 + δ / 2) ^ 2) (-r ^ 2)).comp_of_eq (1 : ℝ)
      (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (r ^ 2)).neg (by simp)).const_mul 2).sub_const
        1).const_mul L
    exact this.congr_deriv (by simp [H]; ring)
  have hl : HasDerivAt (fun s : ℝ => siteHeight g δ b L (s • z.1, (0 : ℝ))) 0 1 :=
    (hd.comp_hasDerivAt_of_eq (1 : ℝ)
      (((hasDerivAt_id' (1 : ℝ)).smul_const z.1).prodMk (hasDerivAt_const (1 : ℝ) (0 : ℝ)))
      (by ext <;> simp [ht])).congr_deriv (by simp)
  have hsh : HasDerivAt (fun s : ℝ => shape g b (s • z.1).re (s • z.1).im) d 1 := by
    simpa [x, y] using hd'
  have h := hl.unique (hasDerivAt_blend L hbase hsh)
  simp only [one_smul] at h
  have hL : 0 < L := by linarith [hP.depth]
  have hcd : -(1 / 2 + δ) ^ 2 < -(1 / 2 + δ / 2) ^ 2 :=
    neg_lt_neg (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  have hH : 0 ≤ H := deriv_wall_nonneg hcd
  have hH1 : 1 < r → H = 0 := fun h1 => deriv_wall_eq_zero (wall_eq_zero hcd
    (neg_le_neg (pow_le_pow_left₀ (by linarith) (by linarith) 2)))
  have hf : 0 ≤ (r - 1) * (2 * L * (H * -(2 * r ^ 2))) := by
    rcases lt_or_gt_of_ne hq with h1 | h1
    · have := mul_nonneg (mul_nonneg hL.le hH) (sq_nonneg r)
      nlinarith
    · simp [hH1 h1]
  have hhigh : -3 * L / 4 < siteBase δ b L (z.1, 0) → 0 < (r - 1) * (2 * L * (H * -(2 * r ^ 2))) :=
    fun hh => by
      have e := hev.eq_of_nhds
      simp only [one_smul, one_pow, one_mul] at e
      rw [e] at hh
      have hpos : 0 < holeWall δ (r ^ 2) := by
        by_contra! hle
        have : holeWall δ (r ^ 2) = 0 := le_antisymm hle (wall_nonneg _ _ _)
        rw [this] at hh
        linarith
      have hr1 : r < 1 := by
        by_contra! h1
        exact hpos.ne' (holeWall_eq_zero hδ0 (pow_le_pow_left₀ (by linarith) (by linarith) 2))
      have := deriv_wall_pos hcd hpos
      have h3 : 0 < (1 - r) * (2 * L * (H * (2 * r ^ 2))) := by
        have : 0 < r := by linarith
        have : 0 < 1 - r := by linarith
        positivity
      linarith
  have := deriv_blend_pos hL (isDeep_shape hP hg hz) hf hqd hhigh
  rw [show (1 - deriv (forget L) (siteBase δ b L (z.1, 0)) * shape g b x y) *
      ((r - 1) * (2 * L * (H * -(2 * r ^ 2)))) +
      (1 - forget L (siteBase δ b L (z.1, 0))) * ((r - 1) * d) = (r - 1) * 0 by
    simp only [x, y]
    linear_combination -(r - 1) * h] at this
  simp at this

/-- Away from the circle the height increases vertically away from the graph, except possibly
for `|x| < 3` and `|y| ≤ 7 / 2` outside the strip about the graph. -/
theorem eq_graph_of_critical (hg : IsSiteGraph g) (hz : z ∈ slideDomain) (ht : z.2 = 0)
    (hd : HasFDerivAt (siteHeight g δ b L) (0 : ℂ × ℝ →L[ℝ] ℝ) z)
    (hr : 9 / 8 < √(z.1.re ^ 2 + z.1.im ^ 2))
    (hcase : 3 ≤ |z.1.re| ∨ 7 / 2 < |z.1.im| ∨ 64 * (z.1.im - g z.1.re) ^ 2 < 1) :
    z.1.im = g z.1.re := by
  by_contra hσ'
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  obtain ⟨hx8, hy8, -, -⟩ := slideDomain_bounds hz
  set x := z.1.re
  set y := z.1.im
  set σ := y - g x
  have hσ : σ ≠ 0 := sub_ne_zero.2 hσ'
  have hgm := hg.mem x
  set m := x ^ 2 + y ^ 2 - 1
  have hm : 0 < m := by
    have := lt_sqrt (show (0 : ℝ) ≤ 9 / 8 by norm_num) |>.1 hr
    simp only [m]; linarith
  have hkm : 0 < m + 2 * y * σ ∧ (64 * σ ^ 2 < 1 → 8 ≤ m ^ 2) := by
    rcases hcase with h | h | h
    · have hx9 : 9 ≤ x ^ 2 := by nlinarith [sq_abs x]
      rw [show σ = y + 3 by simp [σ, hg.outer x h]]
      constructor
      · simp only [m]; nlinarith [sq_nonneg (y + 1)]
      · intro _; simp only [m]; nlinarith
    · have hy2 : 49 / 4 < y ^ 2 := by nlinarith [sq_abs y]
      have : 0 < y * σ := by
        rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy] at h
          exact mul_pos (by linarith) (by simp only [σ]; linarith [hgm.2])
        · rw [abs_of_neg hy] at h
          exact mul_pos_of_neg_of_neg hy (by simp only [σ]; linarith [hgm.1])
      constructor
      · linarith
      · intro _; simp only [m]; nlinarith
    · have hσ8 : |σ| < 1 / 8 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
      have hσ' := abs_lt.1 hσ8
      have hm3 : 3 + y ^ 2 / 4 ≤ m := by
        rcases le_or_gt |x| 2 with hx | hx
        · have : 8 ≤ y ^ 2 := by
            rcases hg.centre with e | e <;> simp only [σ, hg.inner x hx, e] at hσ' <;> nlinarith
          simp only [m]; nlinarith [sq_nonneg x]
        · simp only [m]; nlinarith [sq_abs x]
      have h2 : |2 * y * σ| ≤ y ^ 2 / 4 + 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (y - σ * 4), sq_nonneg (y + σ * 4)]
      constructor
      · linarith [(abs_le.1 h2).1]
      · intro _; nlinarith
  obtain ⟨d, hd', hσd⟩ := exists_hasDerivAt_shape_vertical hP.radius.2 hr hσ hm hkm.1 hkm.2
  have hev : (fun η : ℝ => siteBase δ b L (⟨x, η⟩, 0)) =ᶠ[𝓝 y] fun η =>
      L * (2 * (endWeight δ x * tubeWall b (64 * (η + 3) ^ 2) + sideWall δ 8 (η ^ 2)) - 1) := by
    have h1 : ∀ᶠ η : ℝ in 𝓝 y, (1 / 2 + δ) ^ 2 ≤ x ^ 2 + η ^ 2 := by
      refine ((by fun_prop : Continuous fun η : ℝ => x ^ 2 + η ^ 2).continuousAt.eventually
        (eventually_gt_nhds ?_)).mono fun η h => h.le
      have := lt_sqrt (show (0 : ℝ) ≤ 9 / 8 by norm_num) |>.1 hr
      nlinarith
    filter_upwards [h1] with η hη
    simp only [siteBase, siteWalls]
    rw [holeWall_eq_zero hδ0 hη, sideWall_eq_zero hP.margin'.1 (x := 0) (by simp; linarith)]
    ring_nf
  set η' := deriv (wall b ((1 + b) / 2)) (64 * (y + 3) ^ 2)
  set S' := deriv (wall ((8 - δ) ^ 2) ((8 - δ / 2) ^ 2)) (y ^ 2)
  have hbase : HasDerivAt (fun η : ℝ => siteBase δ b L (⟨x, η⟩, 0))
      (2 * L * (endWeight δ x * (η' * (128 * (y + 3))) + S' * (2 * y))) y := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have := ((((((hasDerivAt_wall b ((1 + b) / 2) _).comp y
      ((((hasDerivAt_id' y).add_const 3).pow 2).const_mul 64)).const_mul (endWeight δ x)).add
      ((hasDerivAt_wall ((8 - δ) ^ 2) ((8 - δ / 2) ^ 2) (y ^ 2)).comp y ((hasDerivAt_id' y).pow 2))).const_mul 2).sub_const
        1).const_mul L
    exact this.congr_deriv (by simp [η', S']; ring)
  have hl : HasDerivAt (fun η : ℝ => siteHeight g δ b L (⟨x, η⟩, 0)) 0 y := by
    have hc : HasDerivAt (fun η : ℝ => ((⟨x, η⟩ : ℂ), (0 : ℝ))) (Complex.I, 0) y := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const y (0 : ℝ))
      have : HasDerivAt (fun η : ℝ => (x : ℂ) + η • Complex.I) Complex.I y := by
        simpa using ((hasDerivAt_id' y).smul_const Complex.I).const_add (x : ℂ)
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun η => by
        apply Complex.ext <;> simp)
    exact (hd.comp_hasDerivAt_of_eq y hc (by ext <;> simp [ht, x, y])).congr_deriv (by simp)
  have h := hl.unique (hasDerivAt_blend L hbase hd')
  have hL : 0 < L := by linarith [hP.depth]
  have hb : b < (1 + b) / 2 := by linarith [hP.radius.2]
  have hcd : (8 - δ) ^ 2 < (8 - δ / 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have hη0 : 0 ≤ η' := deriv_wall_nonneg hb
  have hS0 : 0 ≤ S' := deriv_wall_nonneg hcd
  have hy7 : 0 < sideWall δ 8 (y ^ 2) → 0 < y * σ := fun hp => by
    have h7 : 7 < |y| := by
      by_contra! h7
      exact hp.ne' (sideWall_eq_zero hP.margin'.2 (by linarith))
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h7
      exact mul_pos (by linarith) (by simp only [σ]; linarith [hgm.2])
    · rw [abs_of_neg hy] at h7
      exact mul_pos_of_neg_of_neg hy (by simp only [σ]; linarith [hgm.1])
  have hend : endWeight δ x ≠ 0 → σ = y + 3 := fun hp => by
    have h7 : 7 < |x| := by
      by_contra! h7
      exact hp (endWeight_eq_zero hP.margin'.2 (by linarith))
    simp [σ, hg.outer x (by linarith)]
  have hS : 0 ≤ S' * (2 * (y * σ)) := by
    rcases (show 0 ≤ sideWall δ 8 (y ^ 2) from wall_nonneg _ _ _).eq_or_lt with e | e
    · rw [show S' = 0 from deriv_wall_eq_zero e.symm, zero_mul]
    · exact mul_nonneg hS0 (by linarith [hy7 e])
  have hE : 0 ≤ endWeight δ x * (η' * (128 * ((y + 3) * σ))) := by
    by_cases e : endWeight δ x = 0
    · simp [e]
    · rw [← hend e]
      exact mul_nonneg (smoothTransition.nonneg _)
        (mul_nonneg hη0 (mul_nonneg (by norm_num) (mul_self_nonneg σ)))
  set f' := σ * (2 * L * (endWeight δ x * (η' * (128 * (y + 3))) + S' * (2 * y)))
  have ef : f' = 2 * L * (endWeight δ x * (η' * (128 * ((y + 3) * σ))) + S' * (2 * (y * σ))) := by
    simp only [f']; ring
  have hf : 0 ≤ f' := by rw [ef]; positivity
  have hhigh : -3 * L / 4 < siteBase δ b L (⟨x, y⟩, 0) → 0 < f' := fun hh => by
    rw [hev.eq_of_nhds] at hh
    have hw : 0 < endWeight δ x * tubeWall b (64 * (y + 3) ^ 2) ∨ 0 < sideWall δ 8 (y ^ 2) := by
      by_contra! hc
      have : L * (2 * (endWeight δ x * tubeWall b (64 * (y + 3) ^ 2) + sideWall δ 8 (y ^ 2)) - 1)
          ≤ L * (-1) := mul_le_mul_of_nonneg_left (by linarith) hL.le
      linarith
    rw [ef]
    refine mul_pos (by positivity) ?_
    rcases hw with hw | hw
    · have hw0 := pos_of_mul_pos_left hw (wall_nonneg _ _ _)
      have hη : 0 < η' := deriv_wall_pos hb (pos_of_mul_pos_right hw hw0.le)
      refine add_pos_of_pos_of_nonneg ?_ hS
      rw [← hend hw0.ne']
      exact mul_pos hw0 (mul_pos hη (mul_pos (by norm_num) (mul_self_pos.2 hσ)))
    · have : 0 < S' := deriv_wall_pos hcd hw
      exact add_pos_of_nonneg_of_pos hE (mul_pos this (by linarith [hy7 hw]))
  have := deriv_blend_pos hL (isDeep_shape hP hg hz) hf hσd hhigh
  rw [show (1 - deriv (forget L) (siteBase δ b L (⟨x, y⟩, 0)) * shape g b z.1.re z.1.im) * f' +
      (1 - forget L (siteBase δ b L (⟨x, y⟩, 0))) * (σ * d) = σ * 0 by
    simp only [f', x]
    linear_combination -σ * h] at this
  simp at this

/-- In the middle, off both curves, the height is the shape less the depth. -/
theorem eventually_siteBase_middle (hx : |z.1.re| < 3) (hy : |z.1.im| ≤ 7 / 2)
    (ht : |z.2| < 1 / 2) (hr : 1 < √(z.1.re ^ 2 + z.1.im ^ 2)) :
    ∀ᶠ v in 𝓝 z, siteBase δ b L v = 64 * v.2 ^ 2 - L ∧ |v.2| < 1 / 2 := by
  obtain ⟨hδ0, hδ1⟩ := hP.margin
  have h1 : ∀ᶠ v in 𝓝 z, |v.1.re| < 3 ∧ |v.1.im| < 4 ∧ |v.2| < 1 / 2 ∧
      1 < v.1.re ^ 2 + v.1.im ^ 2 := by
    have c1 : Continuous fun v : ℂ × ℝ => |v.1.re| := by fun_prop
    have c2 : Continuous fun v : ℂ × ℝ => |v.1.im| := by fun_prop
    have c3 : Continuous fun v : ℂ × ℝ => |v.2| := by fun_prop
    have c4 : Continuous fun v : ℂ × ℝ => v.1.re ^ 2 + v.1.im ^ 2 := by fun_prop
    rw [lt_sqrt zero_le_one, one_pow] at hr
    filter_upwards [c1.continuousAt.eventually (eventually_lt_nhds hx),
      c2.continuousAt.eventually (eventually_lt_nhds (show |z.1.im| < 4 by linarith)),
      c3.continuousAt.eventually (eventually_lt_nhds ht),
      c4.continuousAt.eventually (eventually_gt_nhds hr)] with v a c d e
    exact ⟨a, c, d, e⟩
  filter_upwards [h1] with v ⟨a, c, d, e⟩
  refine ⟨?_, d⟩
  rw [siteBase, siteWalls, endWeight_eq_zero hP.margin'.2 (by linarith),
    sideWall_eq_zero hP.margin'.2 (by linarith), holeWall_eq_zero hδ0 (by nlinarith),
    sideWall_eq_zero hP.margin'.1 (by linarith)]
  ring

/-- The critical points of the height: on the graph, on the circle, or a saddle on the axis. -/
theorem critical_siteHeight (hg : IsSiteGraph g) (hz : z ∈ slideDomain)
    (hd : HasFDerivAt (siteHeight g δ b L) (0 : ℂ × ℝ →L[ℝ] ℝ) z) :
    z.2 = 0 ∧ (z.1.im = g z.1.re ∨ √(z.1.re ^ 2 + z.1.im ^ 2) = 1 ∨
      (z.1.re = 0 ∧ 3 * z.1.im ^ 2 - 2 * g 0 * z.1.im - 1 = 0 ∧ 1 < |z.1.im| ∧
        |z.1.im| ≤ 7 / 2 ∧ 1 ≤ 64 * (z.1.im - g 0) ^ 2 ∧ 1 ≤ 64 * (|z.1.im| - 1) ^ 2)) := by
  have ht := layer_eq_zero_of_critical hP hg hz hd
  refine ⟨ht, ?_⟩
  set x := z.1.re with hxdef
  set y := z.1.im with hydef
  set r := √(x ^ 2 + y ^ 2) with hrdef
  rcases lt_or_ge r (9 / 8) with hr | hr
  · exact Or.inr (Or.inl (norm_eq_one_of_critical hP hg hz ht hd hr))
  by_cases hcase : 3 ≤ |x| ∨ 7 / 2 < |y| ∨ 64 * (y - g x) ^ 2 < 1
  · rcases hr.eq_or_lt with hr' | hr'
    · exfalso
      obtain ⟨hx2, hgx, hσ, hy⟩ := hg.dist_of_radius_le hr'.ge
      rcases hcase with h | h | h
      · linarith
      · linarith
      · nlinarith [sq_abs (y - g x)]
    · exact Or.inl (eq_graph_of_critical hP hg hz ht hd hr' hcase)
  push Not at hcase
  obtain ⟨hx, hy, hσ⟩ := hcase
  have hev : ∀ᶠ v in 𝓝 z, siteHeight g δ b L v = 64 * v.2 ^ 2 - L + shape g b v.1.re v.1.im := by
    filter_upwards [eventually_siteBase_middle hP hx hy (by rw [ht]; norm_num) (by linarith)]
      with v ⟨e, hv⟩
    rw [siteHeight, e, blend_of_low hP (by nlinarith [sq_abs v.2, abs_nonneg v.2])]
  have hA := (contDiffAt_shape_re_im hg hz b).differentiableAt (by simp)
  have key : ∀ {c : ℝ → ℂ} {c' : ℂ} {s : ℝ}, HasDerivAt c c' s → c s = z.1 →
      HasDerivAt (fun u => shape g b (c u).re (c u).im) 0 s := by
    intro c c' s hc hs
    have hcc : HasDerivAt (fun u => (c u, z.2)) (c', 0) s := hc.prodMk (hasDerivAt_const s z.2)
    have h1 : HasDerivAt (fun u => siteHeight g δ b L (c u, z.2)) 0 s :=
      (hd.comp_hasDerivAt_of_eq s hcc (by rw [hs])).congr_deriv (by simp)
    have hl : Tendsto (fun u => (c u, z.2)) (𝓝 s) (𝓝 z) := by
      simpa [hs] using hcc.continuousAt.tendsto
    have h2 : HasDerivAt (fun u => 64 * z.2 ^ 2 - L + shape g b (c u).re (c u).im) 0 s :=
      h1.congr_of_eventuallyEq ((hl.eventually hev).mono fun u hu => hu.symm)
    simpa using h2.sub_const (64 * z.2 ^ 2 - L)
  have hX : HasDerivAt (fun u : ℝ => (u : ℂ) + y • Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y • Complex.I)
  have hY : HasDerivAt (fun u : ℝ => (x : ℂ) + u • Complex.I) Complex.I y := by
    simpa using ((hasDerivAt_id' y).smul_const Complex.I).const_add (x : ℂ)
  have dx : HasDerivAt (fun u => shape g b u y) 0 x := by
    simpa using key hX (by apply Complex.ext <;> simp [hxdef, hydef])
  have dy : HasDerivAt (fun u => shape g b x u) 0 y := by
    simpa using key hY (by apply Complex.ext <;> simp [hxdef, hydef])
  have hq : 1 ≤ 64 * (r - 1) ^ 2 := by nlinarith
  obtain ⟨hx0, heq⟩ := eq_saddle_of_shape hg hP.radius.2 hx hσ hq (by linarith) dx dy
  have hry : r = |y| := by rw [hrdef, hx0]; simp [sqrt_sq_eq_abs]
  rw [hx0] at hσ
  rw [hry] at hq hr
  exact Or.inr (Or.inr ⟨hx0, heq, by linarith, hy, hσ, hq⟩)

omit hP in
/-- The base in a tube is smooth. -/
theorem contDiff_outBase (b L : ℝ) : ContDiff ℝ ∞ (outBase b L) :=
  (Complex.imCLM.contDiff.pow 2).add (contDiff_const.mul ((contDiff_const.mul
    ((contDiff_wall _ _).comp (contDiff_norm_sq ℝ))).sub contDiff_const))

/-- Where the base in a tube is not positive one is inside the wall. -/
theorem norm_sq_lt_of_outBase_nonpos (h : outBase b L w ≤ 0) : ‖w‖ ^ 2 < (1 + b) / 2 := by
  by_contra! hc
  have h1 : 1 ≤ tubeWall b (‖w‖ ^ 2) := one_le_wall (by linarith [hP.radius.2]) hc
  have : L * 1 ≤ L * (2 * tubeWall b (‖w‖ ^ 2) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [hP.depth])
  rw [outBase] at h
  linarith [hP.depth, sq_nonneg w.im]

/-- In a thin tube the height is that of the tube less the depth. -/
theorem outHeight_of_le (hw : ‖w‖ ^ 2 ≤ b) :
    outHeight b L w = ‖w‖ ^ 2 - L ∧ outBase b L w < 0 := by
  have e : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hb := hP.radius.2
  have hs : outBase b L w = w.im ^ 2 - L := by
    rw [outBase, tubeWall_eq_zero hb hw]; ring
  refine ⟨?_, by nlinarith [hP.depth]⟩
  rw [outHeight, hs, blend_of_low hP (by nlinarith), e]
  ring

/-- In a tube the height is critical only on the core. -/
theorem eq_zero_of_critical_outHeight (hw : ‖w‖ ≤ 1)
    (hd : HasFDerivAt (outHeight b L) (0 : ℂ →L[ℝ] ℝ) w) : w = 0 := by
  by_contra hw0
  have e : ∀ s : ℝ, ‖s • w‖ ^ 2 = s ^ 2 * ‖w‖ ^ 2 := fun s => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  set W := deriv (wall b ((1 + b) / 2)) (‖w‖ ^ 2)
  have hbase : HasDerivAt (fun s : ℝ => outBase b L (s • w))
      (2 * w.im ^ 2 + 2 * L * (W * (2 * ‖w‖ ^ 2))) 1 := by
    have := (((hasDerivAt_id' (1 : ℝ)).mul_const w.im).pow 2).add
      (((((hasDerivAt_wall b ((1 + b) / 2) (‖w‖ ^ 2)).comp_of_eq (1 : ℝ)
        (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (‖w‖ ^ 2)) (by simp)).const_mul 2).sub_const
          1).const_mul L)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv
      (by simp [W]; ring)
    simp only [outBase, tubeWall, e, Complex.smul_im, smul_eq_mul, Pi.add_apply, Pi.pow_apply,
      Function.comp_apply]
  have hre : HasDerivAt (fun s : ℝ => (s • w).re ^ 2) (2 * w.re ^ 2) 1 := by
    have := ((hasDerivAt_id' (1 : ℝ)).mul_const w.re).pow 2
    exact (this.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)).congr_deriv
      (by simp; ring)
  have hl : HasDerivAt (fun s : ℝ => outHeight b L (s • w)) 0 1 :=
    (hd.comp_hasDerivAt_of_eq (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const w)
      (by simp)).congr_deriv (by simp)
  have h := hl.unique (hasDerivAt_blend L hbase hre)
  simp only [one_smul] at h
  have hL : 0 < L := by linarith [hP.depth]
  have hb : b < (1 + b) / 2 := by linarith [hP.radius.2]
  have hre1 : w.re ^ 2 ≤ 1 := by
    nlinarith [sq_abs w.re, Complex.abs_re_le_norm w, abs_nonneg w.re]
  have hA : IsDeep L (w.re ^ 2) := hP.deep _ (sq_nonneg _) (by linarith)
  have hn : 0 < ‖w‖ ^ 2 := by positivity
  have hW0 : 0 ≤ W := deriv_wall_nonneg hb
  have h1 : 0 < 1 - deriv (forget L) (outBase b L w) * w.re ^ 2 := sub_pos.2 (hA.2.2 _)
  rcases eq_or_lt_of_le (sub_nonneg.2 (smoothTransition.le_one _) :
      0 ≤ 1 - forget L (outBase b L w)) with hc | hc
  · have hpos : 0 < tubeWall b (‖w‖ ^ 2) := by
      by_contra! hle
      have : tubeWall b (‖w‖ ^ 2) = 0 := le_antisymm hle (wall_nonneg _ _ _)
      have hlow : outBase b L w ≤ 1 - L := by
        rw [outBase, this]
        nlinarith [sq_abs w.im, Complex.abs_im_le_norm w, abs_nonneg w.im]
      rw [forget_eq_zero hL (by linarith [hP.depth])] at hc
      norm_num at hc
    have : 0 < W := deriv_wall_pos hb hpos
    rw [← hc] at h
    have : 0 < 2 * w.im ^ 2 + 2 * L * (W * (2 * ‖w‖ ^ 2)) := by positivity
    nlinarith [mul_pos h1 this]
  · rcases eq_or_ne w.re 0 with hre0 | hre0
    · have him : w.im ≠ 0 := fun h' => hw0 (Complex.ext hre0 h')
      have : 0 < 2 * w.im ^ 2 + 2 * L * (W * (2 * ‖w‖ ^ 2)) := by positivity
      rw [hre0] at h h1
      nlinarith [mul_pos h1 this]
    · have : 0 < (1 - forget L (outBase b L w)) * (2 * w.re ^ 2) := by positivity
      have : 0 ≤ 2 * w.im ^ 2 + 2 * L * (W * (2 * ‖w‖ ^ 2)) := by positivity
      nlinarith [mul_nonneg h1.le this]

end HandleCalculus.Site

end

/-
Normal coordinates of the quotient map of four-space at the points of facets.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.SquareNear
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Symmetry
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# Facets

At a point with two coordinates equal to zero the quotient map is the square of a complex
coordinate, up to smooth coordinates.  The square is exact, as the height and the difference of the
two levels are the parts of one complex square.

## Main results

* `GaugeAnalysis.TetrahedralCone.isSquareNear_facet`
-/

open Finset Function Filter InstantonWeb InstantonWeb.FlatModel StatementNotions.ConicalBifold
open scoped Manifold ContDiff Topology
open FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

variable {a : Fin 4 → ℝ} {v x w : Coord 4}

/-- The sum of the products of pairs if two numbers are small. -/
theorem pairSum_eq_of_two_small (ha : ∀ k, 0 ≤ a k) (h2 : 70 * a 2 ≤ ∑ l, a l)
    (h3 : 70 * a 3 ≤ ∑ l, a l) :
    pairSum a = a 0 * a 1 + (a 2 + a 3) * (a 0 + a 1 - small a 0 - small a 1) := by
  have h : small a 0 * small a 1 = 0 := by
    have hs := Fin.sum_univ_four a
    have hn := sum_nonneg fun l (_ : l ∈ univ) => ha l
    by_cases h : ∑ l, a l ≤ 4 * a 0
    · rw [small_eq_zero ha h, zero_mul]
    · rw [small_eq_zero ha (k := 1) (by linarith), mul_zero]
  rw [pairSum, pairs, pairs, small_eq_self ha h2, small_eq_self ha h3]
  linear_combination -h

/-- Two numbers with the sum `1 + e` and the product `4 * e`, up to multiples of small numbers. -/
theorem exists_factors {e s b c d : ℝ} (he : 0 ≤ e) (h : 1 - e = (b + c) * s)
    (hr : 0 ≤ (1 + e) ^ 2 - 4 * (b * c) * s ^ 2)
    (hd : d = 2 * s ^ 2 / (1 + e + √((1 + e) ^ 2 - 4 * (b * c) * s ^ 2))) :
    (1 + e - c * (b + c) * d) * (1 + e - b * (b + c) * d) = 4 * e := by
  set B := √((1 + e) ^ 2 - 4 * (b * c) * s ^ 2)
  have hB : B ^ 2 = (1 + e) ^ 2 - 4 * (b * c) * s ^ 2 := Real.sq_sqrt hr
  have hB0 : 0 < 1 + e + B := by positivity
  rw [eq_div_iff hB0.ne'] at hd
  have h1 : 1 + e - B = 2 * (b * c) * d :=
    mul_right_cancel₀ hB0.ne' (by linear_combination -hB - 2 * (b * c) * hd)
  have h2 : s ^ 2 = (1 + e) * d - b * c * d ^ 2 := by
    linear_combination (-1 / 2) * hd - (1 / 2) * d * h1
  linear_combination (b + c) ^ 2 * h2 + (1 - e + (b + c) * s) * h

/-- The square of the slope of the height. -/
def ratio (v : Coord 4) : ℝ := squares v 0 * squares v 1 / pairSum (squares v)

/-- The loss of the square of the slope of the height. -/
def loss (v : Coord 4) : ℝ :=
  (squares v 0 + squares v 1 - small (squares v) 0 - small (squares v) 1) / pairSum (squares v)

/-- A square which is positive near the facet. -/
def gap (v : Coord 4) : ℝ :=
  (1 + ratio v) ^ 2 - 4 * (squares v 2 * squares v 3) * loss v ^ 2

/-- The change of the scales of the two small coordinates. -/
def shift (v : Coord 4) : ℝ := 2 * loss v ^ 2 / (1 + ratio v + √(gap v))

/-- The square of the scale of a small coordinate; the other one is `t`. -/
def scale (t : ℝ) (v : Coord 4) : ℝ :=
  1 + ratio v - t ^ 2 * (squares v 2 + squares v 3) * shift v

theorem ratio_add (h2 : 70 * squares v 2 ≤ ∑ l, squares v l)
    (h3 : 70 * squares v 3 ≤ ∑ l, squares v l) (hv : v ∈ offAxes) :
    1 - ratio v = (squares v 2 + squares v 3) * loss v := by
  have h0 := (pairSum_squares_pos hv).ne'
  rw [ratio, loss, mul_div_assoc', eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, one_mul]
  linear_combination pairSum_eq_of_two_small (squares_nonneg v) h2 h3

/-- The smooth coordinates near a facet. -/
def facetMap (v : Coord 4) : Coord 4 :=
  PlaneModel.pt (fold v 1) ((fold v 2 + fold v 3) / 2)
    (v 2 * √(‖v‖ ^ 2 / ‖blend v‖ * scale (v 3) v)) (v 3 * √(‖v‖ ^ 2 / ‖blend v‖ * scale (v 2) v))

/-- The quotient map from the square of the coordinates. -/
def unfoldFacet : Coord 4 ≃L[ℝ] Coord 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => PlaneModel.pt (√2 * z 3) (z 0) (z 1 + z 2) (z 1 - z 2)
      map_add' := fun z w => coord_ext fun k => by fin_cases k <;> simp <;> ring
      map_smul' := fun r z => coord_ext fun k => by fin_cases k <;> simp <;> ring
      invFun := fun z => PlaneModel.pt (z 1) ((z 2 + z 3) / 2) ((z 2 - z 3) / 2) (z 0 / √2)
      left_inv := fun z => coord_ext fun k => by fin_cases k <;> simp
      right_inv := fun z => coord_ext fun k => by
        fin_cases k <;> simp <;> first | ring1 | field_simp }

theorem unfoldFacet_apply (z : Coord 4) :
    unfoldFacet z = PlaneModel.pt (√2 * z 3) (z 0) (z 1 + z 2) (z 1 - z 2) := rfl

theorem near_of_small (ha : ∀ k, 0 ≤ a k) {k : Fin 4} (h : 70 * a k ≤ ∑ l, a l) :
    near a k = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := rest_lt_of_near ha h0
  rw [rest] at h1 h2
  linarith [ha k]

theorem fold_eq_unfoldFacet (hv : v ∈ offAxes) (h0 : 0 < v 0) (h1 : 0 < v 1)
    (h2 : 70 * squares v 2 ≤ ∑ l, squares v l) (h3 : 70 * squares v 3 ≤ ∑ l, squares v l)
    (hg : 0 ≤ gap v) (hs2 : 0 ≤ scale (v 2) v) (hs3 : 0 ≤ scale (v 3) v) :
    fold v = unfoldFacet (PlaneModel.square (facetMap v)) := by
  have ha := squares_nonneg v
  have hR := pairSum_squares_pos hv
  have he : 0 ≤ ratio v := div_nonneg (mul_nonneg (ha 0) (ha 1)) hR.le
  have hp : scale (v 3) v * scale (v 2) v = 4 * ratio v :=
    exists_factors he (ratio_add h2 h3 hv) hg rfl
  have hl : coef (squares v) 2 - coef (squares v) 3 =
      (squares v 2 - squares v 3) * (1 + ratio v) := by
    have e2 : (univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    have e3 : (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [coef, coef, near_of_small ha h2, near_of_small ha h3, level, level, share, share, e2, e3,
      ratio]
    simp
    ring
  have hh : height v = v 2 * v 3 * √(ratio v) := by
    rw [ratio, Real.sqrt_div (mul_nonneg (ha 0) (ha 1)), squares, squares, ← mul_pow,
      Real.sqrt_sq (by positivity), height, Fin.prod_univ_four]
    ring
  set g := ‖v‖ ^ 2 / ‖blend v‖ with hgdef
  have hg0 : 0 ≤ g := by positivity
  have hr : √(g * scale (v 3) v) * √(g * scale (v 2) v) = 2 * g * √(ratio v) := by
    rw [← Real.sqrt_mul (by positivity), show g * scale (v 3) v * (g * scale (v 2) v) =
      (2 * g) ^ 2 * ratio v by linear_combination g ^ 2 * hp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hq2 : √(g * scale (v 3) v) ^ 2 = g * scale (v 3) v := Real.sq_sqrt (by positivity)
  have hq3 : √(g * scale (v 2) v) ^ 2 = g * scale (v 2) v := Real.sq_sqrt (by positivity)
  have hf : fold v = g • blend v := rfl
  refine coord_ext fun k => ?_
  fin_cases k
  · simp [unfoldFacet_apply, PlaneModel.square, facetMap, ← hgdef]
    simp [hf, blend, hh]
    linear_combination (-2 * √2 * v 2 * v 3) * hr
  · simp [unfoldFacet_apply, PlaneModel.square, facetMap]
  · simp [unfoldFacet_apply, PlaneModel.square, facetMap, ← hgdef]
    simp only [hf, blend, PiLp.smul_apply, place_two, place_three, smul_eq_mul, mul_pow, hq2, hq3]
    simp only [scale, squares] at hl ⊢
    linear_combination g * hl
  · simp [unfoldFacet_apply, PlaneModel.square, facetMap, ← hgdef]
    simp only [hf, blend, PiLp.smul_apply, place_two, place_three, smul_eq_mul, mul_pow, hq2, hq3]
    simp only [scale, squares] at hl ⊢
    linear_combination -g * hl

/-! ### Smoothness -/

theorem contDiffAt_ratio (hv : v ∈ offAxes) : ContDiffAt ℝ ∞ ratio v :=
  ((contDiffAt_squares v 0).mul (contDiffAt_squares v 1)).div
    (contDiffAt_pairSum (ne_zero_of_offAxes hv)) (pairSum_squares_pos hv).ne'

theorem contDiffAt_loss (hv : v ∈ offAxes) : ContDiffAt ℝ ∞ loss v := by
  have h0 := ne_zero_of_offAxes hv
  exact ((((contDiffAt_squares v 0).add (contDiffAt_squares v 1)).sub (contDiffAt_small h0 0)).sub
    (contDiffAt_small h0 1)).div (contDiffAt_pairSum h0) (pairSum_squares_pos hv).ne'

theorem contDiffAt_gap (hv : v ∈ offAxes) : ContDiffAt ℝ ∞ gap v :=
  ((contDiffAt_const.add (contDiffAt_ratio hv)).pow 2).sub
    ((contDiffAt_const.mul ((contDiffAt_squares v 2).mul (contDiffAt_squares v 3))).mul
      ((contDiffAt_loss hv).pow 2))

theorem contDiffAt_scale (hv : v ∈ offAxes) (hg : 0 < gap v) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun v => scale (v k) v) v := by
  have he : 0 ≤ ratio v := div_nonneg (mul_nonneg (squares_nonneg v 0) (squares_nonneg v 1))
    (pairSum_squares_pos hv).le
  exact (contDiffAt_const.add (contDiffAt_ratio hv)).sub
    (((contDiffAt_squares v k).mul ((contDiffAt_squares v 2).add (contDiffAt_squares v 3))).mul
      ((contDiffAt_const.mul ((contDiffAt_loss hv).pow 2)).div
        ((contDiffAt_const.add (contDiffAt_ratio hv)).add ((contDiffAt_gap hv).sqrt hg.ne'))
        (by positivity)))

theorem contDiffAt_root (hv : v ∈ offAxes) (hg : 0 < gap v) {k : Fin 4} (hs : 0 < scale (v k) v) :
    ContDiffAt ℝ ∞ (fun v => √(‖v‖ ^ 2 / ‖blend v‖ * scale (v k) v)) v := by
  have h0 := ne_zero_of_offAxes hv
  exact ((contDiffAt_factor hv).mul (contDiffAt_scale hv hg k)).sqrt
    (mul_pos (div_pos (pow_pos (norm_pos_iff.2 h0) 2) (norm_pos_iff.2 (blend_ne_zero h0))) hs).ne'

theorem contDiffAt_facetMap (hv : v ∈ offAxes) (hg : 0 < gap v) (hs2 : 0 < scale (v 2) v)
    (hs3 : 0 < scale (v 3) v) : ContDiffAt ℝ ∞ facetMap v := by
  have hf (k : Fin 4) : ContDiffAt ℝ ∞ (fun v => fold v k) v :=
    contDiffAt_piLp_apply (p := 2) |>.comp v (contDiffAt_fold hv)
  have hc (k : Fin 4) : ContDiffAt ℝ ∞ (fun v : Coord 4 => v k) v := contDiffAt_piLp_apply (p := 2)
  refine contDiffAt_euclidean.2 fun k => ?_
  fin_cases k
  · exact hf 1
  · exact ((hf 2).add (hf 3)).div_const 2
  · exact (hc 2).mul (contDiffAt_root hv hg hs3)
  · exact (hc 3).mul (contDiffAt_root hv hg hs2)

/-- **Facets in normal coordinates.** -/
theorem isSquareNear_facet (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : x 2 = 0) (h3 : x 3 = 0) :
    IsSquareNear fold x := by
  have hx : x ∈ offAxes := ⟨0, 1, by decide, h0.ne', h1.ne'⟩
  have hs2 : squares x 2 = 0 := by simp [squares, h2]
  have hs3 : squares x 3 = 0 := by simp [squares, h3]
  have hsum : 0 < ∑ l, squares x l := by
    rw [Fin.sum_univ_four, hs2, hs3]
    have := sq_pos_of_pos h0
    have := sq_nonneg (x 1)
    simp only [squares]
    linarith
  have hr : ratio x = 1 := by
    have := ratio_add (v := x) (by rw [hs2]; linarith) (by rw [hs3]; linarith) hx
    rw [hs2, hs3] at this
    linarith
  have hgap : gap x = 4 := by
    rw [gap, hr, hs2, hs3]
    norm_num
  have hscale (k : Fin 4) : scale (x k) x = 2 := by
    rw [scale, hr, hs2, hs3]
    norm_num
  -- the good points near `x`
  have hc (k : Fin 4) : Continuous fun v : Coord 4 => v k := PiLp.continuous_apply 2 _ k
  have hcs (k : Fin 4) : Continuous fun v => squares v k := (hc k).pow 2
  have hsmall {k : Fin 4} (hk : squares x k = 0) :
      ∀ᶠ v in 𝓝 x, 70 * squares v k < ∑ l, squares v l :=
    (continuous_const.mul (hcs k)).continuousAt.eventually_lt
      (continuous_finsetSum _ fun l _ => hcs l).continuousAt (by simpa [hk] using hsum)
  have hgood : ∀ᶠ v in 𝓝 x, v ∈ offAxes ∧ 0 < v 0 ∧ 0 < v 1 ∧ 0 < gap v ∧
      0 < scale (v 2) v ∧ 0 < scale (v 3) v := by
    have hg : 0 < gap x := by rw [hgap]; norm_num
    filter_upwards [isOpen_offAxes.mem_nhds hx,
      continuousAt_const.eventually_lt (hc 0).continuousAt h0,
      continuousAt_const.eventually_lt (hc 1).continuousAt h1,
      continuousAt_const.eventually_lt (contDiffAt_gap hx).continuousAt hg,
      continuousAt_const.eventually_lt (contDiffAt_scale hx hg 2).continuousAt
        (by rw [hscale]; exact two_pos),
      continuousAt_const.eventually_lt (contDiffAt_scale hx hg 3).continuousAt
        (by rw [hscale]; exact two_pos)] with v a b c d e f using ⟨a, b, c, d, e, f⟩
  have hev : ∀ᶠ v in 𝓝 x, fold v = unfoldFacet (PlaneModel.square (facetMap v)) := by
    filter_upwards [hgood, hsmall hs2, hsmall hs3] with v ⟨a, b, c, d, e, f⟩ g h using
      fold_eq_unfoldFacet a b c g.le h.le d.le e.le f.le
  obtain ⟨-, -, -, hg, hg2, hg3⟩ := hgood.self_of_nhds
  have hF := contDiffAt_facetMap hx hg hg2 hg3
  have hd := hF.differentiableAt (by simp)
  have hroot (k : Fin 4) : √(‖x‖ ^ 2 / ‖blend x‖ * scale (x k) x) ≠ 0 := by
    have hx0 := ne_zero_of_offAxes hx
    rw [hscale]
    exact (Real.sqrt_pos.2 (mul_pos (div_pos (pow_pos (norm_pos_iff.2 hx0) 2)
      (norm_pos_iff.2 (blend_ne_zero hx0))) two_pos)).ne'
  have hinj : Injective (fderiv ℝ facetMap x) := (injective_iff_map_eq_zero _).2 fun w hw => by
    refine eq_zero_of_fderiv_fold hx (fun k hk => ?_) ?_
    · have h (k : Fin 4) : (0 : Coord 4) k = 0 := rfl
      fin_cases k
      · exact absurd hk h0.ne'
      · exact absurd hk h1.ne'
      · have := fderiv_mul_of_eq_zero ((contDiffAt_root hx hg hg3).differentiableAt (by simp)) h2 hd
          (fun v => rfl) w
        rw [hw, h] at this
        exact (mul_eq_zero.1 this.symm).resolve_right (hroot 3)
      · have := fderiv_mul_of_eq_zero ((contDiffAt_root hx hg hg2).differentiableAt (by simp)) h3 hd
          (fun v => rfl) w
        rw [hw, h] at this
        exact (mul_eq_zero.1 this.symm).resolve_right (hroot 2)
    · have h := (unfoldFacet.hasFDerivAt (x := PlaneModel.square (facetMap x))).comp x
        ((PlaneModel.contDiff_square.differentiable (by simp) (facetMap x)).hasFDerivAt.comp x
          hd.hasFDerivAt)
      rw [(h.congr_of_eventuallyEq hev).fderiv]
      simp [hw]
  have hF2 : facetMap x 2 = 0 := by simp [facetMap, h2]
  have hF3 : facetMap x 3 = 0 := by simp [facetMap, h3]
  refine ⟨fun v => facetMap v - facetMap x, fun z => unfoldFacet (facetMap x + z),
    PlaneModel.square, sub_self _, Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_
      (hd.hasFDerivAt.sub_const _) ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩,
    (isLocalDiffeomorphAt_add _ 0).comp _ _ (unfoldFacet.toDiffeomorph.isLocalDiffeomorph _), ?_,
    PlaneModel.contDiff_square.continuous, fun U hU =>
      PlaneModel.planeAtlas.isOpen_image () U hU (Set.subset_univ U), ?_⟩
  · filter_upwards [hgood] with v ⟨a, b, c, d, e, f⟩ using (contDiffAt_facetMap a d e f).sub
      contDiffAt_const
  · rw [show ({k | x k = 0} : Finset (Fin 4)) = {2, 3} by
      ext k
      fin_cases k <;> simp [h0.ne', h1.ne', h2, h3]]
    exact isSquareAcross_square
  · filter_upwards [hev] with v hv
    rw [hv]
    congr 1
    exact coord_ext fun k => by fin_cases k <;> simp [PlaneModel.square, hF2, hF3]

end GaugeAnalysis.TetrahedralCone

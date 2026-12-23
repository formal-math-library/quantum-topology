/-
A drawing of the 3-sphere, triangulated by the boundary of the 4-simplex, in space.
-/
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The boundary of the 4-simplex, drawn in space

The 3-sphere minus a vertex of its triangulation by the boundary of the 4-simplex is drawn in
space by a stereographic projection and an affine map.  Points are given by weights of the five
vertices, up to a common summand and a positive factor.

## Main definitions

* `FurtherTheory.DualSphere.chart`: the chart of the 3-sphere.
* `FurtherTheory.DualSphere.weights p`: weights of the point `chart p`.
* `FurtherTheory.DualSphere.draw w`: the point of space that is drawn at the weights `w`.
-/

open scoped Manifold ContDiff
open RibbonGraphB Set Metric
open Skein (ofCoords3 ofCoords3_apply)

noncomputable section

namespace FurtherTheory.DualSphere

/-- The affine map of space that precedes the stereographic projection. -/
def place (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-1500, -1500, 2000) +
    frameMap (0, 3000, -1000) (3000, 0, -2000) (0, 0, -1000) p

theorem place_apply (p : ℝ × ℝ × ℝ) : place p =
    (3000 * p.2.1 - 1500, 3000 * p.1 - 1500, 2000 - 1000 * p.1 - 2000 * p.2.1 - 1000 * p.2.2) := by
  simp only [place, frameMap_apply]
  ext <;> simp <;> ring

theorem det3_place : 0 < det3 (0, 3000, -1000) (3000, 0, -2000) (0, 0, -1000) := by
  norm_num [det3]

/-- The chart of the 3-sphere. -/
def chart (p : ℝ × ℝ × ℝ) : (BordismB.sphere 2).carrier :=
  CGP.SphereUnknot.toHalf (Knot.stereoInv (ofCoords3 (place p)))

theorem contDiff_place : ContDiff ℝ ∞ place :=
  contDiff_const.add (ContinuousLinearMap.contDiff _)

theorem contMDiff_chart : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ chart :=
  ((Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞).contMDiff.comp
      contMDiff_stereoInv_ofCoords3).comp contDiff_place.contMDiff

theorem injective_chart : Function.Injective chart :=
  (CGP.SphereUnknot.toHalf.injective.comp injective_stereoInv_ofCoords3).comp
    (injective_add_frameMap _ det3_place)

theorem preserves_chart :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (BordismB.sphere 2).orientation chart := by
  have h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1)))
      fun p => CGP.SphereUnknot.toHalf (Knot.stereoInv (ofCoords3 (place p))) :=
    (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((contMDiff_stereoInv_ofCoords3.comp contDiff_place.contMDiff).mdifferentiable
        (by simp))).2 fun p =>
      (preserves_stereoInv_ofCoords3 (place p)).comp (preservesAt_add_frameMap _ det3_place p)
        (contMDiff_stereoInv_ofCoords3.mdifferentiable (by simp) _)
        (contDiff_place.contMDiff.mdifferentiable (by simp) p)
  exact h

/-- Weights of the point `chart p`, at the vertices of the 4-simplex. -/
def weights (p : ℝ × ℝ × ℝ) : Fin 5 → ℝ :=
  ![0, 2 * (place p).1, 2 * (place p).2.1, 2 * (place p).2.2,
    (place p).1 ^ 2 + (place p).2.1 ^ 2 + (place p).2.2 ^ 2 - 1]

/-- The barycentric coordinates of a point of the triangulated 3-sphere. -/
def coord (x : (BordismB.sphere 2).carrier) : Fin 5 → ℝ :=
  (DefectTQFT.SphereModel.bordism.toTriangulation.toHomeomorph.symm x).1

/-- The coordinates of a point whose weights are least at `m`. -/
theorem coord_chart {p : ℝ × ℝ × ℝ} {m : Fin 5} (h : ∀ j, weights p m ≤ weights p j) (j : Fin 5) :
    coord (chart p) j =
      (weights p j - weights p m) / ∑ i, (weights p i - weights p m) := by
  set x := ofCoords3 (place p) with hx
  set S := ∑ i, (weights p i - weights p m) with hS
  have hv : ∀ k : Fin 4, Knot.stereoVec x k = weights p k.succ - weights p 0 := by
    intro k
    have hn : ‖x‖ ^ 2 = (place p).1 ^ 2 + (place p).2.1 ^ 2 + (place p).2.2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx, ofCoords3_apply]
      simp
    fin_cases k
    · simp [Knot.stereoVec, weights, hx, ofCoords3_apply]
    · simp [Knot.stereoVec, weights, hx, ofCoords3_apply]
    · simp [Knot.stereoVec, weights, hx, ofCoords3_apply]
    · simpa [Knot.stereoVec, weights] using hn
  have hpos : 0 < S := by
    refine (Finset.sum_nonneg fun i _ => sub_nonneg.2 (h i)).lt_of_ne fun h0 => ?_
    have h1 := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (h i)).1 h0.symm i
      (Finset.mem_univ i)
    refine Knot.stereoVec_ne_zero x (PiLp.ext fun k => ?_)
    rw [hv]
    show _ = (0 : ℝ)
    linarith [h1 k.succ, h1 0]
  let y : Fin 5 → ℝ := fun j => (weights p j - weights p m) / S
  have hy : y ∈ (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization :=
    Manifold.mem_realization_simplexBoundary_iff.2 ⟨⟨fun j =>
      div_nonneg (sub_nonneg.2 (h j)) hpos.le, by rw [← Finset.sum_div, div_self hpos.ne']⟩, m,
        by simp [y]⟩
  have hsum : ∑ i, y i • Manifold.simplexVertex 3 i = S⁻¹ • Knot.stereoVec x := by
    ext k
    rw [Manifold.sum_smul_simplexVertex_apply, PiLp.smul_apply, hv]
    simp only [y, smul_eq_mul]
    ring
  have key : DefectTQFT.SphereModel.bordism.toTriangulation.toHomeomorph.symm (chart p) =
      ⟨y, hy⟩ := by
    refine (Homeomorph.symm_apply_eq _).2 ?_
    refine congrArg CGP.SphereUnknot.toHalf (Subtype.ext ?_)
    refine Eq.trans ?_ (Manifold.coe_simplexBoundaryHomeomorphSphere 3 ⟨y, hy⟩).symm
    show ‖Knot.stereoVec x‖⁻¹ • Knot.stereoVec x = _
    rw [hsum, norm_smul, Real.norm_of_nonneg (inv_pos.2 hpos).le, smul_smul]
    congr 1
    field_simp
  exact congrFun (congrArg Subtype.val key) j

/-- A smooth positive function of `u` that is `u` from `1/50` on. -/
def stay (u : ℝ) : ℝ := 1 / 50 + Real.smoothTransition (100 * u - 1) * (u - 1 / 50)

theorem contDiff_stay : ContDiff ℝ ∞ stay :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_id.sub contDiff_const))

theorem stay_of_le {u : ℝ} (h : 1 / 50 ≤ u) : stay u = u := by
  rw [stay, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem stay_pos (u : ℝ) : 0 < stay u := by
  have h0 := Real.smoothTransition.nonneg (100 * u - 1)
  have h1 := Real.smoothTransition.le_one (100 * u - 1)
  rcases le_or_gt u (1 / 100) with h | h
  · rw [stay, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · rw [stay]
    nlinarith

/-- The square of the distance from the middle of the 4-simplex. -/
def sqDist (w : Fin 5 → ℝ) : ℝ := ∑ k : Fin 4, (w k.succ - w 0) ^ 2

/-- The distance from the middle less the last coordinate, in a form that is smooth and positive
everywhere. -/
def gap (w : Fin 5 → ℝ) : ℝ := stay (√(stay (sqDist w)) - (w 4 - w 0))

/-- The point of space that is drawn at the weights `w`. -/
def draw (w : Fin 5 → ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (w 2 - w 0) / (3000 * gap w), 1 / 2 + (w 1 - w 0) / (3000 * gap w),
    1 / 2 - (2 * (w 1 - w 0) + (w 2 - w 0) + 3 * (w 3 - w 0)) / (3000 * gap w))

/-- The weights `w` are not those of the middle of the 4-simplex and not close to those of its last
vertex. -/
def IsDrawn (w : Fin 5 → ℝ) : Prop :=
  1 / 50 < sqDist w ∧ 1 / 50 < √(sqDist w) - (w 4 - w 0)

theorem contDiff_sqDist : ContDiff ℝ ∞ sqDist :=
  ContDiff.sum fun _ _ => ((contDiff_apply _ _ _).sub (contDiff_apply _ _ _)).pow 2

theorem contDiff_gap : ContDiff ℝ ∞ gap :=
  contDiff_stay.comp (((contDiff_stay.comp contDiff_sqDist).sqrt fun _ => (stay_pos _).ne').sub
    ((contDiff_apply _ _ _).sub (contDiff_apply _ _ _)))

theorem gap_pos (w : Fin 5 → ℝ) : 0 < gap w := stay_pos _

theorem contDiff_draw : ContDiff ℝ ∞ draw := by
  have hg : ContDiff ℝ ∞ fun w => 3000 * gap w := contDiff_const.mul contDiff_gap
  have h0 : ∀ w, 3000 * gap w ≠ 0 := fun w => (mul_pos (by norm_num) (gap_pos w)).ne'
  have hc : ∀ k : Fin 5, ContDiff ℝ ∞ fun w : Fin 5 → ℝ => w k - w 0 := fun k =>
    (contDiff_apply _ _ _).sub (contDiff_apply _ _ _)
  exact (contDiff_const.add ((hc 2).div hg h0)).prodMk
    ((contDiff_const.add ((hc 1).div hg h0)).prodMk (contDiff_const.sub
      ((((contDiff_const.mul (hc 1)).add (hc 2)).add (contDiff_const.mul (hc 3))).div hg h0)))

theorem gap_eq {w : Fin 5 → ℝ} (h : IsDrawn w) : gap w = √(sqDist w) - (w 4 - w 0) := by
  rw [gap, stay_of_le h.1.le, stay_of_le h.2.le]

theorem isOpen_isDrawn : IsOpen {w | IsDrawn w} :=
  (isOpen_lt continuous_const contDiff_sqDist.continuous).inter (isOpen_lt continuous_const
    (contDiff_sqDist.continuous.sqrt.sub ((continuous_apply _).sub (continuous_apply _))))

/-- The weights of the point drawn at `w` are `w`, up to a common summand and a positive factor. -/
theorem weights_draw {w : Fin 5 → ℝ} (h : IsDrawn w) (j : Fin 5) :
    weights (draw w) j = 2 / gap w * (w j - w 0) := by
  have hg := gap_pos w
  have hs : √(sqDist w) ^ 2 = (w 1 - w 0) ^ 2 + (w 2 - w 0) ^ 2 + (w 3 - w 0) ^ 2 +
      (w 4 - w 0) ^ 2 := by
    rw [Real.sq_sqrt (by linarith [h.1]), sqDist, Fin.sum_univ_four]
    rfl
  have hd := gap_eq h
  have e : place (draw w) = ((w 1 - w 0) / gap w, (w 2 - w 0) / gap w, (w 3 - w 0) / gap w) := by
    rw [place_apply, draw]
    ext <;> field_simp <;> ring
  fin_cases j
  · simp [weights]
  · simp [weights, e]
    ring
  · simp [weights, e]
    ring
  · simp [weights, e]
    ring
  · show (place (draw w)).1 ^ 2 + (place (draw w)).2.1 ^ 2 + (place (draw w)).2.2 ^ 2 - 1 =
      2 / gap w * (w 4 - w 0)
    rw [e]
    field_simp
    have hs' : √(sqDist w) = gap w + (w 4 - w 0) := by linarith
    rw [hs'] at hs
    linarith

/-- The differential of the weights. -/
def weightsDeriv (p a : ℝ × ℝ × ℝ) : Fin 5 → ℝ :=
  let b := frameMap (0, 3000, -1000) (3000, 0, -2000) (0, 0, -1000) a
  ![0, 2 * b.1, 2 * b.2.1, 2 * b.2.2,
    2 * ((place p).1 * b.1 + (place p).2.1 * b.2.1 + (place p).2.2 * b.2.2)]

theorem contDiff_weights : ContDiff ℝ ∞ weights := by
  have h1 : ContDiff ℝ ∞ fun p => (place p).1 := contDiff_fst.comp contDiff_place
  have h2 : ContDiff ℝ ∞ fun p => (place p).2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_place)
  have h3 : ContDiff ℝ ∞ fun p => (place p).2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_place)
  refine contDiff_pi.2 fun j => ?_
  fin_cases j
  · exact contDiff_const
  · exact contDiff_const.mul h1
  · exact contDiff_const.mul h2
  · exact contDiff_const.mul h3
  · exact (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).sub contDiff_const

theorem fderiv_weights (p a : ℝ × ℝ × ℝ) : fderiv ℝ weights p a = weightsDeriv p a := by
  have hγ : HasDerivAt (fun t : ℝ => p + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p
  have h := (contDiff_weights.differentiable (by simp)
    (p + (0 : ℝ) • a)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [zero_smul, add_zero] at h
  refine h.unique (hasDerivAt_pi.2 fun j => ?_)
  set b := frameMap (0, 3000, -1000) (3000, 0, -2000) (0, 0, -1000) a
  have hp : ∀ t : ℝ, place (p + t • a) = place p + t • b := fun t => by
    simp only [place, map_add, map_smul, add_assoc, b]
  have h1 : HasDerivAt (fun t : ℝ => (place (p + t • a)).1) b.1 0 := by
    simpa [hp] using ((hasDerivAt_id (0 : ℝ)).mul_const b.1).const_add (place p).1
  have h2 : HasDerivAt (fun t : ℝ => (place (p + t • a)).2.1) b.2.1 0 := by
    simpa [hp] using ((hasDerivAt_id (0 : ℝ)).mul_const b.2.1).const_add (place p).2.1
  have h3 : HasDerivAt (fun t : ℝ => (place (p + t • a)).2.2) b.2.2 0 := by
    simpa [hp] using ((hasDerivAt_id (0 : ℝ)).mul_const b.2.2).const_add (place p).2.2
  fin_cases j
  · exact hasDerivAt_const _ _
  · exact h1.const_mul 2
  · exact h2.const_mul 2
  · exact h3.const_mul 2
  · refine ((((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).sub_const 1).congr_deriv ?_
    simp [weightsDeriv, b]
    ring

variable {w : Fin 5 → ℝ}

/-- The differential of the drawing, read in weights. -/
theorem exists_weightsDeriv_eq (h : IsDrawn w) (ξ : Fin 5 → ℝ) :
    ∃ ν : ℝ, weightsDeriv (draw w) (fderiv ℝ draw w ξ) =
      fun j => ν * (w j - w 0) + 2 / gap w * (ξ j - ξ 0) := by
  have hγ : HasDerivAt (fun t : ℝ => w + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add w
  have h0 : w + (0 : ℝ) • ξ = w := by simp
  have hμ : DifferentiableAt ℝ (fun w => 2 / gap w) (w + (0 : ℝ) • ξ) :=
    (contDiff_const.div contDiff_gap fun w => (gap_pos w).ne').differentiable (n := ∞) (by simp) _
  have h1 := hμ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  have h2 := (contDiff_weights.differentiable (by simp) (draw (w + (0 : ℝ) • ξ))).hasFDerivAt.comp
    (w + (0 : ℝ) • ξ) (contDiff_draw.differentiable (by simp) _).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) hγ
  refine ⟨fderiv ℝ (fun w => 2 / gap w) w ξ, ?_⟩
  rw [← fderiv_weights]
  rw [h0] at h1 h3
  refine h3.unique ?_
  have hev : ∀ᶠ t in nhds (0 : ℝ), IsDrawn (w + t • ξ) :=
    hγ.continuousAt.eventually (isOpen_isDrawn.mem_nhds (by simpa using h))
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => fun j : Fin 5 =>
    2 / gap (w + t • ξ) * ((w + t • ξ) j - (w + t • ξ) 0)) (hasDerivAt_pi.2 fun j => ?_)
    (hev.mono fun t ht => funext fun j => weights_draw ht j)
  have hj : HasDerivAt (fun t : ℝ => (w + t • ξ) j - (w + t • ξ) 0) (ξ j - ξ 0) 0 :=
    (hasDerivAt_pi.1 hγ j).sub (hasDerivAt_pi.1 hγ 0)
  refine (h1.mul hj).congr_deriv ?_
  simp

/-- The drawing is an immersion, up to the common summand and the common factor. -/
theorem eq_of_fderiv_draw_eq_zero (h : IsDrawn w) {ξ : Fin 5 → ℝ} (h0 : fderiv ℝ draw w ξ = 0) :
    ∃ a b : ℝ, ∀ j, ξ j = a * w j + b := by
  obtain ⟨ν, hν⟩ := exists_weightsDeriv_eq h ξ
  have hg := gap_pos w
  refine ⟨-ν * gap w / 2, ξ 0 + ν * gap w / 2 * w 0, fun j => ?_⟩
  have hj : weightsDeriv (draw w) 0 j = ν * (w j - w 0) + 2 / gap w * (ξ j - ξ 0) :=
    congrFun (h0 ▸ hν) j
  have hz : weightsDeriv (draw w) 0 j = 0 := by
    fin_cases j <;> simp [weightsDeriv]
  rw [hz] at hj
  field_simp at hj
  linarith

/-- The drawing does not see a common factor and a common summand. -/
theorem fderiv_draw_eq_zero (h : IsDrawn w) {ξ : Fin 5 → ℝ} {a b : ℝ}
    (hξ : ∀ j, ξ j = a * w j + b) : fderiv ℝ draw w ξ = 0 := by
  have hγ : HasDerivAt (fun t : ℝ => w + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add w
  have h0 : w + (0 : ℝ) • ξ = w := by simp
  have h1 := (contDiff_draw.differentiable (by simp) (w + (0 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hγ
  rw [h0] at h1
  refine h1.unique ?_
  have hev : ∀ᶠ t in nhds (0 : ℝ), IsDrawn (w + t • ξ) :=
    hγ.continuousAt.eventually (isOpen_isDrawn.mem_nhds (by simpa using h))
  have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + t * a := by
    have : Filter.Tendsto (fun t : ℝ => 1 + t * a) (nhds 0) (nhds (1 + 0 * a)) :=
      (Continuous.tendsto (by fun_prop) 0)
    exact this.eventually (lt_mem_nhds (by simp))
  refine (hasDerivAt_const (0 : ℝ) (draw w)).congr_of_eventuallyEq ?_
  filter_upwards [hev, hpos] with t ht hp
  have hd : ∀ j, (w + t • ξ) j - (w + t • ξ) 0 = (1 + t * a) * (w j - w 0) := fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hξ]
    ring
  have hq : sqDist (w + t • ξ) = (1 + t * a) ^ 2 * sqDist w := by
    simp only [sqDist, hd, mul_pow, Finset.mul_sum]
  have hgap : gap (w + t • ξ) = (1 + t * a) * gap w := by
    rw [gap_eq ht, gap_eq h, hd, hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
    ring
  have hg := (gap_pos w).ne'
  simp only [Function.comp, draw, hd, hgap]
  ext <;> field_simp

/-- The determinant of four vectors of weights, less their weight at the first vertex. -/
def volume (u x y z : Fin 5 → ℝ) : ℝ :=
  let d (v : Fin 5 → ℝ) (i j k : Fin 5) : ℝ × ℝ × ℝ := (v i - v 0, v j - v 0, v k - v 0)
  (u 1 - u 0) * det3 (d x 2 3 4) (d y 2 3 4) (d z 2 3 4) -
    (u 2 - u 0) * det3 (d x 1 3 4) (d y 1 3 4) (d z 1 3 4) +
    (u 3 - u 0) * det3 (d x 1 2 4) (d y 1 2 4) (d z 1 2 4) -
    (u 4 - u 0) * det3 (d x 1 2 3) (d y 1 2 3) (d z 1 2 3)

/-- The drawing preserves the orientation that the weights have. -/
theorem det3_fderiv_draw_pos (h : IsDrawn w) {x y z : Fin 5 → ℝ} (hv : 0 < volume w x y z) :
    0 < det3 (fderiv ℝ draw w x) (fderiv ℝ draw w y) (fderiv ℝ draw w z) := by
  have key : ∀ p a b c, volume (weights p) (weightsDeriv p a) (weightsDeriv p b)
      (weightsDeriv p c) = 72000000000 * ((place p).1 ^ 2 + (place p).2.1 ^ 2 +
        (place p).2.2 ^ 2 + 1) * det3 a b c := by
    intro p a b c
    simp only [volume, weights, weightsDeriv, frameMap_apply, det3]
    simp
    ring
  obtain ⟨ν₁, h1⟩ := exists_weightsDeriv_eq h x
  obtain ⟨ν₂, h2⟩ := exists_weightsDeriv_eq h y
  obtain ⟨ν₃, h3⟩ := exists_weightsDeriv_eq h z
  have e := key (draw w) (fderiv ℝ draw w x) (fderiv ℝ draw w y) (fderiv ℝ draw w z)
  rw [h1, h2, h3, funext (weights_draw h)] at e
  have e' : volume (fun j => 2 / gap w * (w j - w 0))
      (fun j => ν₁ * (w j - w 0) + 2 / gap w * (x j - x 0))
      (fun j => ν₂ * (w j - w 0) + 2 / gap w * (y j - y 0))
      (fun j => ν₃ * (w j - w 0) + 2 / gap w * (z j - z 0)) =
        (2 / gap w) ^ 4 * volume w x y z := by
    simp only [volume, det3]
    ring
  have hg := gap_pos w
  rw [e'] at e
  exact pos_of_mul_pos_right (e ▸ mul_pos (by positivity) hv) (by positivity)

/-- The sum of the weights above that of the vertex `m`. -/
def excess (m : Fin 5) (w : Fin 5 → ℝ) : ℝ := ∑ i, (w i - w m)

/-- The coordinates of the point drawn at given weights. -/
theorem coord_chart_draw (h : IsDrawn w) {m : Fin 5} (hm : ∀ j, w m ≤ w j) (j : Fin 5) :
    coord (chart (draw w)) j = (w j - w m) / excess m w := by
  have hg := gap_pos w
  have hd : ∀ j, weights (draw w) j - weights (draw w) m = 2 / gap w * (w j - w m) := fun j => by
    rw [weights_draw h, weights_draw h]
    ring
  have hp : 0 < 2 / gap w := by positivity
  rw [coord_chart (m := m) fun j => sub_nonneg.1 ((hd j).symm ▸
    mul_nonneg hp.le (sub_nonneg.2 (hm j)))]
  simp only [hd, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hp.ne'

/-- The differentials of the coordinates at a point inside the tetrahedron opposite to `m`. -/
theorem fderiv_coord_draw (h : IsDrawn w) {m : Fin 5} (hm : ∀ j, j ≠ m → w m < w j)
    (ξ : Fin 5 → ℝ) (j : Fin 5) :
    fderiv ℝ (fun p => coord (chart p) j) (draw w) (fderiv ℝ draw w ξ) =
      ((ξ j - ξ m) * excess m w - (w j - w m) * excess m ξ) / excess m w ^ 2 := by
  have hle : ∀ {u : Fin 5 → ℝ}, (∀ j, j ≠ m → u m < u j) → ∀ j, u m ≤ u j := fun hu j => by
    rcases eq_or_ne j m with rfl | hj
    · exact le_rfl
    · exact (hu j hj).le
  have hpos : ∀ {u : Fin 5 → ℝ}, (∀ j, j ≠ m → u m < u j) → 0 < excess m u := fun hu =>
    Finset.sum_pos' (fun i _ => sub_nonneg.2 (hle hu i)) ⟨m + 1, Finset.mem_univ _,
      sub_pos.2 (hu _ (by simp))⟩
  have hopen : IsOpen {u : Fin 5 → ℝ | ∀ j, j ≠ m → u m < u j} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply _) (continuous_apply _)
  have hg := gap_pos w
  have hW : ∀ j, j ≠ m → weights (draw w) m < weights (draw w) j := fun j hj => by
    rw [weights_draw h, weights_draw h]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hm j hj) _) (by positivity)
  -- near the point the coordinates are quotients of weights
  have hf : (fun p => coord (chart p) j) =ᶠ[nhds (draw w)]
      fun p => (weights p j - weights p m) / excess m (weights p) :=
    (contDiff_weights.continuous.continuousAt.eventually (hopen.mem_nhds hW)).mono
      fun p hp => coord_chart (hle hp) j
  have hexc : ContDiff ℝ ∞ (excess m) :=
    ContDiff.sum fun i _ => (contDiff_apply _ _ _).sub (contDiff_apply _ _ _)
  have hd : DifferentiableAt ℝ (fun p => coord (chart p) j) (draw w) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hf
    have hj := contDiff_pi.1 contDiff_weights
    exact (((hj j).sub (hj m)).contDiffAt.div (hexc.comp contDiff_weights).contDiffAt
      (hpos hW).ne').differentiableAt (by simp)
  have hγ : HasDerivAt (fun t : ℝ => w + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add w
  have h0 : w + (0 : ℝ) • ξ = w := by simp
  have h1 := (hd.hasFDerivAt.comp w (contDiff_draw.differentiable (by simp) w).hasFDerivAt)
  rw [← h0] at h1
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hγ
  rw [h0] at h2
  refine h2.unique ?_
  have ev : ∀ᶠ t in nhds (0 : ℝ), IsDrawn (w + t • ξ) ∧
      ∀ j, j ≠ m → (w + t • ξ) m < (w + t • ξ) j :=
    (hγ.continuousAt.eventually (isOpen_isDrawn.mem_nhds (by simpa using h))).and
      (hγ.continuousAt.eventually (hopen.mem_nhds (by simpa using hm)))
  have hs : ∀ t : ℝ, excess m (w + t • ξ) = excess m w + t * excess m ξ := fun t => by
    simp only [excess, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => ((w j - w m) + t * (ξ j - ξ m)) /
    (excess m w + t * excess m ξ)) ?_ (ev.mono fun t ht => ?_)
  · have a1 : HasDerivAt (fun t : ℝ => (w j - w m) + t * (ξ j - ξ m)) (ξ j - ξ m) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ j - ξ m)).const_add (w j - w m)
    have a2 : HasDerivAt (fun t : ℝ => excess m w + t * excess m ξ) (excess m ξ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (excess m ξ)).const_add (excess m w)
    exact (a1.fun_div a2 (by simpa using (hpos hm).ne')).congr_deriv (by simp)
  · refine (coord_chart_draw ht.1 (hle ht.2) j).trans ?_
    rw [hs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring

theorem excess_eq {w : Fin 5 → ℝ} (hw : ∑ j, w j = -4) (m : Fin 5) :
    excess m w = -4 - 5 * w m := by
  simp [excess, Finset.sum_sub_distrib, hw]

/-- Weights with one drawing differ by a common summand and a positive factor. -/
theorem exists_sub_eq_of_draw_eq {w w' : Fin 5 → ℝ} (h : IsDrawn w) (h' : IsDrawn w')
    (e : draw w = draw w') : ∃ r : ℝ, 0 < r ∧ ∀ i j, w i - w j = r * (w' i - w' j) := by
  have hg := gap_pos w
  have hg' := gap_pos w'
  have key : ∀ j, w j - w 0 = gap w / gap w' * (w' j - w' 0) := fun j => by
    have := weights_draw h j
    rw [e, weights_draw h' j] at this
    field_simp at this ⊢
    linarith
  exact ⟨gap w / gap w', by positivity, fun i j => by linear_combination key i - key j⟩

theorem exists_sum_eq {w w' : Fin 5 → ℝ} (h : IsDrawn w) (h' : IsDrawn w')
    (e : draw w = draw w') (hw : ∑ j, w j = -4) (hw' : ∑ j, w' j = -4) :
    ∃ r : ℝ, 0 < r ∧ (∀ i j, w i - w j = r * (w' i - w' j)) ∧
      (∀ j, -4 - 5 * w j = r * (-4 - 5 * w' j)) ∧ ∀ σ : Fin 5 → ℤ, ∑ j, σ j = 0 →
        ∑ j, (σ j : ℝ) * w j = r * ∑ j, (σ j : ℝ) * w' j := by
  obtain ⟨r, hr, hs⟩ := exists_sub_eq_of_draw_eq h h' e
  refine ⟨r, hr, hs, fun i => ?_, fun σ hσ => ?_⟩
  · have e1 : ∑ j, (w j - w i) = r * ∑ j, (w' j - w' i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hs j i
    simpa [Finset.sum_sub_distrib, hw, hw'] using e1
  · have hz : ∑ j, (σ j : ℝ) = 0 := by exact_mod_cast hσ
    have e1 : ∑ j, (σ j : ℝ) * (w j - w 0) = r * ∑ j, (σ j : ℝ) * (w' j - w' 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hs]; ring
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero] using e1

/-- The height of the drawing grows along `ξ` when this number is negative. -/
theorem fderiv_draw_height_pos {w ξ : Fin 5 → ℝ} (h : IsDrawn w)
    (hξ : (2 * (ξ 1 - ξ 0) + (ξ 2 - ξ 0) + 3 * (ξ 3 - ξ 0)) * (√(sqDist w) - (w 4 - w 0)) *
        √(sqDist w) < (2 * (w 1 - w 0) + (w 2 - w 0) + 3 * (w 3 - w 0)) *
        (∑ k : Fin 4, (w k.succ - w 0) * (ξ k.succ - ξ 0) - √(sqDist w) * (ξ 4 - ξ 0))) :
    0 < (fderiv ℝ draw w ξ).2.2 := by
  have hγ : HasDerivAt (fun t : ℝ => w + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add w
  have h0 : w + (0 : ℝ) • ξ = w := by simp
  have h1 := (contDiff_draw.differentiable (by simp) (w + (0 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hγ
  rw [h0] at h1
  have hev : ∀ᶠ t in nhds (0 : ℝ), IsDrawn (w + t • ξ) :=
    hγ.continuousAt.eventually (isOpen_isDrawn.mem_nhds (by simpa using h))
  have hd : ∀ j, HasDerivAt (fun t : ℝ => (w + t • ξ) j - (w + t • ξ) 0) (ξ j - ξ 0) 0 := fun j =>
    (hasDerivAt_pi.1 hγ j).sub (hasDerivAt_pi.1 hγ 0)
  have hN : 0 < √(sqDist w) := Real.sqrt_pos.2 (by linarith [h.1])
  have hg := gap_pos w
  set P := ∑ k : Fin 4, (w k.succ - w 0) * (ξ k.succ - ξ 0) with hP
  have hs : HasDerivAt (fun t : ℝ => sqDist (w + t • ξ)) (2 * P) 0 := by
    refine (HasDerivAt.fun_sum fun k _ => (hd k.succ).fun_pow 2).congr_deriv ?_
    rw [hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    ring
  have hr : HasDerivAt (fun t : ℝ => √(sqDist (w + t • ξ)) - ((w + t • ξ) 4 - (w + t • ξ) 0))
      (P / √(sqDist w) - (ξ 4 - ξ 0)) 0 := by
    refine ((hs.sqrt (by rw [h0]; linarith [h.1])).sub (hd 4)).congr_deriv ?_
    rw [h0]
    field_simp
  have hH : HasDerivAt (fun t : ℝ => 2 * ((w + t • ξ) 1 - (w + t • ξ) 0) +
      ((w + t • ξ) 2 - (w + t • ξ) 0) + 3 * ((w + t • ξ) 3 - (w + t • ξ) 0))
      (2 * (ξ 1 - ξ 0) + (ξ 2 - ξ 0) + 3 * (ξ 3 - ξ 0)) 0 :=
    (((hd 1).const_mul 2).add (hd 2)).add ((hd 3).const_mul 3)
  have hz : HasDerivAt (fun t : ℝ => (draw (w + t • ξ)).2.2) (fderiv ℝ draw w ξ).2.2 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hg' := gap_eq h
  have hg0 : gap w ≠ 0 := hg.ne'
  have key := ((hH.fun_div (hr.const_mul 3000) (by rw [h0, ← hg']; positivity)).const_sub (1 / 2))
  have e := hz.unique (key.congr_of_eventuallyEq (hev.mono fun t ht => by
    simp only [draw, gap_eq ht]))
  rw [e, h0, ← hg']
  rw [← hg'] at hξ
  rw [neg_pos]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have e2 : (2 * (ξ 1 - ξ 0) + (ξ 2 - ξ 0) + 3 * (ξ 3 - ξ 0)) * (3000 * gap w) -
      (2 * (w 1 - w 0) + (w 2 - w 0) + 3 * (w 3 - w 0)) *
        (3000 * (P / √(sqDist w) - (ξ 4 - ξ 0))) = 3000 / √(sqDist w) *
      ((2 * (ξ 1 - ξ 0) + (ξ 2 - ξ 0) + 3 * (ξ 3 - ξ 0)) * gap w * √(sqDist w) -
        (2 * (w 1 - w 0) + (w 2 - w 0) + 3 * (w 3 - w 0)) *
        (P - √(sqDist w) * (ξ 4 - ξ 0))) := by
    field_simp
  rw [e2]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

end FurtherTheory.DualSphere

/-
The torus part of the closed manifold of a knot in the coordinates of the square.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Inclusions
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusSlice

/-!
# The torus part of the closed manifold of a knot

The closed manifold of a knot is the exterior, whose boundary is the square times the meridian,
closed by a part of the three-torus.  The points of this part are given by points of the torus;
on the boundary of the exterior the point of longitude `t` is that of the edge of the square on the
ray of angle `t`.

## Main definitions and results

* `FurtherProofs.PropertyP.side`: the points of the torus part.
* `FurtherProofs.PropertyP.inclM_boundaryPoint`: the boundary of the exterior.
* `FurtherProofs.PropertyP.im_squarePoint_eq`, `FurtherProofs.PropertyP.re_squarePoint_eq`: the
  four edges.
-/

open Set Filter Topology Real GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

open Classical in
/-- The point of the closed manifold given by a point of the torus, a fixed one off the piece. -/
def side (y : T3) : Closed T := (gluing T).inr (if h : y ∈ piece then ⟨y, h⟩ else basePiece)

/-- The points given by points of the piece. -/
theorem side_of_mem {y : T3} (h : y ∈ piece) : side T y = (gluing T).inr ⟨y, h⟩ := by
  rw [side, dif_pos h]

/-- Maps to the piece give continuous maps to the closed manifold. -/
theorem continuous_side {A : Type*} [TopologicalSpace A] {f : A → T3} (hf : Continuous f)
    (h : ∀ a, f a ∈ piece) : Continuous fun a => side T (f a) := by
  simp only [side_of_mem T (h _)]
  exact (gluing T).continuous_inr.comp (hf.subtype_mk h)

/-- Smooth maps to the piece give smooth maps to the closed manifold. -/
theorem contMDiff_side {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : N → T3} (hf : ContMDiff J (𝓡 3) ∞ f) (h : ∀ a, f a ∈ piece) :
    ContMDiff J (𝓡 3) ∞ fun a => side T (f a) := by
  simp only [side_of_mem T (h _)]
  exact ((gluing T).contMDiff_inr (isSmooth_gluing T)).comp fun a =>
    Manifold.contMDiffWithinAt_opens_iff.2 (hf a)

/-- The boundary of the exterior is the edge of the square. -/
theorem inclM_boundaryPoint (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    inclM (boundaryPoint T t w hw) =
      side T (squareInTorus (phase w) (squarePoint 1 (Circle.exp t))) := by
  have h := coe_toPiece_boundary (T := T) (t := t) hw
  rw [inclM_of_norm_eq hw rfl, side_of_mem T (h ▸ (toPiece T (T 0 (t, w))).2)]
  exact congrArg _ (Subtype.ext h)

/-- The bottom and the top of the square lie in the piece. -/
theorem squareInTorus_mem_piece_of_im (p : Circle) {z : ℂ} (hz : z.im = -1 ∨ z.im = 1) :
    squareInTorus p z ∈ piece := by
  refine slice_subset_piece ?_
  rw [squareInTorus, torusCoord_two]
  rcases hz with hz | hz <;> rw [hz]
  · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  · rw [mul_one]

/-- The points between the right side of the square and the left side of the next one lie in the
piece. -/
theorem squareInTorus_mem_piece_of_re (p : Circle) {z : ℂ} (hz : Real.cos (π / 2 * z.re) ≤ 0) :
    squareInTorus p z ∈ piece := by
  refine mem_piece_of_re_nonpos ?_
  rwa [squareInTorus, torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- On the rays nearer to the vertical axis the edge of the square is its top or bottom. -/
theorem im_squarePoint_eq {t : ℝ} (h : Real.cos t ^ 2 ≤ Real.sin t ^ 2) :
    (0 < Real.sin t → (squarePoint 1 (Circle.exp t)).im = 1) ∧
      (Real.sin t < 0 → (squarePoint 1 (Circle.exp t)).im = -1) := by
  have hq := circle_re_sq_add (Circle.exp t)
  obtain ⟨hu, hv, -⟩ := squarePoint_mem one_pos le_rfl hq
  have hL := squareLevel_squarePoint one_pos le_rfl hq
  have hr := squareRadius_pos (q := (Circle.exp t : ℂ)) one_pos
  rw [squareLevel] at hL
  rw [re_squarePoint, im_squarePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at *
  set r := squareRadius 1 (Complex.exp (t * Complex.I))
  have h2 : (r * Real.cos t) ^ 2 ≤ (r * Real.sin t) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have h1 : (r * Real.sin t) ^ 2 = 1 := by
    have e : (1 - (r * Real.cos t) ^ 2) * (1 - (r * Real.sin t) ^ 2) = 0 := by
      linear_combination -hL
    rcases mul_eq_zero.1 e with e | e <;> linarith
  exact ⟨fun hs => (sq_eq_one_iff.1 h1).resolve_right fun h3 => by nlinarith [mul_pos hr hs],
    fun hs => (sq_eq_one_iff.1 h1).resolve_left fun h3 => by
      nlinarith [mul_neg_of_pos_of_neg hr hs]⟩

/-- On the rays nearer to the horizontal axis the edge of the square is its right or left side. -/
theorem re_squarePoint_eq {t : ℝ} (h : Real.sin t ^ 2 ≤ Real.cos t ^ 2) :
    (0 < Real.cos t → (squarePoint 1 (Circle.exp t)).re = 1) ∧
      (Real.cos t < 0 → (squarePoint 1 (Circle.exp t)).re = -1) := by
  have hq := circle_re_sq_add (Circle.exp t)
  obtain ⟨hu, hv, -⟩ := squarePoint_mem one_pos le_rfl hq
  have hL := squareLevel_squarePoint one_pos le_rfl hq
  have hr := squareRadius_pos (q := (Circle.exp t : ℂ)) one_pos
  rw [squareLevel] at hL
  rw [re_squarePoint, im_squarePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at *
  set r := squareRadius 1 (Complex.exp (t * Complex.I))
  have h2 : (r * Real.sin t) ^ 2 ≤ (r * Real.cos t) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have h1 : (r * Real.cos t) ^ 2 = 1 := by
    have e : (1 - (r * Real.cos t) ^ 2) * (1 - (r * Real.sin t) ^ 2) = 0 := by
      linear_combination -hL
    rcases mul_eq_zero.1 e with e | e <;> linarith
  exact ⟨fun hs => (sq_eq_one_iff.1 h1).resolve_right fun h3 => by nlinarith [mul_pos hr hs],
    fun hs => (sq_eq_one_iff.1 h1).resolve_left fun h3 => by
      nlinarith [mul_neg_of_pos_of_neg hr hs]⟩

end FurtherProofs.PropertyP

end

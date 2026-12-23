/-
Five-term shapes in the upper half-plane.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.FiveTermComponent
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Five-term shapes in the upper half-plane

The five shapes `x`, `y`, `y / x`, ... of a five-term relation all lie in the upper half-plane
exactly when `y` does and `x` lies inside the triangle with the vertices `0`, `1` and `y`. With the
coordinates `s`, `t` of `x = t + s y` these pairs form a convex set.

## Main results

* `FurtherNotions.FiveTermTriangle.forall_im_pos_iff`.
* `FurtherNotions.FiveTermTriangle.contractibleSpace`.
-/

namespace FurtherNotions.FiveTermTriangle

open FurtherTheory.FlattenedBlochGroup Complex Set

/-- A point is inside the triangle with the vertices `0`, `1` and `y` exactly when its coordinates
with respect to `1` and `y` are positive and have a sum less than one. -/
theorem mem_interior_convexHull_iff {x y : ℂ} (hy : 0 < y.im) :
    x ∈ interior (convexHull ℝ {0, 1, y}) ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ x = t + s * y := by
  have hi : AffineIndependent ℝ ![(0 : ℂ), 1, y] := by
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (mem_insert 0 _)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv 1 (by simp)
    obtain ⟨r', hr'⟩ := hv y (by simp)
    simp only [real_smul, vadd_eq_add, add_zero] at hr hr'
    refine hy.ne' ?_
    have h₁ := congrArg Complex.re hr
    have h₂ := congrArg Complex.im hr
    have h₃ := congrArg Complex.im hr'
    simp only [one_re, one_im, re_ofReal_mul, im_ofReal_mul] at h₁ h₂ h₃
    have hr₀ : r ≠ 0 := fun h => by simp [h] at h₁
    rw [h₃, (mul_eq_zero.1 h₂.symm).resolve_left hr₀, mul_zero]
  let b : AffineBasis (Fin 3) ℝ ℂ := ⟨_, hi, (hi.affineSpan_eq_top_iff_card_eq_finrank_add_one).2
    (by simp)⟩
  have hb : range b = {0, 1, y} := by
    show range ![(0 : ℂ), 1, y] = _
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  have h₁ := b.sum_coord_apply_eq_one x
  have h₂ := b.linear_combination_coord_eq_self x
  rw [Fin.sum_univ_three] at h₁ h₂
  simp only [real_smul] at h₂
  have h₂ : (b.coord 0 x : ℂ) * 0 + b.coord 1 x * 1 + b.coord 2 x * y = x := h₂
  rw [← hb, b.interior_convexHull]
  constructor
  · intro h
    exact ⟨b.coord 2 x, b.coord 1 x, h 2, h 1, by linarith [h 0], by linear_combination -h₂⟩
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have e₂ : b.coord 2 (t + s * y) = s := mul_right_cancel₀ hy.ne' (by
      simpa using congrArg Complex.im h₂)
    have e₁ : b.coord 1 (t + s * y) = t := by
      have := congrArg Complex.re h₂
      rw [e₂] at this
      simpa using this
    rw [e₁, e₂] at h₁
    intro i
    fin_cases i
    · show 0 < b.coord 0 _
      linarith
    · exact e₁.symm ▸ ht
    · exact e₂.symm ▸ hs

/-- The sign of the imaginary part of a quotient. -/
theorem im_div_pos_iff {a b : ℂ} (hb : b ≠ 0) : 0 < (a / b).im ↔ 0 < a.im * b.re - a.re * b.im := by
  rw [div_im, ← sub_div, div_pos_iff_of_pos_right (normSq_pos.2 hb)]

/-- **The five shapes in the upper half-plane.** All five shapes of a five-term relation lie in the
upper half-plane exactly when `y` lies there and `x` inside the triangle `0`, `1`, `y`. -/
theorem forall_im_pos_iff {x y : ℂ} (h : (x, y) ∈ fivePairs) :
    (∀ i, 0 < (fiveShapes x y i).im) ↔ 0 < y.im ∧ x ∈ interior (convexHull ℝ {0, 1, y}) := by
  have hx : x ≠ 0 := h.1
  have hy : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm h.2.2.2.1)
  have key : (∀ i, 0 < (fiveShapes x y i).im) ↔ 0 < x.im ∧ 0 < y.im ∧ 0 < (y / x).im ∧
      0 < (y * (1 - x) / (x * (1 - y))).im ∧ 0 < ((1 - x) / (1 - y)).im := by
    rw [(fiveShapes_eq h).1]
    simp [Fin.forall_fin_succ]
  rw [key, im_div_pos_iff hx, im_div_pos_iff hy, im_div_pos_iff (mul_ne_zero hx hy)]
  constructor
  · rintro ⟨h₀, h₁, h₂, -, h₄⟩
    refine ⟨h₁, (mem_interior_convexHull_iff h₁).2 ⟨x.im / y.im, x.re - x.im / y.im * y.re,
      div_pos h₀ h₁, ?_, ?_, Complex.ext ?_ ?_⟩⟩
    · rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ h₁]
      linarith
    · rw [← sub_pos]
      have : 1 - (x.im / y.im + (x.re - x.im / y.im * y.re)) =
          ((1 - x).im * (1 - y).re - (1 - x).re * (1 - y).im) / y.im := by
        simp only [sub_im, sub_re, one_im, one_re]
        field_simp
        ring
      rw [this]
      exact div_pos h₄ h₁
    · simp
    · simp [h₁.ne']
  · rintro ⟨h₁, hx⟩
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mem_interior_convexHull_iff h₁).1 hx
    have hr : 0 < 1 - s - t := by linarith
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero, zero_add, zero_sub]
    refine ⟨mul_pos hs h₁, h₁, ?_, ?_, ?_⟩
    · have := mul_pos ht h₁
      linarith
    · have : 0 < y.im * (t * s * ((1 - y.re) ^ 2 + y.im ^ 2) + t * (1 - s - t) +
          (1 - s - t) * s * (y.re ^ 2 + y.im ^ 2)) := by positivity
      linarith
    · have := mul_pos hr h₁
      linarith

/-- The coordinates `(s, t)` of `x` and the point `y` form a convex set. -/
theorem convex_coordinates : Convex ℝ {w : (ℝ × ℝ) × ℂ |
    0 < w.1.1 ∧ 0 < w.1.2 ∧ w.1.1 + w.1.2 < 1 ∧ 0 < w.2.im} := by
  rintro ⟨⟨s, t⟩, y⟩ ⟨hs, ht, hst, hy⟩ ⟨⟨s', t'⟩, y'⟩ ⟨hs', ht', hst', hy'⟩ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, add_im, real_smul,
    im_ofReal_mul] at *
  obtain rfl : b = 1 - a := by linarith
  have key : ∀ c d : ℝ, 0 < c → 0 < d → 0 < a * c + (1 - a) * d := fun c d hc hd => by
    rcases ha.eq_or_lt with rfl | ha
    · simpa using hd
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hc) (mul_nonneg hb hd.le)
  refine ⟨key _ _ hs hs', key _ _ ht ht', ?_, key _ _ hy hy'⟩
  have := key (1 - (s + t)) (1 - (s' + t')) (by linarith) (by linarith)
  linarith

/-- **The pairs whose five shapes lie in the upper half-plane form a contractible space.** -/
theorem contractibleSpace : ContractibleSpace
    {u : ℂ × ℂ // u ∈ fivePairs ∧ ∀ i, 0 < (fiveShapes u.1 u.2 i).im} := by
  have := convex_coordinates.contractibleSpace ⟨((1 / 3, 1 / 3), I), by norm_num, by norm_num,
    by norm_num, by simp⟩
  have im_ne : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 ∧ z ≠ 1 := fun {z} hz =>
    ⟨fun h => by simp [h] at hz, fun h => by simp [h] at hz⟩
  have back : ∀ w : (ℝ × ℝ) × ℂ, 0 < w.1.1 ∧ 0 < w.1.2 ∧ w.1.1 + w.1.2 < 1 ∧ 0 < w.2.im →
      ((w.1.2 : ℂ) + w.1.1 * w.2, w.2) ∈ fivePairs ∧
        ∀ i, 0 < (fiveShapes (w.1.2 + w.1.1 * w.2) w.2 i).im := by
    rintro ⟨⟨s, t⟩, y⟩ ⟨hs, ht, hst, hy⟩
    have hx : 0 < ((t : ℂ) + s * y).im := by simpa using mul_pos hs hy
    have h : ((t : ℂ) + s * y, y) ∈ fivePairs := by
      refine ⟨(im_ne hx).1, (im_ne hx).2, (im_ne hy).1, (im_ne hy).2, fun h => ?_⟩
      have := congrArg Complex.im h
      simp only [add_im, ofReal_im, im_ofReal_mul, zero_add] at this
      have : s = 1 := mul_right_cancel₀ hy.ne' (this.trans (one_mul _).symm)
      linarith
    exact ⟨h, (forall_im_pos_iff h).2
      ⟨hy, (mem_interior_convexHull_iff hy).2 ⟨s, t, hs, ht, hst, rfl⟩⟩⟩
  have forth : ∀ u : ℂ × ℂ, u ∈ fivePairs → (∀ i, 0 < (fiveShapes u.1 u.2 i).im) →
      0 < u.2.im ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ u.1 = t + s * u.2 := fun u hu h => by
    obtain ⟨hy, hx⟩ := (forall_im_pos_iff hu).1 h
    exact ⟨hy, (mem_interior_convexHull_iff hy).1 hx⟩
  have coord : ∀ {y : ℂ} (s t : ℝ), 0 < y.im → ((t : ℂ) + s * y).im / y.im = s ∧
      ((t : ℂ) + s * y).re - ((t : ℂ) + s * y).im / y.im * y.re = t := fun s t hy => by
    have := hy.ne'
    constructor <;> simp [this]
  let e : {u : ℂ × ℂ // u ∈ fivePairs ∧ ∀ i, 0 < (fiveShapes u.1 u.2 i).im} ≃ₜ
      {w : (ℝ × ℝ) × ℂ | 0 < w.1.1 ∧ 0 < w.1.2 ∧ w.1.1 + w.1.2 < 1 ∧ 0 < w.2.im} :=
    { toFun := fun u => ⟨((u.1.1.im / u.1.2.im, u.1.1.re - u.1.1.im / u.1.2.im * u.1.2.re), u.1.2),
        by
          obtain ⟨hy, s, t, hs, ht, hst, hx⟩ := forth u.1 u.2.1 u.2.2
          obtain ⟨e₁, e₂⟩ := coord s t hy
          rw [← hx] at e₁ e₂
          exact ⟨e₁.symm ▸ hs, e₂.symm ▸ ht, by rw [e₂, e₁]; exact hst, hy⟩⟩
      invFun := fun w => ⟨((w.1.1.2 : ℂ) + w.1.1.1 * w.1.2, w.1.2), back w.1 w.2⟩
      left_inv := fun u => by
        obtain ⟨hy, s, t, -, -, -, hx⟩ := forth u.1 u.2.1 u.2.2
        obtain ⟨e₁, e₂⟩ := coord s t hy
        rw [← hx] at e₁ e₂
        refine Subtype.ext (Prod.ext ?_ rfl)
        simp only [e₂]
        rw [e₁]
        exact hx.symm
      right_inv := fun w => by
        obtain ⟨e₁, e₂⟩ := coord w.1.1.1 w.1.1.2 w.2.2.2.2
        exact Subtype.ext (Prod.ext (Prod.ext e₁ e₂) rfl)
      continuous_toFun := by
        have hy : ∀ u : {u : ℂ × ℂ // u ∈ fivePairs ∧ ∀ i, 0 < (fiveShapes u.1 u.2 i).im},
            u.1.2.im ≠ 0 := fun u => (forth u.1 u.2.1 u.2.2).1.ne'
        fun_prop (disch := exact hy _)
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

end FurtherNotions.FiveTermTriangle

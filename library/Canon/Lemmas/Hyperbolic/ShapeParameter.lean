/-
The shape parameter of an ideal tetrahedron: cross-ratio identities and Möbius invariance.
-/
import Canon.Hyperbolic.ShapeParameter
import Canon.Lemmas.Hyperbolic.IdealSimplex

/-!
# Lemmas on the shape parameter

The bracket `Hyperbolic.idealBracket` of two points at infinity, its behaviour under Möbius
transformations, and the resulting properties of the cross-ratio `Hyperbolic.shapeParameter`.
-/

noncomputable section

namespace Hyperbolic

open scoped OnePoint

/-- The bracket of two points of the boundary plane is their difference. -/
@[simp]
theorem idealBracket_coe_coe (x y : ℂ) :
    idealBracket (x : OnePoint ℂ) (y : OnePoint ℂ) = x - y := by
  simp [idealBracket, homogeneousCoord]

/-- The bracket of `∞` and a point of the boundary plane is `1`. -/
@[simp]
theorem idealBracket_infty_coe (y : ℂ) : idealBracket ∞ (y : OnePoint ℂ) = 1 := by
  simp [idealBracket, homogeneousCoord]

/-- The bracket of a point of the boundary plane and `∞` is `-1`. -/
@[simp]
theorem idealBracket_coe_infty (x : ℂ) : idealBracket (x : OnePoint ℂ) ∞ = -1 := by
  simp [idealBracket, homogeneousCoord]

/-- The bracket of `∞` and `∞` is `0`. -/
@[simp]
theorem idealBracket_infty_infty : idealBracket ∞ ∞ = 0 := by
  simp [idealBracket, homogeneousCoord]

/-- The bracket is antisymmetric. -/
theorem idealBracket_comm (x y : OnePoint ℂ) : idealBracket y x = -idealBracket x y := by
  rw [idealBracket, idealBracket]
  ring

/-- The bracket of two points at infinity vanishes exactly when they are equal. -/
theorem idealBracket_eq_zero_iff {x y : OnePoint ℂ} : idealBracket x y = 0 ↔ x = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => simp
    | coe y => simp
  | coe x =>
    induction y using OnePoint.rec with
    | infty => simp
    | coe y => simp [sub_eq_zero]

/-- The three-term relation of the brackets of four points at infinity:
`[a, b] [c, d] - [a, c] [b, d] + [a, d] [b, c] = 0`. -/
theorem idealBracket_plucker (a b c d : OnePoint ℂ) :
    idealBracket a b * idealBracket c d - idealBracket a c * idealBracket b d +
      idealBracket a d * idealBracket b c = 0 := by
  simp only [idealBracket]
  ring

/-- The homogeneous coordinates of the image of a point at infinity under the Möbius
transformation of a matrix `g` of `SL(2, ℂ)` are a nonzero multiple of the image under `g` of the
homogeneous coordinates of the point. -/
theorem exists_homogeneousCoord_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : OnePoint ℂ) :
    ∃ l : ℂ, l ≠ 0 ∧
      g 0 0 * (homogeneousCoord x).1 + g 0 1 * (homogeneousCoord x).2 =
        l * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL g • x)).1 ∧
      g 1 0 * (homogeneousCoord x).1 + g 1 1 * (homogeneousCoord x).2 =
        l * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL g • x)).2 := by
  have hdet := HalfSpaceAux.det_entries g
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases hc : g 1 0 = 0
    · have hc' : (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hc
      rw [if_pos hc']
      have ha : g 0 0 ≠ 0 := by
        rintro h0
        rw [h0, hc] at hdet
        simp at hdet
      exact ⟨g 0 0, ha, by simp [homogeneousCoord], by simp [homogeneousCoord, hc]⟩
    · have hc' : ¬ (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hc
      rw [if_neg hc']
      refine ⟨g 1 0, hc, ?_, ?_⟩
      · change g 0 0 * 1 + g 0 1 * 0 = g 1 0 * (g 0 0 / g 1 0)
        field_simp
        ring
      · change g 1 0 * 1 + g 1 1 * 0 = g 1 0 * 1
        ring
  | coe k =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases he : g 1 0 * k + g 1 1 = 0
    · have he' : (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * k +
          (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := he
      rw [if_pos he']
      have hn : g 0 0 * k + g 0 1 ≠ 0 := by
        intro h0
        have : (1 : ℂ) = 0 := by
          rw [← hdet]
          linear_combination g 0 0 * he - g 1 0 * h0
        exact one_ne_zero this
      refine ⟨g 0 0 * k + g 0 1, hn, ?_, ?_⟩
      · change g 0 0 * k + g 0 1 * 1 = (g 0 0 * k + g 0 1) * 1
        ring
      · change g 1 0 * k + g 1 1 * 1 = (g 0 0 * k + g 0 1) * 0
        rw [mul_one, he, mul_zero]
    · have he' : ¬ (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * k +
          (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := he
      rw [if_neg he']
      refine ⟨g 1 0 * k + g 1 1, he, ?_, ?_⟩
      · change g 0 0 * k + g 0 1 * 1 =
          (g 1 0 * k + g 1 1) * ((g 0 0 * k + g 0 1) / (g 1 0 * k + g 1 1))
        linear_combination (-1 : ℂ) * div_mul_cancel₀ (g 0 0 * k + g 0 1) he
      · change g 1 0 * k + g 1 1 * 1 = (g 1 0 * k + g 1 1) * 1
        ring

/-- The brackets of the images of two points at infinity under a Möbius transformation: for
each point `x` there is a nonzero factor `l x` such that `[x, y] = l x * l y * [g x, g y]`. -/
theorem exists_idealBracket_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ l : OnePoint ℂ → ℂ, (∀ x, l x ≠ 0) ∧ ∀ x y, idealBracket x y =
      l x * l y * idealBracket (Matrix.SpecialLinearGroup.toGL g • x)
        (Matrix.SpecialLinearGroup.toGL g • y) := by
  choose l hl h1 h2 using exists_homogeneousCoord_smul g
  refine ⟨l, hl, fun x y => ?_⟩
  have hdet := HalfSpaceAux.det_entries g
  simp only [idealBracket]
  linear_combination (-(homogeneousCoord x).1 * (homogeneousCoord y).2 +
    (homogeneousCoord x).2 * (homogeneousCoord y).1) * hdet +
    (g 1 0 * (homogeneousCoord y).1 + g 1 1 * (homogeneousCoord y).2) * h1 x +
    (l x * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL g • x)).1) * h2 y -
    (g 0 0 * (homogeneousCoord y).1 + g 0 1 * (homogeneousCoord y).2) * h2 x -
    (l x * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL g • x)).2) * h1 y

/-- **Möbius invariance.**  The shape parameter of the images of four points at infinity under
the Möbius transformation of a matrix of `SL(2, ℂ)` is the shape parameter of the four points. -/
theorem shapeParameter_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → OnePoint ℂ) :
    shapeParameter (fun i => Matrix.SpecialLinearGroup.toGL g • v i) = shapeParameter v := by
  obtain ⟨l, hl, h⟩ := exists_idealBracket_smul g
  have h0 := hl (v 0)
  have h1 := hl (v 1)
  have h2 := hl (v 2)
  have h3 := hl (v 3)
  simp only [shapeParameter]
  rw [h (v 0) (v 2), h (v 1) (v 3), h (v 0) (v 3), h (v 1) (v 2)]
  field_simp

/-- The shape parameter of `∞, v, u, t`, read at the edge from `∞` to `v`, is the invariant
`(t - v) / (u - v)` at `v` of the triangle `t`, `u`, `v`, the link of the vertex `∞`. -/
theorem shapeParameter_infty (v u t : ℂ) :
    shapeParameter ![∞, (v : OnePoint ℂ), (u : OnePoint ℂ), (t : OnePoint ℂ)] =
      (t - v) / (u - v) := by
  simp only [shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, idealBracket_infty_coe, idealBracket_coe_coe, one_mul]
  rw [← neg_sub t v, ← neg_sub u v, neg_div_neg_eq]

/-- The tetrahedron with vertices `∞`, `0`, `1`, `z` has the shape parameter `z`. -/
theorem shapeParameter_infty_zero_one (z : ℂ) :
    shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] =
      z := by
  rw [shapeParameter_infty, sub_zero, sub_zero, div_one]

/-- **Normal position.**  Four points at infinity, of which the first three are distinct and the
fourth differs from the first, are taken by a Möbius transformation to `∞`, `0`, `1` and their
shape parameter. -/
theorem exists_moebius_eq_infty_zero_one (v : Fin 4 → OnePoint ℂ) (h01 : v 0 ≠ v 1)
    (h02 : v 0 ≠ v 2) (h12 : v 1 ≠ v 2) (h03 : v 0 ≠ v 3) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (fun i => Matrix.SpecialLinearGroup.toGL g • v i) =
        ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
          ((shapeParameter v : ℂ) : OnePoint ℂ)] := by
  obtain ⟨g1, hg1⟩ := exists_moebius_smul_eq_infty (v 0)
  have hfin : ∀ i : Fin 4, v 0 ≠ v i →
      ∃ a : ℂ, Matrix.SpecialLinearGroup.toGL g1 • v i = a := by
    intro i hi
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1
      (fun h : Matrix.SpecialLinearGroup.toGL g1 • v i = ∞ =>
        hi (MulAction.injective (Matrix.SpecialLinearGroup.toGL g1) (hg1.trans h.symm)))
    exact ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := hfin 1 h01
  obtain ⟨b, hb⟩ := hfin 2 h02
  obtain ⟨c, hc⟩ := hfin 3 h03
  have hab : b - a ≠ 0 := by
    intro h
    have : a = b := (sub_eq_zero.1 h).symm
    subst this
    exact h12 (MulAction.injective (Matrix.SpecialLinearGroup.toGL g1) (ha.trans hb.symm))
  obtain ⟨g2, hg2, hcoe⟩ := exists_moebius_similarity (inv_ne_zero hab) (-(a / (b - a)))
  have key : (fun i => Matrix.SpecialLinearGroup.toGL (g2 * g1) • v i) =
      ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        (((c - a) / (b - a) : ℂ) : OnePoint ℂ)] := by
    funext i
    fin_cases i
    · change Matrix.SpecialLinearGroup.toGL (g2 * g1) • v 0 = ∞
      rw [map_mul, mul_smul, hg1, hg2]
    · change Matrix.SpecialLinearGroup.toGL (g2 * g1) • v 1 = ((0 : ℂ) : OnePoint ℂ)
      rw [map_mul, mul_smul, ha, hcoe]
      congr 1
      field_simp
      ring
    · change Matrix.SpecialLinearGroup.toGL (g2 * g1) • v 2 = ((1 : ℂ) : OnePoint ℂ)
      rw [map_mul, mul_smul, hb, hcoe]
      congr 1
      field_simp
      ring
    · change Matrix.SpecialLinearGroup.toGL (g2 * g1) • v 3 =
        (((c - a) / (b - a) : ℂ) : OnePoint ℂ)
      rw [map_mul, mul_smul, hc, hcoe]
      congr 1
      field_simp
      ring
  refine ⟨g2 * g1, ?_⟩
  have h := shapeParameter_smul (g2 * g1) v
  rw [key, shapeParameter_infty_zero_one] at h
  rw [key, h]

/-- The labels of the three edges at a vertex: for four distinct points at infinity the shape
parameters `z₁`, `z₂` read at the edges from `v 0` to `v 1` and from `v 0` to `v 3` satisfy
`1 - z₁ + z₁ z₂ = 0`. -/
theorem one_sub_shapeParameter_add (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    1 - shapeParameter v + shapeParameter v * shapeParameter ![v 0, v 3, v 1, v 2] = 0 := by
  have hne : ∀ i j : Fin 4, i ≠ j → idealBracket (v i) (v j) ≠ 0 := fun i j hij h =>
    hij (hv (idealBracket_eq_zero_iff.1 h))
  have h03 := hne 0 3 (by decide)
  have h12 := hne 1 2 (by decide)
  have h02 := hne 0 2 (by decide)
  have h13 := hne 1 3 (by decide)
  simp only [shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [idealBracket_comm (v 2) (v 3), idealBracket_comm (v 1) (v 3)]
  field_simp
  linear_combination idealBracket_plucker (v 0) (v 1) (v 2) (v 3)

/-- The labels of the three edges at a vertex: for four distinct points at infinity the shape
parameters read at the edges from `v 0` to `v 1`, to `v 3` and to `v 2` have the product `-1`. -/
theorem shapeParameter_mul_mul (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    shapeParameter v * shapeParameter ![v 0, v 3, v 1, v 2] *
      shapeParameter ![v 0, v 2, v 3, v 1] = -1 := by
  have hne : ∀ i j : Fin 4, i ≠ j → idealBracket (v i) (v j) ≠ 0 := fun i j hij h =>
    hij (hv (idealBracket_eq_zero_iff.1 h))
  have h03 := hne 0 3 (by decide)
  have h12 := hne 1 2 (by decide)
  have h02 := hne 0 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have h01 := hne 0 1 (by decide)
  have h23 := hne 2 3 (by decide)
  simp only [shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [idealBracket_comm (v 2) (v 3), idealBracket_comm (v 1) (v 3),
    idealBracket_comm (v 1) (v 2)]
  field_simp

/-- Opposite edges carry equal labels: the shape parameter read at the edge from `v 2` to `v 3`
is the shape parameter read at the edge from `v 0` to `v 1`. -/
theorem shapeParameter_opposite (v : Fin 4 → OnePoint ℂ) :
    shapeParameter ![v 2, v 3, v 0, v 1] = shapeParameter v := by
  simp only [shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [idealBracket_comm (v 0) (v 2), idealBracket_comm (v 1) (v 3),
    idealBracket_comm (v 1) (v 2), idealBracket_comm (v 0) (v 3)]
  ring

end Hyperbolic

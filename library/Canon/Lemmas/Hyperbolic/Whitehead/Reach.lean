/-
The chain argument on the Ford domain of the even matrices of the Picard group.
-/
import Canon.Lemmas.Hyperbolic.Whitehead.Ford
import Canon.Lemmas.Hyperbolic.Whitehead.Sheets

/-!
# The chain argument on the pyramid of the group of the Whitehead link

The pyramid is a Ford domain of the group of the even matrices of the Picard group (lower left
entry divisible by `1 + i`).  This file proves the induction principle that goes with it: an even
matrix that moves a point of the pyramid to a point of the pyramid is, up to sign, a product of
the six moves (the translations by `1`, `-1`, `i`, `-i` and the two half-turns), along a chain of
points of the pyramid.

The form of the second row of such a matrix has the value `1` at the point, since neither the
matrix nor its inverse can raise a point of the pyramid (`one_le_rowForm`).  If the lower left
entry is `0`, the matrix is, up to sign, a translation or a translation after the half-turn
`axisTurn`, and the translation is by `-1`, `0` or `1` in each direction.  Otherwise the point is
on the base hemisphere and the nine cases of `rowForm_le_one_cases` remain: the half-turn
`baseTurn` (the centre of the row is the centre of the square), a translation across a wall
first (the centre of a neighbouring square), or the half-turn `baseTurn` first, which leads from
a lower left entry of norm `4` to one of norm `2` (the midpoint of an edge).

* `Hyperbolic.Whitehead.reach_of_smul_mem`: the induction principle.
* `Hyperbolic.Whitehead.axisTurn_smul_mem_pyramid`: the half-turn `axisTurn` maps the pyramid to
  itself.
* `Hyperbolic.Whitehead.lt_baseTurn_smul_t`: the half-turn `baseTurn` lifts the points inside
  the open half-ball under the base.
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic.Whitehead

open UpperHalfSpace Picard

/-! ### The action of products and inverses -/

/-- The action of a product of two matrices of the Picard group. -/
theorem toSL_mul_smul (N M : SpecialLinearGroup (Fin 2) GaussianInt) (x : UpperHalfSpace) :
    toSL (N * M) • x = toSL N • toSL M • x := by
  rw [map_mul, mul_smul]

/-- The inverse of a matrix of the Picard group undoes its action. -/
theorem toSL_inv_smul_smul (M : SpecialLinearGroup (Fin 2) GaussianInt) (x : UpperHalfSpace) :
    toSL M⁻¹ • toSL M • x = x := by
  rw [← toSL_mul_smul, inv_mul_cancel, map_one, one_smul]

/-- The height of the image of a point under a matrix of the Picard group. -/
theorem toSL_smul_t (M : SpecialLinearGroup (Fin 2) GaussianInt) (x : UpperHalfSpace) :
    (toSL M • x).t = x.t / rowForm x (M 1 0, M 1 1) :=
  rfl

/-- (Heights) An even matrix that moves a point of the pyramid into the pyramid has the value `1`
of the form of its second row at the point: the height does not change. -/
theorem rowForm_eq_one_of_smul_mem {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : IsEven M)
    {x : UpperHalfSpace} (hx : x ∈ pyramid) (h : toSL M • x ∈ pyramid) :
    rowForm x (M 1 0, M 1 1) = 1 := by
  have h1 := one_le_rowForm hM hM.not_dvd hx
  have h2 := one_le_rowForm hM.inv hM.inv.not_dvd h
  have e1 := toSL_smul_t M x
  have e2 := toSL_smul_t M⁻¹ (toSL M • x)
  rw [toSL_inv_smul_smul, e1] at e2
  set r := rowForm x (M 1 0, M 1 1)
  set r' := rowForm (toSL M • x) ((M⁻¹ : SpecialLinearGroup (Fin 2) GaussianInt) 1 0,
    (M⁻¹ : SpecialLinearGroup (Fin 2) GaussianInt) 1 1)
  have ht := x.t_pos
  have hr : 0 < r := by linarith
  have hr' : 0 < r' := by linarith
  rw [div_div, eq_div_iff (by positivity)] at e2
  have e3 : r * r' = 1 := mul_left_cancel₀ ht.ne' (e2.trans (mul_one _).symm)
  nlinarith

/-! ### Translations -/

/-- The coordinates of the image of a point under a translation matrix. -/
theorem transl_smul_coords (m : GaussianInt) (x : UpperHalfSpace) :
    (toSL (transl m) • x).z.re = x.z.re + m.re ∧ (toSL (transl m) • x).z.im = x.z.im + m.im ∧
      (toSL (transl m) • x).t = x.t := by
  refine ⟨?_, ?_, transl_smul_t m x⟩
  · rw [transl_smul_z, add_re, GaussianInt.intCast_re]
  · rw [transl_smul_z, add_im, GaussianInt.intCast_im]

/-- The translation matrix of `0` is the unit matrix. -/
theorem transl_zero : transl 0 = 1 := by
  decide

/-- The second row of the product of a matrix of the Picard group with a translation matrix. -/
theorem mul_transl_apply (M : SpecialLinearGroup (Fin 2) GaussianInt) (m : GaussianInt) :
    (M * transl m) 1 0 = M 1 0 ∧ (M * transl m) 1 1 = M 1 0 * m + M 1 1 := by
  refine ⟨?_, ?_⟩ <;> rw [entry_mul] <;> simp [transl]

/-- A matrix is the product of its product with the translation matrix of `-m` and the
translation matrix of `m`. -/
theorem mul_transl_neg_mul_transl (M : SpecialLinearGroup (Fin 2) GaussianInt)
    (m : GaussianInt) : M * transl (-m) * transl m = M := by
  rw [mul_assoc, ← transl_add, neg_add_cancel, transl_zero, mul_one]

/-! ### The two half-turns -/

set_option maxRecDepth 100000 in
/-- The square of the half-turn `baseTurn` is the opposite of the unit matrix. -/
theorem baseTurn_mul_self : baseTurn * baseTurn = -1 := by
  decide

set_option maxRecDepth 100000 in
/-- The square of the half-turn `axisTurn` is the opposite of the unit matrix. -/
theorem axisTurn_mul_self : axisTurn * axisTurn = -1 := by
  decide

/-- A matrix is the product of the opposite of its product with a half-turn and the
half-turn. -/
theorem neg_mul_mul_of_mul_self {T : SpecialLinearGroup (Fin 2) GaussianInt} (hT : T * T = -1)
    (M : SpecialLinearGroup (Fin 2) GaussianInt) : -(M * T) * T = M := by
  rw [neg_mul, mul_assoc, hT, mul_neg, mul_one, neg_neg]

/-- The entries of the half-turn `axisTurn`, in `SL(2, ℂ)`. -/
theorem toSL_axisTurn : toSL axisTurn 0 0 = I ∧ toSL axisTurn 0 1 = 1 - I ∧
    toSL axisTurn 1 0 = 0 ∧ toSL axisTurn 1 1 = -I := by
  simp only [toSL_apply]
  refine ⟨?_, ?_, map_zero _, ?_⟩
  · show GaussianInt.toComplex ⟨0, 1⟩ = I
    rw [GaussianInt.toComplex_def']
    simp
  · show GaussianInt.toComplex ⟨1, -1⟩ = 1 - I
    rw [GaussianInt.toComplex_def']
    simp [sub_eq_add_neg]
  · show GaussianInt.toComplex ⟨0, -1⟩ = -I
    rw [GaussianInt.toComplex_def']
    simp

/-- The entries of the half-turn `baseTurn`, in `SL(2, ℂ)`. -/
theorem toSL_baseTurn : toSL baseTurn 0 0 = 1 ∧ toSL baseTurn 0 1 = -1 - I ∧
    toSL baseTurn 1 0 = 1 - I ∧ toSL baseTurn 1 1 = -1 := by
  simp only [toSL_apply]
  refine ⟨map_one _, ?_, ?_, ?_⟩
  · show GaussianInt.toComplex ⟨-1, -1⟩ = -1 - I
    rw [GaussianInt.toComplex_def']
    simp [sub_eq_add_neg]
  · show GaussianInt.toComplex ⟨1, -1⟩ = 1 - I
    rw [GaussianInt.toComplex_def']
    simp [sub_eq_add_neg]
  · show GaussianInt.toComplex (-1) = -1
    rw [map_neg, map_one]

/-- The denominator of the half-turn `axisTurn` is `1`. -/
theorem denom_axisTurn (x : UpperHalfSpace) : denom (toSL axisTurn) x = 1 := by
  obtain ⟨-, -, h10, h11⟩ := toSL_axisTurn
  simp [denom, h10, h11]

/-- The half-turn `axisTurn` preserves heights. -/
theorem axisTurn_smul_t (x : UpperHalfSpace) : (toSL axisTurn • x).t = x.t := by
  rw [smul_t, denom_axisTurn, div_one]

/-- The half-turn `axisTurn` is `z ↦ 1 + i - z` on the complex coordinate. -/
theorem axisTurn_smul_z (x : UpperHalfSpace) : (toSL axisTurn • x).z = 1 + I - x.z := by
  obtain ⟨h00, h01, h10, h11⟩ := toSL_axisTurn
  rw [smul_z, denom_axisTurn]
  simp only [h00, h01, h10, h11, zero_mul, zero_add, map_neg, conj_I, neg_neg, map_zero,
    mul_zero, add_zero, ofReal_one, div_one]
  linear_combination (x.z - 1) * I_mul_I

/-- (PATH) The half-turn `axisTurn` maps the pyramid to itself. -/
theorem axisTurn_smul_mem_pyramid {x : UpperHalfSpace} (hx : x ∈ pyramid) :
    toSL axisTurn • x ∈ pyramid := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  rw [normSq_apply] at h5
  have hre : (toSL axisTurn • x).z.re = 1 - x.z.re := by
    rw [axisTurn_smul_z]
    simp
  have him : (toSL axisTurn • x).z.im = 1 - x.z.im := by
    rw [axisTurn_smul_z]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hre]
    linarith
  · rw [hre]
    linarith
  · rw [him]
    linarith
  · rw [him]
    linarith
  · rw [normSq_apply, hre, him, axisTurn_smul_t]
    nlinarith

/-- The denominator of the half-turn `baseTurn` at `(z, t)` is
`2 (|z|² + t²) - 2 (Re z + Im z) + 1`. -/
theorem denom_baseTurn (x : UpperHalfSpace) : denom (toSL baseTurn) x =
    2 * (normSq x.z + x.t ^ 2) - 2 * (x.z.re + x.z.im) + 1 := by
  obtain ⟨-, -, h10, h11⟩ := toSL_baseTurn
  rw [denom, h10, h11]
  simp only [normSq_apply, add_re, mul_re, sub_re, one_re, I_re, sub_im, one_im, I_im, neg_re,
    add_im, mul_im, neg_im]
  ring

/-- (PATH) A point inside the open half-ball under the base is lifted by `baseTurn`. -/
theorem lt_baseTurn_smul_t {x : UpperHalfSpace} (h : normSq x.z + x.t ^ 2 < x.z.re + x.z.im) :
    x.t < (toSL baseTurn • x).t := by
  rw [smul_t, lt_div_iff₀ (denom_pos _ _), denom_baseTurn]
  nlinarith [x.t_pos]

/-- On the base hemisphere the half-turn `baseTurn` preserves heights and is
`z ↦ (1 - Im z) + i (1 - Re z)` on the complex coordinate. -/
theorem baseTurn_smul_of_base {x : UpperHalfSpace}
    (h : x.z.re + x.z.im = normSq x.z + x.t ^ 2) :
    (toSL baseTurn • x).z.re = 1 - x.z.im ∧ (toSL baseTurn • x).z.im = 1 - x.z.re ∧
      (toSL baseTurn • x).t = x.t := by
  have hden : denom (toSL baseTurn) x = 1 := by
    rw [denom_baseTurn, ← h]
    ring
  obtain ⟨h00, h01, h10, h11⟩ := toSL_baseTurn
  rw [normSq_apply] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_z, hden, h00, h01, h10, h11]
    simp only [ofReal_one, div_one, add_re, mul_re, sub_re, one_re, I_re, sub_im, one_im, I_im,
      neg_re, add_im, mul_im, neg_im, conj_re, conj_im, map_add, map_mul, map_sub, map_one,
      conj_I, map_neg, ← ofReal_pow, ofReal_re, ofReal_im]
    linarith
  · rw [smul_z, hden, h00, h01, h10, h11]
    simp only [ofReal_one, div_one, add_re, mul_re, sub_re, one_re, I_re, sub_im, one_im, I_im,
      neg_re, add_im, mul_im, neg_im, conj_re, conj_im, map_add, map_mul, map_sub, map_one,
      conj_I, map_neg, ← ofReal_pow, ofReal_re, ofReal_im]
    linarith
  · rw [smul_t, hden, div_one]

/-- The half-turn `baseTurn` maps the base of the pyramid to itself. -/
theorem baseTurn_smul_mem_pyramid {x : UpperHalfSpace} (hx : x ∈ pyramid)
    (h : x.z.re + x.z.im = normSq x.z + x.t ^ 2) :
    toSL baseTurn • x ∈ pyramid ∧ (toSL baseTurn • x).z.re + (toSL baseTurn • x).z.im =
      normSq (toSL baseTurn • x).z + (toSL baseTurn • x).t ^ 2 := by
  obtain ⟨hre, him, ht⟩ := baseTurn_smul_of_base h
  obtain ⟨h1, h2, h3, h4, -⟩ := hx
  have e : (toSL baseTurn • x).z.re + (toSL baseTurn • x).z.im =
      normSq (toSL baseTurn • x).z + (toSL baseTurn • x).t ^ 2 := by
    rw [normSq_apply] at h ⊢
    rw [hre, him, ht]
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, e.le⟩, e⟩
  · rw [hre]
    linarith
  · rw [hre]
    linarith
  · rw [him]
    linarith
  · rw [him]
    linarith

/-! ### The chain argument -/

section Reach

variable {P : UpperHalfSpace → SpecialLinearGroup (Fin 2) GaussianInt → Prop}

/-- A translation by `1`, `0` or `-1` in one of the two directions between points of the pyramid
is a move or the unit matrix. -/
theorem reach_transl_of_eq (hone : ∀ x, P x 1)
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k)) {m : GaussianInt}
    (hm : m = 0 ∨ ∃ k, move k = transl m) {x : UpperHalfSpace} (hx : x ∈ pyramid)
    (h : toSL (transl m) • x ∈ pyramid) : P x (transl m) := by
  rcases hm with rfl | ⟨k, hk⟩
  · rw [transl_zero]
    exact hone x
  · rw [← hk] at h ⊢
    exact hmove k x hx h

/-- An integer `a` with `0 ≤ u + a ≤ 1` for some `0 ≤ u ≤ 1` is `-1`, `0` or `1`. -/
theorem eq_of_add_mem_unit {u : ℝ} {a : ℤ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (h2 : 0 ≤ u + a)
    (h3 : u + a ≤ 1) : a = -1 ∨ a = 0 ∨ a = 1 := by
  have ha1 : ((-1 : ℤ) : ℝ) ≤ a := by
    push_cast
    linarith
  have ha2 : (a : ℝ) ≤ ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h4 := Int.cast_le.1 ha1
  have h5 := Int.cast_le.1 ha2
  omega

/-- (Step 1, translations) A translation matrix that moves a point of the pyramid into the
pyramid is a product of at most two moves along points of the pyramid. -/
theorem reach_transl (hone : ∀ x, P x 1)
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k)) (m : GaussianInt)
    {x : UpperHalfSpace} (hx : x ∈ pyramid) (h : toSL (transl m) • x ∈ pyramid) :
    P x (transl m) := by
  have e : transl m = transl ⟨0, m.im⟩ * transl ⟨m.re, 0⟩ := by
    rw [← transl_add]
    congr 1
    ext <;> simp
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  obtain ⟨y1, y2, y3, y4, -⟩ := id h
  obtain ⟨hre, him, -⟩ := transl_smul_coords m x
  rw [hre] at y1 y2
  rw [him] at y3 y4
  obtain ⟨hre', him', ht'⟩ := transl_smul_coords ⟨m.re, 0⟩ x
  have hx' : toSL (transl ⟨m.re, 0⟩) • x ∈ pyramid := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hre']
      exact y1
    · rw [hre']
      exact y2
    · rw [him']
      simpa using x3
    · rw [him']
      simpa using x4
    · rw [normSq_apply] at x5 ⊢
      rw [hre', him', ht']
      simp only [Int.cast_zero, add_zero]
      rcases eq_of_add_mem_unit x1 x2 y1 y2 with ha | ha | ha <;> rw [ha] at y1 y2 ⊢ <;>
        push_cast at y1 y2 ⊢ <;> nlinarith
  have h1 : P x (transl ⟨m.re, 0⟩) := by
    refine reach_transl_of_eq hone hmove ?_ ⟨x1, x2, x3, x4, x5⟩ hx'
    rcases eq_of_add_mem_unit x1 x2 y1 y2 with ha | ha | ha <;> rw [ha]
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl⟩
  have h2 : P (toSL (transl ⟨m.re, 0⟩) • x) (transl ⟨0, m.im⟩) := by
    refine reach_transl_of_eq hone hmove ?_ hx' ?_
    · rcases eq_of_add_mem_unit x3 x4 y3 y4 with ha | ha | ha <;> rw [ha]
      · exact Or.inr ⟨3, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨2, rfl⟩
    · rw [← toSL_mul_smul, ← e]
      exact h
  rw [e]
  exact hcomp x _ _ h1 h2

/-- (Step 1, the matrices `!![1, m; 0, 1]`) An upper triangular matrix with upper left entry
`1` is a translation matrix. -/
theorem reach_of_unipotent (hone : ∀ x, P x 1)
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} (h10 : M 1 0 = 0) (h00 : M 0 0 = 1)
    {x : UpperHalfSpace} (hx : x ∈ pyramid) (h : toSL M • x ∈ pyramid) : P x M := by
  have h11 : M 1 1 = 1 := by
    have := entry_det M
    rw [h10, h00, mul_zero, sub_zero, one_mul] at this
    exact this
  obtain ⟨m, rfl⟩ : ∃ m, M = transl m := by
    refine ⟨M 0 1, Subtype.ext (Matrix.ext fun i j => ?_)⟩
    fin_cases i <;> fin_cases j <;> simp [transl, h10, h00, h11]
  exact reach_transl hone hcomp hmove m hx h

/-- (Step 1, the matrices `!![i, b; 0, -i]`) An upper triangular matrix with upper left entry
`i` is the product of a translation matrix and the half-turn `axisTurn`. -/
theorem reach_of_turn (hone : ∀ x, P x 1)
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} (h10 : M 1 0 = 0) (h00 : M 0 0 = ⟨0, 1⟩)
    {x : UpperHalfSpace} (hx : x ∈ pyramid) (h : toSL M • x ∈ pyramid) : P x M := by
  have hN := neg_mul_mul_of_mul_self axisTurn_mul_self M
  have e10 : (-(M * axisTurn)) 1 0 = 0 := by
    rw [neg_apply, entry_mul, h10]
    simp [axisTurn]
  have e00 : (-(M * axisTurn)) 0 0 = 1 := by
    rw [neg_apply, entry_mul, h00]
    simp only [axisTurn, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, mul_zero, add_zero]
    decide
  have h1 : P x axisTurn := hmove 5 x hx (axisTurn_smul_mem_pyramid hx)
  have h2 : P (toSL axisTurn • x) (-(M * axisTurn)) := by
    refine reach_of_unipotent hone hcomp hmove e10 e00 (axisTurn_smul_mem_pyramid hx) ?_
    rw [← toSL_mul_smul, hN]
    exact h
  have h3 := hcomp x _ _ h1 h2
  rwa [hN] at h3

/-- A Gaussian integer with an inverse is `1`, `-1`, `i` or `-i`. -/
theorem eq_of_mul_eq_one {a d : GaussianInt} (h : a * d = 1) :
    a = 1 ∨ a = -1 ∨ a = ⟨0, 1⟩ ∨ a = ⟨0, -1⟩ := by
  have hn : a.norm * d.norm = 1 := by
    rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_one]
  have ha : a.norm = 1 := Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg a) hn
  rw [Zsqrtd.norm_def] at ha
  have h1 : -1 ≤ a.re ∧ a.re ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg a.im]
  have h2 : -1 ≤ a.im ∧ a.im ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg a.re]
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  interval_cases hr : a.re <;> interval_cases hi : a.im <;> simp at ha
  · exact Or.inr (Or.inl (Zsqrtd.ext hr hi))
  · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext hr hi)))
  · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext hr hi)))
  · exact Or.inl (Zsqrtd.ext hr hi)

/-- (Step 1) An upper triangular matrix of the Picard group that moves a point of the pyramid
into the pyramid is, up to sign, a product of moves along points of the pyramid. -/
theorem reach_of_lower_left_eq_zero (hone : ∀ x, P x 1) (hneg : ∀ x M, P x M → P x (-M))
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} (h10 : M 1 0 = 0)
    {x : UpperHalfSpace} (hx : x ∈ pyramid) (h : toSL M • x ∈ pyramid) : P x M := by
  have hdet := entry_det M
  rw [h10, mul_zero, sub_zero] at hdet
  have hneg10 : (-M) 1 0 = 0 := by
    rw [neg_apply, h10, neg_zero]
  have hneg' : toSL (-M) • x ∈ pyramid := by
    rw [toSL_neg_smul]
    exact h
  rcases eq_of_mul_eq_one hdet with h00 | h00 | h00 | h00
  · exact reach_of_unipotent hone hcomp hmove h10 h00 hx h
  · have h1 : P x (-M) := by
      refine reach_of_unipotent hone hcomp hmove hneg10 ?_ hx hneg'
      rw [neg_apply, h00, neg_neg]
    have h2 := hneg x _ h1
    rwa [neg_neg] at h2
  · exact reach_of_turn hone hcomp hmove h10 h00 hx h
  · have h1 : P x (-M) := by
      refine reach_of_turn hone hcomp hmove hneg10 ?_ hx hneg'
      rw [neg_apply, h00]
      decide
    have h2 := hneg x _ h1
    rwa [neg_neg] at h2

/-- (Step 2, case A) An even matrix whose centre `-d / c` is `(1 + i) / 2` and which moves a
point of the base of the pyramid into the pyramid is the half-turn `baseTurn` followed by an
upper triangular matrix. -/
theorem reach_of_centre (hone : ∀ x, P x 1) (hneg : ∀ x M, P x M → P x (-M))
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} {x : UpperHalfSpace} (hx : x ∈ pyramid)
    (h : toSL M • x ∈ pyramid) (hb : x.z.re + x.z.im = normSq x.z + x.t ^ 2)
    (hA : 2 * M 1 1 = -(⟨1, 1⟩ * M 1 0)) : P x M := by
  have hN := neg_mul_mul_of_mul_self baseTurn_mul_self M
  have e10 : (-(M * baseTurn)) 1 0 = 0 := by
    rw [neg_apply, entry_mul]
    simp only [baseTurn, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    rw [Zsqrtd.ext_iff] at hA ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_add,
      Zsqrtd.im_add, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_zero, Zsqrtd.im_zero,
      Zsqrtd.re_one, Zsqrtd.im_one] at hA ⊢
    constructor <;> omega
  obtain ⟨hx', -⟩ := baseTurn_smul_mem_pyramid hx hb
  have h1 : P x baseTurn := hmove 4 x hx hx'
  have h2 : P (toSL baseTurn • x) (-(M * baseTurn)) := by
    refine reach_of_lower_left_eq_zero hone hneg hcomp hmove e10 hx' ?_
    rw [← toSL_mul_smul, hN]
    exact h
  have h3 := hcomp x _ _ h1 h2
  rwa [hN] at h3

/-- (Step 2, cases B) An even matrix whose centre is the centre of a neighbouring square, at a
point of the base on the common wall: first the translation across the wall, a move, then
case A. -/
theorem reach_of_wall (hone : ∀ x, P x 1) (hneg : ∀ x M, P x M → P x (-M))
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} {x : UpperHalfSpace} (hx : x ∈ pyramid)
    (h : toSL M • x ∈ pyramid) (k : Fin 6) {m : GaussianInt} (hk : move k = transl m)
    (hx' : toSL (transl m) • x ∈ pyramid)
    (hb' : (toSL (transl m) • x).z.re + (toSL (transl m) • x).z.im =
      normSq (toSL (transl m) • x).z + (toSL (transl m) • x).t ^ 2)
    (hB : 2 * (M 1 1 - M 1 0 * m) = -(⟨1, 1⟩ * M 1 0)) : P x M := by
  have hN := mul_transl_neg_mul_transl M m
  obtain ⟨e10, e11⟩ := mul_transl_apply M (-m)
  have h1 : P x (transl m) := by
    rw [← hk] at hx' ⊢
    exact hmove k x hx hx'
  have h2 : P (toSL (transl m) • x) (M * transl (-m)) := by
    refine reach_of_centre hone hneg hcomp hmove hx' ?_ hb' ?_
    · rw [← toSL_mul_smul, hN]
      exact h
    · rw [e10, e11, ← hB]
      ring
  have h3 := hcomp x _ _ h1 h2
  rwa [hN] at h3

/-- The translate of a point of the base of the pyramid on a wall across that wall is a point
of the base of the pyramid. -/
theorem transl_smul_mem_pyramid_of_wall {x : UpperHalfSpace} (hx : x ∈ pyramid)
    (hb : x.z.re + x.z.im = normSq x.z + x.t ^ 2) {m : GaussianInt}
    (hm : (m = 1 ∧ x.z.re = 0) ∨ (m = -1 ∧ x.z.re = 1) ∨ (m = ⟨0, 1⟩ ∧ x.z.im = 0) ∨
      (m = ⟨0, -1⟩ ∧ x.z.im = 1)) :
    toSL (transl m) • x ∈ pyramid ∧
      (toSL (transl m) • x).z.re + (toSL (transl m) • x).z.im =
        normSq (toSL (transl m) • x).z + (toSL (transl m) • x).t ^ 2 := by
  obtain ⟨hre, him, ht⟩ := transl_smul_coords m x
  obtain ⟨h1, h2, h3, h4, -⟩ := hx
  have e : (toSL (transl m) • x).z.re + (toSL (transl m) • x).z.im =
      normSq (toSL (transl m) • x).z + (toSL (transl m) • x).t ^ 2 := by
    rw [normSq_apply] at hb ⊢
    rw [hre, him, ht]
    rcases hm with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;>
      simp only [Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_neg, Zsqrtd.im_neg, Int.cast_one,
        Int.cast_zero, Int.cast_neg, neg_zero] <;> rw [hw] at hb ⊢ <;> linarith
  refine ⟨⟨?_, ?_, ?_, ?_, e.le⟩, e⟩ <;>
    rcases hm with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;>
    simp only [hre, him, Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_neg, Zsqrtd.im_neg,
      Int.cast_one, Int.cast_zero, Int.cast_neg, neg_zero] <;> linarith

/-- (Step 2, cases A and B) An even matrix whose centre is the centre of the square or of a
neighbouring square, and which moves a point of the base of the pyramid (on the common wall)
into the pyramid, is a product of moves along points of the pyramid, up to sign. -/
theorem reach_of_cases (hone : ∀ x, P x 1) (hneg : ∀ x M, P x M → P x (-M))
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} {x : UpperHalfSpace} (hx : x ∈ pyramid)
    (h : toSL M • x ∈ pyramid) (hb : x.z.re + x.z.im = normSq x.z + x.t ^ 2)
    (hc : 2 * M 1 1 = -(⟨1, 1⟩ * M 1 0) ∨ (x.z.re = 0 ∧ 2 * M 1 1 = ⟨1, -1⟩ * M 1 0) ∨
      (x.z.re = 1 ∧ 2 * M 1 1 = -(⟨3, 1⟩ * M 1 0)) ∨
      (x.z.im = 0 ∧ 2 * M 1 1 = -(⟨1, -1⟩ * M 1 0)) ∨
      (x.z.im = 1 ∧ 2 * M 1 1 = -(⟨1, 3⟩ * M 1 0))) : P x M := by
  rcases hc with hA | ⟨hw, hr⟩ | ⟨hw, hr⟩ | ⟨hw, hr⟩ | ⟨hw, hr⟩
  · exact reach_of_centre hone hneg hcomp hmove hx h hb hA
  · obtain ⟨hx', hb'⟩ := transl_smul_mem_pyramid_of_wall hx hb (Or.inl ⟨rfl, hw⟩)
    refine reach_of_wall hone hneg hcomp hmove hx h 0 rfl hx' hb' ?_
    rw [Zsqrtd.ext_iff] at hr ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_sub,
      Zsqrtd.im_sub, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_one, Zsqrtd.im_one] at hr ⊢
    constructor <;> omega
  · obtain ⟨hx', hb'⟩ := transl_smul_mem_pyramid_of_wall hx hb (Or.inr (Or.inl ⟨rfl, hw⟩))
    refine reach_of_wall hone hneg hcomp hmove hx h 1 rfl hx' hb' ?_
    rw [Zsqrtd.ext_iff] at hr ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_sub,
      Zsqrtd.im_sub, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_one, Zsqrtd.im_one] at hr ⊢
    constructor <;> omega
  · obtain ⟨hx', hb'⟩ :=
      transl_smul_mem_pyramid_of_wall hx hb (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩)))
    refine reach_of_wall hone hneg hcomp hmove hx h 2 rfl hx' hb' ?_
    rw [Zsqrtd.ext_iff] at hr ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_sub,
      Zsqrtd.im_sub, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hr ⊢
    constructor <;> omega
  · obtain ⟨hx', hb'⟩ :=
      transl_smul_mem_pyramid_of_wall hx hb (Or.inr (Or.inr (Or.inr ⟨rfl, hw⟩)))
    refine reach_of_wall hone hneg hcomp hmove hx h 3 rfl hx' hb' ?_
    rw [Zsqrtd.ext_iff] at hr ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_sub,
      Zsqrtd.im_sub, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hr ⊢
    constructor <;> omega

/-- (Cases A and B) The induction principle for the even matrices whose lower left entry does
not have norm `4`. -/
theorem reach_of_norm_ne_four (hone : ∀ x, P x 1) (hneg : ∀ x M, P x M → P x (-M))
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : IsEven M) {x : UpperHalfSpace}
    (hx : x ∈ pyramid) (h : toSL M • x ∈ pyramid) (h4 : (M 1 0).norm ≠ 4) : P x M := by
  by_cases hc : M 1 0 = 0
  · exact reach_of_lower_left_eq_zero hone hneg hcomp hmove hc hx h
  obtain ⟨hb, hcases⟩ := rowForm_le_one_cases hM hM.not_dvd hc hx
    (rowForm_eq_one_of_smul_mem hM hx h).le
  rcases hcases with hA | hB | hB | hB | hB | ⟨hC, -⟩ | ⟨hC, -⟩ | ⟨hC, -⟩ | ⟨hC, -⟩
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inl hA)
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inr (Or.inl hB))
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inr (Or.inr (Or.inl hB)))
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inr (Or.inr (Or.inr (Or.inl hB))))
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inr (Or.inr (Or.inr (Or.inr hB))))
  · exact absurd hC h4
  · exact absurd hC h4
  · exact absurd hC h4
  · exact absurd hC h4

/-- A Gaussian integer `e` with `2 e = w c`, where `w` has norm `2` and `c` has norm `4`, has
norm `2`. -/
theorem norm_eq_two_of_two_mul_eq {c e w : GaussianInt} (h : 2 * e = w * c) (hw : w.norm = 2)
    (hc : c.norm = 4) : e.norm = 2 := by
  have h1 := congrArg Zsqrtd.norm h
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hw, hc] at h1
  have h2 : (2 : GaussianInt).norm = 4 := by
    decide
  rw [h2] at h1
  omega

/-- (Step 2, cases C) An even matrix whose centre is the midpoint of an edge of the square, at
a point of the base: the half-turn `baseTurn`, a move, leads to a matrix whose lower left entry
has norm `2`. -/
theorem reach_of_edge (hone : ∀ x, P x 1) (hneg : ∀ x M, P x M → P x (-M))
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : IsEven M) {x : UpperHalfSpace}
    (hx : x ∈ pyramid) (h : toSL M • x ∈ pyramid)
    (hb : x.z.re + x.z.im = normSq x.z + x.t ^ 2) (hC : (M 1 0).norm = 4) {w : GaussianInt}
    (hw : w.norm = 2) (hr : 2 * -(M 1 0 + M 1 1 * ⟨1, -1⟩) = w * M 1 0) : P x M := by
  have hN := neg_mul_mul_of_mul_self baseTurn_mul_self M
  have e10 : (-(M * baseTurn)) 1 0 = -(M 1 0 + M 1 1 * ⟨1, -1⟩) := by
    rw [neg_apply, entry_mul]
    simp [baseTurn]
  obtain ⟨hx', -⟩ := baseTurn_smul_mem_pyramid hx hb
  have h1 : P x baseTurn := hmove 4 x hx hx'
  have h2 : P (toSL baseTurn • x) (-(M * baseTurn)) := by
    have hB : IsEven baseTurn := isEven_move 4
    refine reach_of_norm_ne_four hone hneg hcomp hmove (hM.mul hB).neg hx' ?_ ?_
    · rw [← toSL_mul_smul, hN]
      exact h
    · rw [e10, norm_eq_two_of_two_mul_eq hr hw hC]
      decide
  have h3 := hcomp x _ _ h1 h2
  rwa [hN] at h3

end Reach

/-- (PATH) Induction principle for the even matrices that move a point of the pyramid into the
pyramid: such a matrix is, up to sign, a product of moves along a chain of points of the
pyramid. -/
theorem reach_of_smul_mem (P : UpperHalfSpace → SpecialLinearGroup (Fin 2) GaussianInt → Prop)
    (hone : ∀ x, P x 1) (hneg : ∀ x M, P x M → P x (-M))
    (hcomp : ∀ x M N, P x M → P (toSL M • x) N → P x (N * M))
    (hmove : ∀ k x, x ∈ pyramid → toSL (move k) • x ∈ pyramid → P x (move k))
    {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : IsEven M) {x : UpperHalfSpace}
    (hx : x ∈ pyramid) (h : toSL M • x ∈ pyramid) : P x M := by
  by_cases h4 : (M 1 0).norm = 4
  swap
  · exact reach_of_norm_ne_four hone hneg hcomp hmove hM hx h h4
  have hc : M 1 0 ≠ 0 := by
    intro h0
    rw [h0] at h4
    revert h4
    decide
  obtain ⟨hb, hcases⟩ := rowForm_le_one_cases hM hM.not_dvd hc hx
    (rowForm_eq_one_of_smul_mem hM hx h).le
  rcases hcases with hA | hB | hB | hB | hB | ⟨-, -, hr⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inl hA)
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inr (Or.inl hB))
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inr (Or.inr (Or.inl hB)))
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inr (Or.inr (Or.inr (Or.inl hB))))
  · exact reach_of_cases hone hneg hcomp hmove hx h hb (Or.inr (Or.inr (Or.inr (Or.inr hB))))
  · refine reach_of_edge hone hneg hcomp hmove hM hx h hb h4 (w := ⟨-1, 1⟩) (by decide) ?_
    rw [Zsqrtd.ext_iff] at hr ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_add,
      Zsqrtd.im_add, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hr ⊢
    constructor <;> omega
  · refine reach_of_edge hone hneg hcomp hmove hM hx h hb h4 (w := ⟨1, -1⟩) (by decide) ?_
    rw [Zsqrtd.ext_iff] at hr ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_add,
      Zsqrtd.im_add, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hr ⊢
    constructor <;> omega
  · refine reach_of_edge hone hneg hcomp hmove hM hx h hb h4 (w := ⟨-1, -1⟩) (by decide) ?_
    rw [Zsqrtd.ext_iff] at hr ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_add,
      Zsqrtd.im_add, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hr ⊢
    constructor <;> omega
  · refine reach_of_edge hone hneg hcomp hmove hM hx h hb h4 (w := ⟨1, 1⟩) (by decide) ?_
    rw [Zsqrtd.ext_iff] at hr ⊢
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_add,
      Zsqrtd.im_add, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hr ⊢
    constructor <;> omega

end Hyperbolic.Whitehead

end

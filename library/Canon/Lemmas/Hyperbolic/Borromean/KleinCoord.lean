/-
Klein coordinates on the upper half-space and the symmetries of the regular ideal octahedron.
-/
import Canon.Hyperbolic.BorromeanStructure
import Canon.Lemmas.Hyperbolic.Borromean.Chamber

/-!
# Klein coordinates and the symmetries of the regular ideal octahedron

The Klein coordinates `Hyperbolic.IsBorromeanStructure.kleinCoord` identify the upper half-space
with the open unit ball of `ℝ³`.  This file computes, in these coordinates:

* the reflections `refl 0`, `refl 2`, `refl 4` in the planes `Re z = 0`, `Im z = 0` and in the unit
  hemisphere centred at `0`: the changes of sign of the three coordinates;
* the rotation `Hyperbolic.Borromean.turn`, the Möbius transformation `z ↦ i (z + 1) / (z - 1)`:
  the cyclic permutation of the coordinates;
* the reflection `Hyperbolic.Borromean.faceRefl` in the vertical plane over the line
  `Re z + Im z = 1`, the plane of a face of the regular ideal octahedron;
* the chamber `Hyperbolic.Borromean.chamber` of the right-angled reflection group and the planes
  of its faces.
-/

open Complex ComplexConjugate Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace IsBorromeanStructure

/-! ### Klein coordinates -/

/-- The number `|z|² + t²` is positive at every point of the upper half-space. -/
theorem normSq_add_sq_pos (p : UpperHalfSpace) : 0 < normSq p.z + p.t ^ 2 :=
  add_pos_of_nonneg_of_pos (normSq_nonneg _) (pow_pos p.t_pos 2)

/-- The first Klein coordinate. -/
theorem kleinCoord_zero (p : UpperHalfSpace) :
    kleinCoord p 0 = 2 * p.z.re / (normSq p.z + p.t ^ 2 + 1) := rfl

/-- The second Klein coordinate. -/
theorem kleinCoord_one (p : UpperHalfSpace) :
    kleinCoord p 1 = 2 * p.z.im / (normSq p.z + p.t ^ 2 + 1) := rfl

/-- The third Klein coordinate. -/
theorem kleinCoord_two (p : UpperHalfSpace) :
    kleinCoord p 2 = (normSq p.z + p.t ^ 2 - 1) / (normSq p.z + p.t ^ 2 + 1) := rfl

/-- The squares of the Klein coordinates of the point `(z, t)` add up to
`1 - 4 t² / (|z|² + t² + 1)²`. -/
theorem one_sub_sum_sq_kleinCoord (p : UpperHalfSpace) :
    1 - ∑ j, kleinCoord p j ^ 2 = 4 * p.t ^ 2 / (normSq p.z + p.t ^ 2 + 1) ^ 2 := by
  have hN := normSq_add_sq_pos p
  rw [Fin.sum_univ_three, kleinCoord_zero, kleinCoord_one, kleinCoord_two]
  have h : normSq p.z = p.z.re ^ 2 + p.z.im ^ 2 := by rw [normSq_apply]; ring
  rw [h] at hN ⊢
  field_simp
  ring

/-- The Klein coordinates of a point lie in the open unit ball. -/
theorem sum_sq_kleinCoord_lt_one (p : UpperHalfSpace) : ∑ j, kleinCoord p j ^ 2 < 1 := by
  have h := one_sub_sum_sq_kleinCoord p
  have hN := normSq_add_sq_pos p
  have : 0 < 4 * p.t ^ 2 / (normSq p.z + p.t ^ 2 + 1) ^ 2 := by
    have := p.t_pos
    positivity
  linarith

/-- Two points of the upper half-space with the same Klein coordinates are equal. -/
theorem kleinCoord_injective : Function.Injective kleinCoord := by
  intro p q h
  have hp := normSq_add_sq_pos p
  have hq := normSq_add_sq_pos q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [kleinCoord_zero, kleinCoord_one, kleinCoord_two] at h0 h1 h2
  have hN : normSq p.z + p.t ^ 2 = normSq q.z + q.t ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    linarith
  rw [hN] at h0 h1
  have hne : normSq q.z + q.t ^ 2 + 1 ≠ 0 := by positivity
  have hre : p.z.re = q.z.re := by
    have := (div_left_inj' hne).1 h0
    linarith
  have him : p.z.im = q.z.im := by
    have := (div_left_inj' hne).1 h1
    linarith
  have hz : p.z = q.z := Complex.ext hre him
  refine UpperHalfSpace.ext hz ?_
  rw [hz] at hN
  have ht : p.t ^ 2 = q.t ^ 2 := by linarith
  exact (sq_eq_sq₀ p.t_pos.le q.t_pos.le).1 ht

/-- Every point of the open unit ball of `ℝ³` is the vector of Klein coordinates of a point of the
upper half-space. -/
theorem exists_kleinCoord_eq {k : Fin 3 → ℝ} (hk : ∑ j, k j ^ 2 < 1) :
    ∃ p : UpperHalfSpace, kleinCoord p = k := by
  rw [Fin.sum_univ_three] at hk
  have h2 : k 2 < 1 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2 + 1)]
  have hD : 0 < 1 - k 2 := by linarith
  have hs : 0 < 1 - (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by linarith
  refine ⟨UpperHalfSpace.mk ⟨k 0 / (1 - k 2), k 1 / (1 - k 2)⟩
    (√(1 - (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) / (1 - k 2)) (div_pos (Real.sqrt_pos.2 hs) hD), ?_⟩
  have hN : normSq (⟨k 0 / (1 - k 2), k 1 / (1 - k 2)⟩ : ℂ) +
      (√(1 - (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) / (1 - k 2)) ^ 2 = (1 + k 2) / (1 - k 2) := by
    rw [normSq_mk, div_pow, Real.sq_sqrt hs.le]
    field_simp
    ring
  funext j
  fin_cases j
  · change kleinCoord _ 0 = k 0
    rw [kleinCoord_zero, mk_z, mk_t, hN]
    field_simp
    ring
  · change kleinCoord _ 1 = k 1
    rw [kleinCoord_one, mk_z, mk_t, hN]
    field_simp
    ring
  · change kleinCoord _ 2 = k 2
    rw [kleinCoord_two, mk_z, mk_t, hN]
    field_simp
    ring

/-- The number `2 - (k₀ + k₁ + k₂)` for the Klein coordinates `k` of the point `(z, t)`, in terms
of `z` and `t`. -/
theorem two_sub_sum_kleinCoord (p : UpperHalfSpace) :
    2 - ∑ j, kleinCoord p j =
      (normSq (p.z - (1 + I)) + p.t ^ 2 + 1) / (normSq p.z + p.t ^ 2 + 1) := by
  have hN := normSq_add_sq_pos p
  rw [Fin.sum_univ_three, kleinCoord_zero, kleinCoord_one, kleinCoord_two]
  have e : normSq (p.z - (1 + I)) = normSq p.z - 2 * p.z.re - 2 * p.z.im + 2 := by
    rw [normSq_apply, normSq_apply]; simp; ring
  rw [e]
  field_simp
  ring

/-- The sum of the Klein coordinates of a point is less than `2`. -/
theorem two_sub_sum_kleinCoord_pos (p : UpperHalfSpace) : 0 < 2 - ∑ j, kleinCoord p j := by
  rw [two_sub_sum_kleinCoord]
  have hN := normSq_add_sq_pos p
  have := normSq_nonneg (p.z - (1 + I))
  have := p.t_pos
  positivity

namespace Borromean

/-! ### The turn and the reflection in a face plane -/

/-- The matrix `(1 / 2) !![-1 + i, -1 + i; 1 + i, -1 - i]` of `SL(2, ℂ)`, whose Möbius
transformation is `z ↦ i (z + 1) / (z - 1)`. -/
def turnMatrix : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![⟨-1 / 2, 1 / 2⟩, ⟨-1 / 2, 1 / 2⟩; ⟨1 / 2, 1 / 2⟩, ⟨-1 / 2, -1 / 2⟩], by
    rw [det_fin_two_of]
    apply Complex.ext <;> simp <;> norm_num⟩

/-- The rotation of hyperbolic 3-space of the Möbius transformation `z ↦ i (z + 1) / (z - 1)`,
which sends `1` to `∞`, `∞` to `i` and `i` to `1`: a turn through a third of a full turn about
the axis through the point `(0, 1)` and the centre of the ideal triangle `1, i, ∞`. -/
def turn : UpperHalfSpace ≃ᵢ UpperHalfSpace := moebius turnMatrix

/-- The denominator of the turn at a point: half of `|z - 1|² + t²`. -/
theorem denom_turnMatrix (p : UpperHalfSpace) :
    denom turnMatrix p = (normSq p.z + p.t ^ 2 - 2 * p.z.re + 1) / 2 := by
  rw [denom]
  simp only [turnMatrix, normSq_apply]
  simp
  ring

/-- The number `|z - 1|² + t²` is positive at every point of the upper half-space. -/
theorem turn_denom_pos (p : UpperHalfSpace) : 0 < normSq p.z + p.t ^ 2 - 2 * p.z.re + 1 := by
  have hD : 0 < denom turnMatrix p := denom_pos _ _
  rw [denom_turnMatrix] at hD
  linarith

/-- The height of the image of a point under the turn. -/
theorem turn_apply_t (p : UpperHalfSpace) :
    (turn p).t = 2 * p.t / (normSq p.z + p.t ^ 2 - 2 * p.z.re + 1) := by
  change (turnMatrix • p).t = _
  rw [smul_t, denom_turnMatrix]
  field_simp

/-- The complex coordinate of the image of a point under the turn. -/
theorem turn_apply_z (p : UpperHalfSpace) :
    (turn p).z = (⟨2 * p.z.im, normSq p.z + p.t ^ 2 - 1⟩ : ℂ) /
      ((normSq p.z + p.t ^ 2 - 2 * p.z.re + 1 : ℝ) : ℂ) := by
  have hD := turn_denom_pos p
  have hD' : ((normSq p.z + p.t ^ 2 - 2 * p.z.re + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hD.ne'
  change (turnMatrix • p).z = _
  rw [smul_z, denom_turnMatrix]
  have h2 : (((normSq p.z + p.t ^ 2 - 2 * p.z.re + 1) / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (normSq p.z + p.t ^ 2 - 2 * p.z.re + 1) / 2 ≠ 0)
  rw [div_eq_div_iff h2 hD']
  simp only [turnMatrix]
  apply Complex.ext <;> simp [normSq_apply, pow_two] <;> ring

/-- The real part of the complex coordinate of the image of a point under the turn. -/
theorem turn_apply_re (p : UpperHalfSpace) :
    (turn p).z.re = 2 * p.z.im / (normSq p.z + p.t ^ 2 - 2 * p.z.re + 1) := by
  rw [turn_apply_z, div_ofReal_re]

/-- The imaginary part of the complex coordinate of the image of a point under the turn. -/
theorem turn_apply_im (p : UpperHalfSpace) :
    (turn p).z.im = (normSq p.z + p.t ^ 2 - 1) / (normSq p.z + p.t ^ 2 - 2 * p.z.re + 1) := by
  rw [turn_apply_z, div_ofReal_im]

/-- The reflection of the plane `ℂ` in the line `Re z + Im z = 1`. -/
def faceReflPlane : ℂ ≃ᵢ ℂ where
  toFun z := 1 + I - I * conj z
  invFun z := 1 + I - I * conj z
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    rw [Complex.dist_eq, Complex.dist_eq]
    have e : 1 + I - I * conj z - (1 + I - I * conj w) = -I * conj (z - w) := by
      rw [map_sub]; ring
    rw [e, norm_mul, norm_neg, norm_I, one_mul, norm_conj]

/-- The reflection of hyperbolic 3-space in the vertical plane over the line `Re z + Im z = 1`,
the plane through the ideal points `1`, `i` and `∞`. -/
def faceRefl : UpperHalfSpace ≃ᵢ UpperHalfSpace := planar faceReflPlane

/-- The complex coordinate of the image of a point under the reflection in the face plane. -/
theorem faceRefl_apply_z (p : UpperHalfSpace) : (faceRefl p).z = 1 + I - I * conj p.z := rfl

/-- The reflection in the face plane keeps heights. -/
theorem faceRefl_apply_t (p : UpperHalfSpace) : (faceRefl p).t = p.t := rfl

/-- The real part of the complex coordinate of the image of a point under the reflection in the
face plane. -/
theorem faceRefl_apply_re (p : UpperHalfSpace) : (faceRefl p).z.re = 1 - p.z.im := by
  rw [faceRefl_apply_z]; simp

/-- The imaginary part of the complex coordinate of the image of a point under the reflection in
the face plane. -/
theorem faceRefl_apply_im (p : UpperHalfSpace) : (faceRefl p).z.im = 1 - p.z.re := by
  rw [faceRefl_apply_z]; simp

/-- The reflection in the face plane is an involution. -/
theorem faceRefl_faceRefl (p : UpperHalfSpace) : faceRefl (faceRefl p) = p := by
  refine UpperHalfSpace.ext ?_ rfl
  apply Complex.ext
  · rw [faceRefl_apply_re, faceRefl_apply_im]; ring
  · rw [faceRefl_apply_im, faceRefl_apply_re]; ring

/-- The reflection in the face plane conjugates the reflection in the plane `Re z = 0` to the
reflection in the plane `Im z = 1`. -/
theorem faceRefl_refl_zero (p : UpperHalfSpace) : faceRefl (refl 0 (faceRefl p)) = refl 3 p := by
  refine UpperHalfSpace.ext ?_ ?_
  · rw [faceRefl_apply_z, refl_zero_apply_z, faceRefl_apply_z, refl_three_apply_z]
    apply Complex.ext <;> simp
    ring
  · rw [faceRefl_apply_t, refl_zero_apply_t, faceRefl_apply_t, refl_three_apply_t]

/-- The reflection in the face plane conjugates the reflection in the plane `Im z = 0` to the
reflection in the plane `Re z = 1`. -/
theorem faceRefl_refl_two (p : UpperHalfSpace) : faceRefl (refl 2 (faceRefl p)) = refl 1 p := by
  refine UpperHalfSpace.ext ?_ ?_
  · rw [faceRefl_apply_z, refl_two_apply_z, faceRefl_apply_z, refl_one_apply_z]
    apply Complex.ext <;> simp
    ring
  · rw [faceRefl_apply_t, refl_two_apply_t, faceRefl_apply_t, refl_one_apply_t]

/-- The reflection in the face plane exchanges the points `0` and `1 + i` of the plane. -/
theorem normSq_faceRefl (p : UpperHalfSpace) :
    normSq (faceRefl p).z = normSq (p.z - (1 + I)) := by
  rw [normSq_apply, normSq_apply, faceRefl_apply_re, faceRefl_apply_im]
  simp
  ring

/-- The reflection in the face plane conjugates the inversion in the unit hemisphere centred at
`0` to the inversion in the unit hemisphere centred at `1 + i`. -/
theorem faceRefl_refl_four (p : UpperHalfSpace) : faceRefl (refl 4 (faceRefl p)) = refl 5 p := by
  refine UpperHalfSpace.ext ?_ ?_
  · rw [faceRefl_apply_z, refl_four_apply_z, refl_five_apply_z, faceRefl_apply_t,
      normSq_faceRefl, faceRefl_apply_z]
    rw [map_div₀, conj_ofReal]
    have : I * (conj (1 + I - I * conj p.z) / ((normSq (p.z - (1 + I)) + p.t ^ 2 : ℝ) : ℂ)) =
        -(p.z - (1 + I)) / ((normSq (p.z - (1 + I)) + p.t ^ 2 : ℝ) : ℂ) := by
      rw [← mul_div_assoc]
      congr 1
      apply Complex.ext <;> simp <;> ring
    rw [this]
    ring
  · rw [faceRefl_apply_t, refl_four_apply_t, refl_five_apply_t, faceRefl_apply_t,
      normSq_faceRefl]

end Borromean

open Borromean

/-! ### The symmetries in Klein coordinates -/

/-- The reflection in the plane `Re z = 0` changes the sign of the first Klein coordinate. -/
theorem kleinCoord_refl_zero (p : UpperHalfSpace) :
    kleinCoord (refl 0 p) = ![-kleinCoord p 0, kleinCoord p 1, kleinCoord p 2] := by
  funext j
  fin_cases j
  · change kleinCoord (refl 0 p) 0 = -kleinCoord p 0
    rw [kleinCoord_zero, kleinCoord_zero, refl_zero_apply_z, refl_zero_apply_t]
    simp [normSq_apply]
    ring
  · change kleinCoord (refl 0 p) 1 = kleinCoord p 1
    rw [kleinCoord_one, kleinCoord_one, refl_zero_apply_z, refl_zero_apply_t]
    simp [normSq_apply]
  · change kleinCoord (refl 0 p) 2 = kleinCoord p 2
    rw [kleinCoord_two, kleinCoord_two, refl_zero_apply_z, refl_zero_apply_t]
    simp [normSq_apply]

/-- The reflection in the plane `Im z = 0` changes the sign of the second Klein coordinate. -/
theorem kleinCoord_refl_two (p : UpperHalfSpace) :
    kleinCoord (refl 2 p) = ![kleinCoord p 0, -kleinCoord p 1, kleinCoord p 2] := by
  funext j
  fin_cases j
  · change kleinCoord (refl 2 p) 0 = kleinCoord p 0
    rw [kleinCoord_zero, kleinCoord_zero, refl_two_apply_z, refl_two_apply_t]
    simp [normSq_apply]
  · change kleinCoord (refl 2 p) 1 = -kleinCoord p 1
    rw [kleinCoord_one, kleinCoord_one, refl_two_apply_z, refl_two_apply_t]
    simp [normSq_apply]
    ring
  · change kleinCoord (refl 2 p) 2 = kleinCoord p 2
    rw [kleinCoord_two, kleinCoord_two, refl_two_apply_z, refl_two_apply_t]
    simp [normSq_apply]

/-- The inversion in the unit hemisphere centred at `0` inverts the number `|z|² + t²`. -/
theorem normSq_refl_four (p : UpperHalfSpace) :
    normSq (refl 4 p).z + (refl 4 p).t ^ 2 = 1 / (normSq p.z + p.t ^ 2) := by
  have hN := normSq_add_sq_pos p
  rw [refl_four_apply_z, refl_four_apply_t, normSq_div, normSq_ofReal]
  field_simp

/-- The inversion in the unit hemisphere centred at `0` changes the sign of the third Klein
coordinate. -/
theorem kleinCoord_refl_four (p : UpperHalfSpace) :
    kleinCoord (refl 4 p) = ![kleinCoord p 0, kleinCoord p 1, -kleinCoord p 2] := by
  have hN := normSq_add_sq_pos p
  funext j
  fin_cases j
  · change kleinCoord (refl 4 p) 0 = kleinCoord p 0
    rw [kleinCoord_zero, kleinCoord_zero, normSq_refl_four, refl_four_apply_z, div_ofReal_re]
    field_simp
    ring
  · change kleinCoord (refl 4 p) 1 = kleinCoord p 1
    rw [kleinCoord_one, kleinCoord_one, normSq_refl_four, refl_four_apply_z, div_ofReal_im]
    field_simp
    ring
  · change kleinCoord (refl 4 p) 2 = -kleinCoord p 2
    rw [kleinCoord_two, kleinCoord_two, normSq_refl_four]
    field_simp
    ring

/-- **The turn permutes the Klein coordinates cyclically**: the coordinate `j` of the image of a
point is the coordinate `j + 1` of the point. -/
theorem kleinCoord_turn (p : UpperHalfSpace) (j : Fin 3) :
    kleinCoord (turn p) j = kleinCoord p (j + 1) := by
  have hD := turn_denom_pos p
  have hN := normSq_add_sq_pos p
  have ht := p.t_pos
  have hP : 0 < normSq p.z + p.t ^ 2 + 2 * p.z.re + 1 := by
    rw [normSq_apply]
    nlinarith [sq_nonneg (p.z.re + 1), sq_nonneg p.z.im, sq_pos_of_pos ht]
  have hN' : normSq (turn p).z + (turn p).t ^ 2 =
      (normSq p.z + p.t ^ 2 + 2 * p.z.re + 1) / (normSq p.z + p.t ^ 2 - 2 * p.z.re + 1) := by
    rw [normSq_apply (turn p).z, turn_apply_re, turn_apply_im, turn_apply_t]
    have e : normSq p.z = p.z.re ^ 2 + p.z.im ^ 2 := by rw [normSq_apply]; ring
    rw [e] at hD ⊢
    field_simp
    ring
  fin_cases j
  · change kleinCoord (turn p) 0 = kleinCoord p 1
    rw [kleinCoord_zero, kleinCoord_one, hN', turn_apply_re]
    field_simp
    ring
  · change kleinCoord (turn p) 1 = kleinCoord p 2
    rw [kleinCoord_one, kleinCoord_two, hN', turn_apply_im]
    field_simp
    ring
  · change kleinCoord (turn p) 2 = kleinCoord p 0
    rw [kleinCoord_two, kleinCoord_zero, hN']
    field_simp
    ring

/-- **The reflection in the face plane in Klein coordinates**: with `s` the sum of the Klein
coordinates `k` of a point, its image has the coordinates `(1 - s + k j) / (2 - s)`. -/
theorem kleinCoord_faceRefl (p : UpperHalfSpace) (j : Fin 3) :
    kleinCoord (faceRefl p) j =
      (1 - ∑ i, kleinCoord p i + kleinCoord p j) / (2 - ∑ i, kleinCoord p i) := by
  have hN := normSq_add_sq_pos p
  have hpos := two_sub_sum_kleinCoord_pos p
  have hM : 0 < normSq (p.z - (1 + I)) + p.t ^ 2 + 1 := by
    have := normSq_nonneg (p.z - (1 + I))
    have := p.t_pos
    positivity
  have e : normSq (p.z - (1 + I)) = normSq p.z - 2 * p.z.re - 2 * p.z.im + 2 := by
    rw [normSq_apply, normSq_apply]; simp; ring
  rw [eq_div_iff hpos.ne']
  rw [Fin.sum_univ_three]
  simp only [kleinCoord_zero, kleinCoord_one, kleinCoord_two]
  rw [e] at hM
  fin_cases j
  · change kleinCoord (faceRefl p) 0 * _ = _ + kleinCoord p 0
    rw [kleinCoord_zero, kleinCoord_zero, faceRefl_apply_t, normSq_faceRefl, e, faceRefl_apply_re]
    field_simp
    ring
  · change kleinCoord (faceRefl p) 1 * _ = _ + kleinCoord p 1
    rw [kleinCoord_one, kleinCoord_one, faceRefl_apply_t, normSq_faceRefl, e, faceRefl_apply_im]
    field_simp
    ring
  · change kleinCoord (faceRefl p) 2 * _ = _ + kleinCoord p 2
    rw [kleinCoord_two, kleinCoord_two, faceRefl_apply_t, normSq_faceRefl, e]
    field_simp
    ring

/-! ### The chamber and its walls in Klein coordinates -/

/-- **The chamber in Klein coordinates**: the points whose coordinates are not negative and add
up, two by two, to at most `1`. -/
theorem mem_chamber_iff_kleinCoord (p : UpperHalfSpace) :
    p ∈ chamber ↔ 0 ≤ kleinCoord p 0 ∧ 0 ≤ kleinCoord p 1 ∧ 0 ≤ kleinCoord p 2 ∧
      kleinCoord p 0 + kleinCoord p 2 ≤ 1 ∧ kleinCoord p 1 + kleinCoord p 2 ≤ 1 ∧
      kleinCoord p 0 + kleinCoord p 1 ≤ 1 := by
  have hN := normSq_add_sq_pos p
  have hD : 0 < normSq p.z + p.t ^ 2 + 1 := by linarith
  have e : normSq (p.z - (1 + I)) = normSq p.z - 2 * p.z.re - 2 * p.z.im + 2 := by
    rw [normSq_apply, normSq_apply]; simp; ring
  simp only [kleinCoord_zero, kleinCoord_one, kleinCoord_two, chamber, Set.mem_ofPred_eq, e,
    ← add_div, div_le_one hD, le_div_iff₀ hD, zero_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **The six planes of the faces of the chamber in Klein coordinates**: three coordinate planes
and the three planes on which two of the coordinates add up to `1`. -/
theorem mem_wallOf_iff_kleinCoord (p : UpperHalfSpace) :
    (p ∈ wallOf 0 ↔ kleinCoord p 0 = 0) ∧ (p ∈ wallOf 1 ↔ kleinCoord p 0 + kleinCoord p 2 = 1) ∧
    (p ∈ wallOf 2 ↔ kleinCoord p 1 = 0) ∧ (p ∈ wallOf 3 ↔ kleinCoord p 1 + kleinCoord p 2 = 1) ∧
    (p ∈ wallOf 4 ↔ kleinCoord p 2 = 0) ∧
    (p ∈ wallOf 5 ↔ kleinCoord p 0 + kleinCoord p 1 = 1) := by
  have hN := normSq_add_sq_pos p
  have hD : 0 < normSq p.z + p.t ^ 2 + 1 := by linarith
  have e : normSq (p.z - (1 + I)) = normSq p.z - 2 * p.z.re - 2 * p.z.im + 2 := by
    rw [normSq_apply, normSq_apply]; simp; ring
  simp only [kleinCoord_zero, kleinCoord_one, kleinCoord_two, ← add_div, div_eq_iff hD.ne',
    zero_mul, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change p.z.re = 0 ↔ _
    constructor <;> intro h <;> linarith
  · change p.z.re = 1 ↔ _
    constructor <;> intro h <;> linarith
  · change p.z.im = 0 ↔ _
    constructor <;> intro h <;> linarith
  · change p.z.im = 1 ↔ _
    constructor <;> intro h <;> linarith
  · change normSq p.z + p.t ^ 2 = 1 ↔ _
    constructor <;> intro h <;> linarith
  · change normSq (p.z - (1 + I)) + p.t ^ 2 = 1 ↔ _
    rw [e]
    constructor <;> intro h <;> linarith

end Hyperbolic

end

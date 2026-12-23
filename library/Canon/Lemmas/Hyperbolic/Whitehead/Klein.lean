/-
The regular ideal octahedron in Klein coordinates and the octahedron of the Whitehead link group.
-/
import Canon.Lemmas.Hyperbolic.Borromean.KleinCoord
import Canon.Lemmas.Hyperbolic.Whitehead.Sheets

/-!
# The octahedron of the Whitehead link group in Klein coordinates

The similarity `Hyperbolic.Whitehead.place`, `z ↦ (1 + i) (z + 1) / 2`, maps the regular ideal
octahedron `|k₀| + |k₁| + |k₂| ≤ 1` of the Klein model onto the octahedron of the group of the
Whitehead link, and it carries the gluing of the faces of
`Hyperbolic.IsWhiteheadStructure.Gluing` to the four face pairings of that octahedron.

On the other side of the similarity the half-turn `baseTurn` is the inversion `z ↦ -1 / z`,
which changes the signs of the first and the third Klein coordinates, and the translations by
`1` and `i` are the translations by `1 - i` and `1 + i`, which exchange the first two Klein
coordinates, up to sign, of the points of the wall that they cross.

## Main results

* `Hyperbolic.Whitehead.place_apply_z`, `place_apply_t_sq`: the similarity in coordinates.
* `Hyperbolic.Whitehead.baseTurn_smul_place`, `transl_smul_place`: the half-turn and the
  translations on the other side of the similarity.
* `Hyperbolic.Whitehead.place_mem_octahedron_iff`: the similarity maps the regular ideal
  octahedron onto the octahedron.
* `Hyperbolic.Whitehead.gluing_of_glue`: a face pairing between two placed points of the regular
  ideal octahedron is the gluing of the notion.
* `Hyperbolic.Whitehead.exists_cong_smul_place_eq`: two points that the gluing of the notion
  identifies are placed in one orbit of the matrices of the group of the Whitehead link and
  their opposites.
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic.Whitehead

open UpperHalfSpace Picard

open IsBorromeanStructure (kleinCoord idealOctahedron idealOctahedronFace)

/-! ### The similarity -/

/-- The number `(1 + i) / 2` is not zero. -/
theorem half_one_add_I_ne_zero : (1 + I) / 2 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp at h1

/-- The similarity `place` acts on the complex coordinate by `z ↦ (1 + i) (z + 1) / 2`. -/
theorem place_apply_z (p : UpperHalfSpace) : (place p).z = (1 + I) / 2 * p.z + (1 + I) / 2 := by
  show (affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) • p).z = _
  rw [affineMatrix_smul_z, Complex.exp_log half_one_add_I_ne_zero]

/-- The similarity `place` multiplies heights by a constant. -/
theorem place_apply_t (p : UpperHalfSpace) :
    (place p).t = Real.exp (Complex.log ((1 + I) / 2)).re * p.t :=
  affineMatrix_smul_t _ _ p

/-- The similarity `place` divides squared heights by `2`. -/
theorem place_apply_t_sq (p : UpperHalfSpace) : (place p).t ^ 2 = p.t ^ 2 / 2 := by
  have h : Real.exp (Complex.log ((1 + I) / 2)).re ^ 2 = 1 / 2 := by
    rw [Complex.log_re, Real.exp_log (norm_pos_iff.2 half_one_add_I_ne_zero), ← normSq_eq_norm_sq,
      normSq_apply]
    simp
    norm_num
  rw [place_apply_t, mul_pow, h]
  ring

/-! ### The half-turn and the translations on the other side of the similarity -/

/-- The half-turn `baseTurn` after the affine map `z ↦ (1 + i) (z + 1) / 2` is this affine map
after the inversion `z ↦ -1 / z`, as matrices. -/
theorem toSL_baseTurn_mul_affineMatrix :
    toSL baseTurn * affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) =
      affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) * inversionMatrix := by
  have ha : exp (Complex.log ((1 + I) / 2) / 2) * exp (Complex.log ((1 + I) / 2) / 2) =
      (1 + I) / 2 := by
    rw [← Complex.exp_add, add_halves, Complex.exp_log half_one_add_I_ne_zero]
  have ha0 : exp (Complex.log ((1 + I) / 2) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hb : exp (-(Complex.log ((1 + I) / 2) / 2)) = (exp (Complex.log ((1 + I) / 2) / 2))⁻¹ :=
    Complex.exp_neg _
  have h00 : toSL baseTurn 0 0 = 1 := by
    rw [toSL_apply]
    exact map_one _
  have h01 : toSL baseTurn 0 1 = -1 - I := by
    rw [toSL_apply]
    show GaussianInt.toComplex ⟨-1, -1⟩ = _
    rw [GaussianInt.toComplex_def']
    simp
    ring
  have h10 : toSL baseTurn 1 0 = 1 - I := by
    rw [toSL_apply]
    show GaussianInt.toComplex ⟨1, -1⟩ = _
    rw [GaussianInt.toComplex_def']
    simp
    ring
  have h11 : toSL baseTurn 1 1 = -1 := by
    rw [toSL_apply]
    show GaussianInt.toComplex (-1) = -1
    rw [map_neg, map_one]
  obtain ⟨a00, a01, a10, a11⟩ := affineMatrix_apply (Complex.log ((1 + I) / 2)) ((1 + I) / 2)
  have s00 : inversionMatrix 0 0 = 0 := rfl
  have s01 : inversionMatrix 0 1 = -1 := rfl
  have s10 : inversionMatrix 1 0 = 1 := rfl
  have s11 : inversionMatrix 1 1 = 0 := rfl
  generalize exp (Complex.log ((1 + I) / 2) / 2) = a at ha ha0 hb a00 a01 a10 a11
  have hI : I * I = -1 := I_mul_I
  ext i j
  fin_cases i <;> fin_cases j
  · show (toSL baseTurn * affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2)) 0 0 =
      (affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) * inversionMatrix) 0 0
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h00, h01, a00, a10, a01, s00, s10, hb]
    field_simp
    linear_combination 2 * ha
  · show (toSL baseTurn * affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2)) 0 1 =
      (affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) * inversionMatrix) 0 1
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h00, h01, a01, a11, a00, s01, s11, hb]
    field_simp
    linear_combination 2 * ha
  · show (toSL baseTurn * affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2)) 1 0 =
      (affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) * inversionMatrix) 1 0
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h10, h11, a00, a10, a11, s00, s10, hb]
    field_simp
    linear_combination (1 - I) * ha - hI / 2
  · show (toSL baseTurn * affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2)) 1 1 =
      (affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) * inversionMatrix) 1 1
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h10, h11, a01, a11, a10, s01, s11, hb]
    field_simp
    linear_combination -hI

/-- On the other side of the similarity the half-turn `baseTurn` is the inversion
`z ↦ -1 / z`. -/
theorem baseTurn_smul_place (p : UpperHalfSpace) :
    toSL baseTurn • place p = place (inversionMatrix • p) := by
  show toSL baseTurn • affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) • p =
    affineMatrix (Complex.log ((1 + I) / 2)) ((1 + I) / 2) • inversionMatrix • p
  rw [← mul_smul, ← mul_smul, toSL_baseTurn_mul_affineMatrix]

/-- On the other side of the similarity the translation by a Gaussian integer `m` is the
translation by `m (1 - i)`. -/
theorem transl_smul_place (m : GaussianInt) (p : UpperHalfSpace) :
    toSL (transl m) • place p = place (affineMatrix 0 ((m : ℂ) * (1 - I)) • p) := by
  have hI : I * I = -1 := I_mul_I
  refine UpperHalfSpace.ext ?_ ?_
  · rw [transl_smul_z, place_apply_z, place_apply_z, affineMatrix_smul_z, Complex.exp_zero]
    linear_combination ((m : ℂ) / 2) * hI
  · rw [transl_smul_t, place_apply_t, place_apply_t, affineMatrix_smul_t, zero_re,
      Real.exp_zero, one_mul]

/-! ### Klein coordinates -/

/-- The inversion `z ↦ -1 / z` inverts the number `|z|² + t²`. -/
theorem normSq_inversionMatrix_smul (p : UpperHalfSpace) :
    normSq (inversionMatrix • p).z + (inversionMatrix • p).t ^ 2 =
      1 / (normSq p.z + p.t ^ 2) := by
  have hN := normSq_add_sq_pos p
  rw [inversionMatrix_smul_z, inversionMatrix_smul_t, normSq_div, normSq_ofReal, normSq_neg,
    normSq_conj]
  field_simp

/-- The inversion `z ↦ -1 / z` changes the signs of the first and the third Klein
coordinates: it is the half-turn of the ball about the second coordinate axis. -/
theorem kleinCoord_inversionMatrix_smul (p : UpperHalfSpace) :
    kleinCoord (inversionMatrix • p) = ![-kleinCoord p 0, kleinCoord p 1, -kleinCoord p 2] := by
  have hN := normSq_add_sq_pos p
  funext j
  fin_cases j
  · change kleinCoord (inversionMatrix • p) 0 = -kleinCoord p 0
    rw [kleinCoord_zero, kleinCoord_zero,
      normSq_inversionMatrix_smul, inversionMatrix_smul_z, div_ofReal_re, neg_re, conj_re]
    field_simp
    ring
  · change kleinCoord (inversionMatrix • p) 1 = kleinCoord p 1
    rw [kleinCoord_one, kleinCoord_one,
      normSq_inversionMatrix_smul, inversionMatrix_smul_z, div_ofReal_im, neg_im, conj_im, neg_neg]
    field_simp
    ring
  · change kleinCoord (inversionMatrix • p) 2 = -kleinCoord p 2
    rw [kleinCoord_two, kleinCoord_two,
      normSq_inversionMatrix_smul]
    field_simp
    ring

/-- The Klein coordinates of a translated point, when the translation keeps the number
`|z|² + t²`: the first two coordinates move by the translation vector, scaled. -/
theorem kleinCoord_affineMatrix_zero_smul (c : ℂ) (p : UpperHalfSpace)
    (h : 2 * (c.re * p.z.re + c.im * p.z.im) + normSq c = 0) :
    kleinCoord (affineMatrix 0 c • p) =
      ![kleinCoord p 0 + 2 * c.re / (normSq p.z + p.t ^ 2 + 1),
        kleinCoord p 1 + 2 * c.im / (normSq p.z + p.t ^ 2 + 1), kleinCoord p 2] := by
  have hN := normSq_add_sq_pos p
  have hz : (affineMatrix 0 c • p).z = p.z + c := by
    rw [affineMatrix_smul_z, Complex.exp_zero, one_mul]
  have ht : (affineMatrix 0 c • p).t = p.t := by
    rw [affineMatrix_smul_t, zero_re, Real.exp_zero, one_mul]
  have hN' : normSq (affineMatrix 0 c • p).z + (affineMatrix 0 c • p).t ^ 2 =
      normSq p.z + p.t ^ 2 := by
    rw [hz, ht, normSq_add, normSq_apply c]
    rw [normSq_apply] at h
    simp only [mul_re, conj_re, conj_im]
    linarith
  funext j
  fin_cases j
  · change kleinCoord (affineMatrix 0 c • p) 0 = kleinCoord p 0 + _
    rw [kleinCoord_zero, kleinCoord_zero, hN', hz,
      add_re]
    ring
  · change kleinCoord (affineMatrix 0 c • p) 1 = kleinCoord p 1 + _
    rw [kleinCoord_one, kleinCoord_one, hN', hz,
      add_im]
    ring
  · change kleinCoord (affineMatrix 0 c • p) 2 = kleinCoord p 2
    rw [kleinCoord_two, kleinCoord_two, hN']

/-- A linear form of the Klein coordinates with the coefficient `1` at the third coordinate, in
terms of the point. -/
theorem one_sub_kleinCoord (p : UpperHalfSpace) (s₀ s₁ : ℝ) :
    1 - (s₀ * kleinCoord p 0 + s₁ * kleinCoord p 1 + kleinCoord p 2) =
      2 * (1 - s₀ * p.z.re - s₁ * p.z.im) / (normSq p.z + p.t ^ 2 + 1) := by
  have hN := normSq_add_sq_pos p
  rw [kleinCoord_zero, kleinCoord_one, kleinCoord_two]
  field_simp
  ring

/-- A translation by `σ + τ i` with `σ² = τ² = 1` that maps a point on one side of a wall of the
octahedron to a point on the other side of the opposite wall: the point is on the wall. -/
theorem kleinCoord_eq_one_of_le_of_le {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (p : UpperHalfSpace)
    (h1 : -σ * kleinCoord p 0 + -τ * kleinCoord p 1 + kleinCoord p 2 ≤ 1)
    (h2 : σ * kleinCoord (affineMatrix 0 ⟨σ, τ⟩ • p) 0 +
      τ * kleinCoord (affineMatrix 0 ⟨σ, τ⟩ • p) 1 +
        kleinCoord (affineMatrix 0 ⟨σ, τ⟩ • p) 2 ≤ 1) :
    -σ * kleinCoord p 0 + -τ * kleinCoord p 1 + kleinCoord p 2 = 1 := by
  have hN := normSq_add_sq_pos p
  have hN' := normSq_add_sq_pos (affineMatrix 0 ⟨σ, τ⟩ • p)
  have hz : (affineMatrix 0 ⟨σ, τ⟩ • p).z = p.z + ⟨σ, τ⟩ := by
    rw [affineMatrix_smul_z, Complex.exp_zero, one_mul]
  have e1 := one_sub_kleinCoord p (-σ) (-τ)
  have e2 := one_sub_kleinCoord (affineMatrix 0 ⟨σ, τ⟩ • p) σ τ
  rw [hz, add_re, add_im] at e2
  have e3 : 1 - σ * (p.z.re + σ) - τ * (p.z.im + τ) = -(1 - -σ * p.z.re - -τ * p.z.im) := by
    linear_combination -hσ - hτ
  rw [e3] at e2
  have k1 : 0 ≤ 2 * (1 - -σ * p.z.re - -τ * p.z.im) / (normSq p.z + p.t ^ 2 + 1) := by
    rw [← e1]
    linarith
  have k2 : 0 ≤ 2 * -(1 - -σ * p.z.re - -τ * p.z.im) /
      (normSq (p.z + ⟨σ, τ⟩) + (affineMatrix 0 ⟨σ, τ⟩ • p).t ^ 2 + 1) := by
    rw [← e2]
    linarith
  rw [hz] at hN'
  have k1' : 0 ≤ 1 - -σ * p.z.re - -τ * p.z.im := by
    by_contra hneg
    have := div_neg_of_neg_of_pos
      (by linarith : 2 * (1 - -σ * p.z.re - -τ * p.z.im) < 0)
      (by linarith : (0 : ℝ) < normSq p.z + p.t ^ 2 + 1)
    linarith
  have k2' : 0 ≤ -(1 - -σ * p.z.re - -τ * p.z.im) := by
    by_contra hneg
    have := div_neg_of_neg_of_pos
      (by linarith : 2 * -(1 - -σ * p.z.re - -τ * p.z.im) < 0)
      (by linarith : (0 : ℝ) <
        normSq (p.z + ⟨σ, τ⟩) + (affineMatrix 0 ⟨σ, τ⟩ • p).t ^ 2 + 1)
    linarith
  have k3 : 1 - -σ * p.z.re - -τ * p.z.im = 0 := by linarith
  rw [k3, mul_zero, zero_div] at e1
  linarith

/-- The Klein coordinates of the image of a point on a wall of the octahedron under the
translation by `σ + τ i` with `σ² = τ² = 1` across the wall: the first two coordinates are
exchanged, with the sign `-σ τ`. -/
theorem kleinCoord_affineMatrix_zero_smul_of_eq_one {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (p : UpperHalfSpace)
    (h : -σ * kleinCoord p 0 + -τ * kleinCoord p 1 + kleinCoord p 2 = 1) :
    kleinCoord (affineMatrix 0 ⟨σ, τ⟩ • p) 0 = -(σ * τ) * kleinCoord p 1 ∧
      kleinCoord (affineMatrix 0 ⟨σ, τ⟩ • p) 1 = -(σ * τ) * kleinCoord p 0 ∧
      kleinCoord (affineMatrix 0 ⟨σ, τ⟩ • p) 2 = kleinCoord p 2 := by
  have hN := normSq_add_sq_pos p
  have hD : normSq p.z + p.t ^ 2 + 1 ≠ 0 := by linarith
  have e1 := one_sub_kleinCoord p (-σ) (-τ)
  rw [h, sub_self, eq_comm, div_eq_zero_iff] at e1
  have k3 : 1 - -σ * p.z.re - -τ * p.z.im = 0 := by
    rcases e1 with e1 | e1
    · linarith
    · exact absurd e1 hD
  have hw : 2 * ((⟨σ, τ⟩ : ℂ).re * p.z.re + (⟨σ, τ⟩ : ℂ).im * p.z.im) + normSq ⟨σ, τ⟩ = 0 := by
    rw [normSq_apply]
    show 2 * (σ * p.z.re + τ * p.z.im) + (σ * σ + τ * τ) = 0
    linear_combination 2 * k3 + hσ + hτ
  rw [kleinCoord_affineMatrix_zero_smul _ p hw]
  refine ⟨?_, ?_, rfl⟩
  · show kleinCoord p 0 + 2 * σ / (normSq p.z + p.t ^ 2 + 1) = -(σ * τ) * kleinCoord p 1
    rw [kleinCoord_zero, kleinCoord_one]
    field_simp
    linear_combination σ * k3 - p.z.re * hσ
  · show kleinCoord p 1 + 2 * τ / (normSq p.z + p.t ^ 2 + 1) = -(σ * τ) * kleinCoord p 0
    rw [kleinCoord_zero, kleinCoord_one]
    field_simp
    linear_combination τ * k3 - p.z.im * hτ

/-! ### The octahedron -/

/-- The similarity `place` maps into the pyramid the points `(z, t)` with
`|Re z| + |Im z| ≤ 1` outside the open unit half-ball. -/
theorem place_mem_pyramid_iff (p : UpperHalfSpace) :
    place p ∈ pyramid ↔ |p.z.re| + |p.z.im| ≤ 1 ∧ 1 ≤ normSq p.z + p.t ^ 2 := by
  have hre : (place p).z.re = (p.z.re - p.z.im + 1) / 2 := by
    rw [place_apply_z]
    simp
    ring
  have him : (place p).z.im = (p.z.re + p.z.im + 1) / 2 := by
    rw [place_apply_z]
    simp
    ring
  have hN : normSq (place p).z + (place p).t ^ 2 =
      (normSq p.z + p.t ^ 2 + 1 + 2 * p.z.re) / 2 := by
    rw [normSq_apply, hre, him, place_apply_t_sq, normSq_apply]
    ring
  show (0 ≤ (place p).z.re ∧ (place p).z.re ≤ 1 ∧ 0 ≤ (place p).z.im ∧ (place p).z.im ≤ 1 ∧
    (place p).z.re + (place p).z.im ≤ normSq (place p).z + (place p).t ^ 2) ↔ _
  rw [hre, him, hN]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, by linarith⟩
    rcases abs_cases p.z.re with ⟨hu, -⟩ | ⟨hu, -⟩ <;>
      rcases abs_cases p.z.im with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hu, hv] <;> linarith
  · rintro ⟨h1, h2⟩
    have a1 := le_abs_self p.z.re
    have a2 := neg_abs_le p.z.re
    have a3 := le_abs_self p.z.im
    have a4 := neg_abs_le p.z.im
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The regular ideal octahedron in terms of the coordinates of a point. -/
theorem mem_idealOctahedron_iff (p : UpperHalfSpace) :
    p ∈ idealOctahedron ↔
      2 * |p.z.re| + 2 * |p.z.im| + |normSq p.z + p.t ^ 2 - 1| ≤ normSq p.z + p.t ^ 2 + 1 := by
  have hN := normSq_add_sq_pos p
  have hD : 0 < normSq p.z + p.t ^ 2 + 1 := by linarith
  show ∑ j, |kleinCoord p j| ≤ 1 ↔ _
  rw [Fin.sum_univ_three, kleinCoord_zero, kleinCoord_one, kleinCoord_two, abs_div, abs_div,
    abs_div, abs_of_pos hD, ← add_div, ← add_div, div_le_one hD, abs_mul, abs_mul, abs_two]

/-- (KLEIN-1) The similarity `place` maps the regular ideal octahedron onto the octahedron. -/
theorem place_mem_octahedron_iff (p : UpperHalfSpace) :
    place p ∈ octahedron ↔ p ∈ idealOctahedron := by
  have hN := normSq_add_sq_pos p
  have hre : (inversionMatrix • p).z.re = -p.z.re / (normSq p.z + p.t ^ 2) := by
    rw [inversionMatrix_smul_z, div_ofReal_re, neg_re, conj_re]
  have him : (inversionMatrix • p).z.im = p.z.im / (normSq p.z + p.t ^ 2) := by
    rw [inversionMatrix_smul_z, div_ofReal_im, neg_im, conj_im, neg_neg]
  show (place p ∈ pyramid ∨ toSL baseTurn • place p ∈ pyramid) ↔ _
  rw [baseTurn_smul_place, place_mem_pyramid_iff, place_mem_pyramid_iff, mem_idealOctahedron_iff,
    normSq_inversionMatrix_smul, hre, him, abs_div, abs_div, abs_neg, abs_of_pos hN, ← add_div,
    div_le_one hN, le_div_iff₀ hN, one_mul]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_nonneg (by linarith : 0 ≤ normSq p.z + p.t ^ 2 - 1)]
      linarith
    · rw [abs_of_nonpos (by linarith : normSq p.z + p.t ^ 2 - 1 ≤ 0)]
      linarith
  · intro h
    rcases le_total 1 (normSq p.z + p.t ^ 2) with h1 | h1
    · rw [abs_of_nonneg (by linarith : 0 ≤ normSq p.z + p.t ^ 2 - 1)] at h
      exact Or.inl ⟨by linarith, h1⟩
    · rw [abs_of_nonpos (by linarith : normSq p.z + p.t ^ 2 - 1 ≤ 0)] at h
      exact Or.inr ⟨by linarith, h1⟩

/-- The regular ideal octahedron in terms of the three Klein coordinates. -/
theorem mem_idealOctahedron_iff_abs (p : UpperHalfSpace) :
    p ∈ idealOctahedron ↔ |kleinCoord p 0| + |kleinCoord p 1| + |kleinCoord p 2| ≤ 1 := by
  show ∑ j, |kleinCoord p j| ≤ 1 ↔ _
  rw [Fin.sum_univ_three]

/-- The first Klein coordinate of the image under the inversion `z ↦ -1 / z`. -/
theorem kleinCoord_inversionMatrix_smul_zero (p : UpperHalfSpace) :
    kleinCoord (inversionMatrix • p) 0 = -kleinCoord p 0 :=
  congrFun (kleinCoord_inversionMatrix_smul p) 0

/-- The second Klein coordinate of the image under the inversion `z ↦ -1 / z`. -/
theorem kleinCoord_inversionMatrix_smul_one (p : UpperHalfSpace) :
    kleinCoord (inversionMatrix • p) 1 = kleinCoord p 1 :=
  congrFun (kleinCoord_inversionMatrix_smul p) 1

/-- The third Klein coordinate of the image under the inversion `z ↦ -1 / z`. -/
theorem kleinCoord_inversionMatrix_smul_two (p : UpperHalfSpace) :
    kleinCoord (inversionMatrix • p) 2 = -kleinCoord p 2 :=
  congrFun (kleinCoord_inversionMatrix_smul p) 2

/-- The inversion `z ↦ -1 / z` maps the regular ideal octahedron onto itself. -/
theorem inversionMatrix_smul_mem_idealOctahedron_iff (p : UpperHalfSpace) :
    inversionMatrix • p ∈ idealOctahedron ↔ p ∈ idealOctahedron := by
  rw [mem_idealOctahedron_iff_abs, mem_idealOctahedron_iff_abs,
    kleinCoord_inversionMatrix_smul_zero, kleinCoord_inversionMatrix_smul_one,
    kleinCoord_inversionMatrix_smul_two, abs_neg, abs_neg]

/-! ### The face pairings on the other side of the similarity -/

/-- On the other side of the similarity the translation by `1` is the translation by
`1 - i`. -/
theorem transl_one_smul_place (p : UpperHalfSpace) :
    toSL (transl 1) • place p = place (affineMatrix 0 ⟨1, -1⟩ • p) := by
  have e : ((1 : GaussianInt) : ℂ) * (1 - I) = ⟨1, -1⟩ := by
    apply Complex.ext <;> simp
  rw [transl_smul_place, e]

/-- On the other side of the similarity the translation by `i` is the translation by
`1 + i`. -/
theorem transl_I_smul_place (p : UpperHalfSpace) :
    toSL (transl ⟨0, 1⟩) • place p = place (affineMatrix 0 ⟨1, 1⟩ • p) := by
  have e : ((⟨0, 1⟩ : GaussianInt) : ℂ) * (1 - I) = ⟨1, 1⟩ := by
    apply Complex.ext <;> simp
  rw [transl_smul_place, e]

/-- On the other side of the similarity the translation by `-1` is the translation by
`-1 + i`. -/
theorem transl_neg_one_smul_place (p : UpperHalfSpace) :
    toSL (transl (-1)) • place p = place (affineMatrix 0 ⟨-1, 1⟩ • p) := by
  have e : ((-1 : GaussianInt) : ℂ) * (1 - I) = ⟨-1, 1⟩ := by
    apply Complex.ext <;> simp
  rw [transl_smul_place, e]

/-- The first face pairing on the other side of the similarity. -/
theorem pairing_zero_smul_place (p : UpperHalfSpace) :
    toSL (pairing 0) • place p = place (affineMatrix 0 ⟨1, -1⟩ • p) :=
  transl_one_smul_place p

/-- The second face pairing on the other side of the similarity. -/
theorem pairing_one_smul_place (p : UpperHalfSpace) :
    toSL (pairing 1) • place p = place (inversionMatrix • affineMatrix 0 ⟨1, 1⟩ • p) := by
  show toSL (baseTurn * transl ⟨0, 1⟩) • place p = _
  rw [map_mul, mul_smul, transl_I_smul_place, baseTurn_smul_place]

/-- The third face pairing on the other side of the similarity. -/
theorem pairing_two_smul_place (p : UpperHalfSpace) :
    toSL (pairing 2) • place p =
      place (inversionMatrix • affineMatrix 0 ⟨-1, 1⟩ • inversionMatrix • p) := by
  have e : baseTurn⁻¹ = -baseTurn := by
    apply Subtype.ext
    decide
  show toSL (baseTurn * transl (-1) * baseTurn⁻¹) • place p = _
  rw [map_mul, map_mul, mul_smul, mul_smul, e, toSL_neg_smul, baseTurn_smul_place,
    transl_neg_one_smul_place, baseTurn_smul_place]

/-- The fourth face pairing on the other side of the similarity. -/
theorem pairing_three_smul_place (p : UpperHalfSpace) :
    toSL (pairing 3) • place p = place (affineMatrix 0 ⟨1, 1⟩ • inversionMatrix • p) := by
  show toSL (transl ⟨0, 1⟩ * baseTurn) • place p = _
  rw [map_mul, mul_smul, baseTurn_smul_place, transl_I_smul_place]

/-! ### The face pairings in Klein coordinates -/

/-- The Klein coordinates of a point of the regular ideal octahedron, taken with any signs, add
up to at most `1`. -/
theorem signed_sum_kleinCoord_le_one {p : UpperHalfSpace} (hp : p ∈ idealOctahedron)
    {s₀ s₁ s₂ : ℝ} (h₀ : |s₀| = 1) (h₁ : |s₁| = 1) (h₂ : |s₂| = 1) :
    s₀ * kleinCoord p 0 + s₁ * kleinCoord p 1 + s₂ * kleinCoord p 2 ≤ 1 := by
  rw [mem_idealOctahedron_iff_abs] at hp
  have e₀ := le_abs_self (s₀ * kleinCoord p 0)
  have e₁ := le_abs_self (s₁ * kleinCoord p 1)
  have e₂ := le_abs_self (s₂ * kleinCoord p 2)
  rw [abs_mul, h₀, one_mul] at e₀
  rw [abs_mul, h₁, one_mul] at e₁
  rw [abs_mul, h₂, one_mul] at e₂
  linarith

/-- A point of the regular ideal octahedron that the first face pairing, seen on the other side
of the similarity, maps into the octahedron lies on the face `(-1, 1, 1)`. -/
theorem face_pairing_zero {a : UpperHalfSpace} (ha : a ∈ idealOctahedron)
    (hb : affineMatrix 0 ⟨1, -1⟩ • a ∈ idealOctahedron) :
    -kleinCoord a 0 + kleinCoord a 1 + kleinCoord a 2 = 1 := by
  have h1 := signed_sum_kleinCoord_le_one ha (s₀ := -1) (s₁ := 1) (s₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := signed_sum_kleinCoord_le_one hb (s₀ := 1) (s₁ := -1) (s₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have h := kleinCoord_eq_one_of_le_of_le (σ := 1) (τ := -1) (by norm_num) (by norm_num) a
    (by linarith) (by linarith)
  linarith

/-- The first face pairing, seen on the other side of the similarity, exchanges the first two
Klein coordinates of a point of the plane of the face `(-1, 1, 1)`. -/
theorem kleinCoord_pairing_zero {a : UpperHalfSpace}
    (h : -kleinCoord a 0 + kleinCoord a 1 + kleinCoord a 2 = 1) :
    kleinCoord (affineMatrix 0 ⟨1, -1⟩ • a) 0 = kleinCoord a 1 ∧
      kleinCoord (affineMatrix 0 ⟨1, -1⟩ • a) 1 = kleinCoord a 0 ∧
      kleinCoord (affineMatrix 0 ⟨1, -1⟩ • a) 2 = kleinCoord a 2 := by
  obtain ⟨h0, h1, h2⟩ := kleinCoord_affineMatrix_zero_smul_of_eq_one (σ := 1) (τ := -1)
    (by norm_num) (by norm_num) a (by linarith)
  exact ⟨by rw [h0]; ring, by rw [h1]; ring, h2⟩

/-- A point of the regular ideal octahedron that the second face pairing, seen on the other side
of the similarity, maps into the octahedron lies on the face `(-1, -1, 1)`. -/
theorem face_pairing_one {a : UpperHalfSpace} (ha : a ∈ idealOctahedron)
    (hb : inversionMatrix • affineMatrix 0 ⟨1, 1⟩ • a ∈ idealOctahedron) :
    -kleinCoord a 0 - kleinCoord a 1 + kleinCoord a 2 = 1 := by
  rw [inversionMatrix_smul_mem_idealOctahedron_iff] at hb
  have h1 := signed_sum_kleinCoord_le_one ha (s₀ := -1) (s₁ := -1) (s₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := signed_sum_kleinCoord_le_one hb (s₀ := 1) (s₁ := 1) (s₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have h := kleinCoord_eq_one_of_le_of_le (σ := 1) (τ := 1) (by norm_num) (by norm_num) a
    (by linarith) (by linarith)
  linarith

/-- The Klein coordinates of the image of a point of the plane of the face `(-1, -1, 1)` under
the second face pairing, seen on the other side of the similarity. -/
theorem kleinCoord_pairing_one {a : UpperHalfSpace}
    (h : -kleinCoord a 0 - kleinCoord a 1 + kleinCoord a 2 = 1) :
    kleinCoord (inversionMatrix • affineMatrix 0 ⟨1, 1⟩ • a) 0 = kleinCoord a 1 ∧
      kleinCoord (inversionMatrix • affineMatrix 0 ⟨1, 1⟩ • a) 1 = -kleinCoord a 0 ∧
      kleinCoord (inversionMatrix • affineMatrix 0 ⟨1, 1⟩ • a) 2 = -kleinCoord a 2 := by
  obtain ⟨h0, h1, h2⟩ := kleinCoord_affineMatrix_zero_smul_of_eq_one (σ := 1) (τ := 1)
    (by norm_num) (by norm_num) a (by linarith)
  rw [kleinCoord_inversionMatrix_smul_zero, kleinCoord_inversionMatrix_smul_one,
    kleinCoord_inversionMatrix_smul_two, h0, h1, h2]
  exact ⟨by ring, by ring, rfl⟩

/-- A point of the regular ideal octahedron that the third face pairing, seen on the other side
of the similarity, maps into the octahedron lies on the face `(-1, -1, -1)`. -/
theorem face_pairing_two {a : UpperHalfSpace} (ha : a ∈ idealOctahedron)
    (hb : inversionMatrix • affineMatrix 0 ⟨-1, 1⟩ • inversionMatrix • a ∈ idealOctahedron) :
    -kleinCoord a 0 - kleinCoord a 1 - kleinCoord a 2 = 1 := by
  rw [inversionMatrix_smul_mem_idealOctahedron_iff] at hb
  rw [← inversionMatrix_smul_mem_idealOctahedron_iff] at ha
  have h1 := signed_sum_kleinCoord_le_one ha (s₀ := 1) (s₁ := -1) (s₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := signed_sum_kleinCoord_le_one hb (s₀ := -1) (s₁ := 1) (s₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have h := kleinCoord_eq_one_of_le_of_le (σ := -1) (τ := 1) (by norm_num) (by norm_num)
    (inversionMatrix • a) (by linarith) (by linarith)
  rw [kleinCoord_inversionMatrix_smul_zero, kleinCoord_inversionMatrix_smul_one,
    kleinCoord_inversionMatrix_smul_two] at h
  linarith

/-- The Klein coordinates of the image of a point of the plane of the face `(-1, -1, -1)` under
the third face pairing, seen on the other side of the similarity. -/
theorem kleinCoord_pairing_two {a : UpperHalfSpace}
    (h : -kleinCoord a 0 - kleinCoord a 1 - kleinCoord a 2 = 1) :
    kleinCoord (inversionMatrix • affineMatrix 0 ⟨-1, 1⟩ • inversionMatrix • a) 0 =
        -kleinCoord a 1 ∧
      kleinCoord (inversionMatrix • affineMatrix 0 ⟨-1, 1⟩ • inversionMatrix • a) 1 =
        -kleinCoord a 0 ∧
      kleinCoord (inversionMatrix • affineMatrix 0 ⟨-1, 1⟩ • inversionMatrix • a) 2 =
        kleinCoord a 2 := by
  obtain ⟨h0, h1, h2⟩ := kleinCoord_affineMatrix_zero_smul_of_eq_one (σ := -1) (τ := 1)
    (by norm_num) (by norm_num) (inversionMatrix • a) (by
      rw [kleinCoord_inversionMatrix_smul_zero, kleinCoord_inversionMatrix_smul_one,
        kleinCoord_inversionMatrix_smul_two]
      linarith)
  rw [kleinCoord_inversionMatrix_smul_zero, kleinCoord_inversionMatrix_smul_one,
    kleinCoord_inversionMatrix_smul_two, h0, h1, h2, kleinCoord_inversionMatrix_smul_zero,
    kleinCoord_inversionMatrix_smul_one, kleinCoord_inversionMatrix_smul_two]
  exact ⟨by ring, by ring, by ring⟩

/-- A point of the regular ideal octahedron that the fourth face pairing, seen on the other side
of the similarity, maps into the octahedron lies on the face `(1, -1, -1)`. -/
theorem face_pairing_three {a : UpperHalfSpace} (ha : a ∈ idealOctahedron)
    (hb : affineMatrix 0 ⟨1, 1⟩ • inversionMatrix • a ∈ idealOctahedron) :
    kleinCoord a 0 - kleinCoord a 1 - kleinCoord a 2 = 1 := by
  rw [← inversionMatrix_smul_mem_idealOctahedron_iff] at ha
  have h1 := signed_sum_kleinCoord_le_one ha (s₀ := -1) (s₁ := -1) (s₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := signed_sum_kleinCoord_le_one hb (s₀ := 1) (s₁ := 1) (s₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have h := kleinCoord_eq_one_of_le_of_le (σ := 1) (τ := 1) (by norm_num) (by norm_num)
    (inversionMatrix • a) (by linarith) (by linarith)
  rw [kleinCoord_inversionMatrix_smul_zero, kleinCoord_inversionMatrix_smul_one,
    kleinCoord_inversionMatrix_smul_two] at h
  linarith

/-- The Klein coordinates of the image of a point of the plane of the face `(1, -1, -1)` under
the fourth face pairing, seen on the other side of the similarity. -/
theorem kleinCoord_pairing_three {a : UpperHalfSpace}
    (h : kleinCoord a 0 - kleinCoord a 1 - kleinCoord a 2 = 1) :
    kleinCoord (affineMatrix 0 ⟨1, 1⟩ • inversionMatrix • a) 0 = -kleinCoord a 1 ∧
      kleinCoord (affineMatrix 0 ⟨1, 1⟩ • inversionMatrix • a) 1 = kleinCoord a 0 ∧
      kleinCoord (affineMatrix 0 ⟨1, 1⟩ • inversionMatrix • a) 2 = -kleinCoord a 2 := by
  obtain ⟨h0, h1, h2⟩ := kleinCoord_affineMatrix_zero_smul_of_eq_one (σ := 1) (τ := 1)
    (by norm_num) (by norm_num) (inversionMatrix • a) (by
      rw [kleinCoord_inversionMatrix_smul_zero, kleinCoord_inversionMatrix_smul_one,
        kleinCoord_inversionMatrix_smul_two]
      linarith)
  rw [h0, h1, h2, kleinCoord_inversionMatrix_smul_zero, kleinCoord_inversionMatrix_smul_one,
    kleinCoord_inversionMatrix_smul_two]
  exact ⟨by ring, by ring, rfl⟩

/-! ### The gluing of the notion and the face pairings -/

/-- The first face pairing maps the placed point `a` of the plane of the face `(-1, 1, 1)` to
the placed point with the Klein coordinates `(k₁, k₀, k₂)`. -/
theorem pairing_zero_smul_place_eq {a b : UpperHalfSpace}
    (h : -kleinCoord a 0 + kleinCoord a 1 + kleinCoord a 2 = 1)
    (h0 : kleinCoord b 0 = kleinCoord a 1) (h1 : kleinCoord b 1 = kleinCoord a 0)
    (h2 : kleinCoord b 2 = kleinCoord a 2) : toSL (pairing 0) • place a = place b := by
  obtain ⟨e0, e1, e2⟩ := kleinCoord_pairing_zero h
  rw [pairing_zero_smul_place]
  congr 1
  apply kleinCoord_injective
  funext j
  fin_cases j
  exacts [e0.trans h0.symm, e1.trans h1.symm, e2.trans h2.symm]

/-- The second face pairing maps the placed point `a` of the plane of the face `(-1, -1, 1)` to
the placed point with the Klein coordinates `(k₁, -k₀, -k₂)`. -/
theorem pairing_one_smul_place_eq {a b : UpperHalfSpace}
    (h : -kleinCoord a 0 - kleinCoord a 1 + kleinCoord a 2 = 1)
    (h0 : kleinCoord b 0 = kleinCoord a 1) (h1 : kleinCoord b 1 = -kleinCoord a 0)
    (h2 : kleinCoord b 2 = -kleinCoord a 2) : toSL (pairing 1) • place a = place b := by
  obtain ⟨e0, e1, e2⟩ := kleinCoord_pairing_one h
  rw [pairing_one_smul_place]
  congr 1
  apply kleinCoord_injective
  funext j
  fin_cases j
  exacts [e0.trans h0.symm, e1.trans h1.symm, e2.trans h2.symm]

/-- The third face pairing maps the placed point `a` of the plane of the face `(-1, -1, -1)` to
the placed point with the Klein coordinates `(-k₁, -k₀, k₂)`. -/
theorem pairing_two_smul_place_eq {a b : UpperHalfSpace}
    (h : -kleinCoord a 0 - kleinCoord a 1 - kleinCoord a 2 = 1)
    (h0 : kleinCoord b 0 = -kleinCoord a 1) (h1 : kleinCoord b 1 = -kleinCoord a 0)
    (h2 : kleinCoord b 2 = kleinCoord a 2) : toSL (pairing 2) • place a = place b := by
  obtain ⟨e0, e1, e2⟩ := kleinCoord_pairing_two h
  rw [pairing_two_smul_place]
  congr 1
  apply kleinCoord_injective
  funext j
  fin_cases j
  exacts [e0.trans h0.symm, e1.trans h1.symm, e2.trans h2.symm]

/-- The fourth face pairing maps the placed point `a` of the plane of the face `(1, -1, -1)` to
the placed point with the Klein coordinates `(-k₁, k₀, -k₂)`. -/
theorem pairing_three_smul_place_eq {a b : UpperHalfSpace}
    (h : kleinCoord a 0 - kleinCoord a 1 - kleinCoord a 2 = 1)
    (h0 : kleinCoord b 0 = -kleinCoord a 1) (h1 : kleinCoord b 1 = kleinCoord a 0)
    (h2 : kleinCoord b 2 = -kleinCoord a 2) : toSL (pairing 3) • place a = place b := by
  obtain ⟨e0, e1, e2⟩ := kleinCoord_pairing_three h
  rw [pairing_three_smul_place]
  congr 1
  apply kleinCoord_injective
  funext j
  fin_cases j
  exacts [e0.trans h0.symm, e1.trans h1.symm, e2.trans h2.symm]

/-- The gluing of the notion, from a face that holds the first point and the three Klein
coordinates of the second point. -/
theorem gluing_of_kleinCoord {a b : ↥idealOctahedron} (ε : Fin 3 → ℤˣ)
    (hface : ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 + ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 +
      ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 = 1)
    (h0 : kleinCoord b 0 = ((ε 2 : ℤ) : ℝ) * kleinCoord a 1)
    (h1 : kleinCoord b 1 = -(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord a 0)
    (h2 : kleinCoord b 2 = -(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord a 2) :
    IsWhiteheadStructure.Gluing a b := by
  refine ⟨ε, ⟨a.2, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_three]
    exact hface
  · funext j
    fin_cases j
    exacts [h0, h1, h2]

/-- (KLEIN-2) A face pairing between two placed points of the regular ideal octahedron is the
gluing of the notion. -/
theorem gluing_of_glue {a b : ↥idealOctahedron}
    (h : Glue (place a) (place b)) : IsWhiteheadStructure.Gluing a b := by
  obtain ⟨-, -, l, hl⟩ := h
  fin_cases l
  · have hl' : place (b : UpperHalfSpace) = toSL (pairing 0) • place a := hl
    rw [pairing_zero_smul_place] at hl'
    have hb := place.injective hl'
    have hface := face_pairing_zero a.2 (hb ▸ b.2)
    obtain ⟨e0, e1, e2⟩ := kleinCoord_pairing_zero hface
    rw [← hb] at e0 e1 e2
    refine gluing_of_kleinCoord ![-1, 1, 1] ?_ ?_ ?_ ?_
    · simp
      linarith
    · simp [e0]
    · simp [e1]
    · simp [e2]
  · have hl' : place (b : UpperHalfSpace) = toSL (pairing 1) • place a := hl
    rw [pairing_one_smul_place] at hl'
    have hb := place.injective hl'
    have hface := face_pairing_one a.2 (hb ▸ b.2)
    obtain ⟨e0, e1, e2⟩ := kleinCoord_pairing_one hface
    rw [← hb] at e0 e1 e2
    refine gluing_of_kleinCoord ![-1, -1, 1] ?_ ?_ ?_ ?_
    · simp
      linarith
    · simp [e0]
    · simp [e1]
    · simp [e2]
  · have hl' : place (b : UpperHalfSpace) = toSL (pairing 2) • place a := hl
    rw [pairing_two_smul_place] at hl'
    have hb := place.injective hl'
    have hface := face_pairing_two a.2 (hb ▸ b.2)
    obtain ⟨e0, e1, e2⟩ := kleinCoord_pairing_two hface
    rw [← hb] at e0 e1 e2
    refine gluing_of_kleinCoord ![-1, -1, -1] ?_ ?_ ?_ ?_
    · simp
      linarith
    · simp [e0]
    · simp [e1]
    · simp [e2]
  · have hl' : place (b : UpperHalfSpace) = toSL (pairing 3) • place a := hl
    rw [pairing_three_smul_place] at hl'
    have hb := place.injective hl'
    have hface := face_pairing_three a.2 (hb ▸ b.2)
    obtain ⟨e0, e1, e2⟩ := kleinCoord_pairing_three hface
    rw [← hb] at e0 e1 e2
    refine gluing_of_kleinCoord ![1, -1, -1] ?_ ?_ ?_ ?_
    · simp
      linarith
    · simp [e0]
    · simp [e1]
    · simp [e2]

/-- (KLEIN-3) Two points that the gluing of the notion identifies are placed in one orbit of the
Whitehead matrices. -/
theorem exists_cong_smul_place_eq {a b : ↥idealOctahedron}
    (h : IsWhiteheadStructure.Gluing a b) :
    ∃ W : SpecialLinearGroup (Fin 2) GaussianInt, Cong W ∧ toSL W • place a = place b := by
  obtain ⟨ε, ⟨-, hface⟩, hrule⟩ := h
  rw [Fin.sum_univ_three] at hface
  have h0 : kleinCoord b 0 = ((ε 2 : ℤ) : ℝ) * kleinCoord a 1 := congrFun hrule 0
  have h1 : kleinCoord b 1 = -(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord a 0 := congrFun hrule 1
  have h2 : kleinCoord b 2 = -(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord a 2 :=
    congrFun hrule 2
  have inv : ∀ l, toSL (pairing l) • place (b : UpperHalfSpace) = place a →
      ∃ W : SpecialLinearGroup (Fin 2) GaussianInt, Cong W ∧ toSL W • place a = place b :=
    fun l hl => ⟨(pairing l)⁻¹, (cong_pairing l).inv, by
      rw [map_inv, inv_smul_eq_iff, hl]⟩
  rcases Int.units_eq_one_or (ε 0) with e0 | e0 <;>
    rcases Int.units_eq_one_or (ε 1) with e1 | e1 <;>
    rcases Int.units_eq_one_or (ε 2) with e2 | e2 <;>
    simp only [e0, e1, e2] at hface h0 h1 h2 <;>
    norm_num at hface h0 h1 h2
  · exact inv 3 (pairing_three_smul_place_eq (by linarith) (by linarith) (by linarith)
      (by linarith))
  · exact inv 2 (pairing_two_smul_place_eq (by linarith) (by linarith) (by linarith)
      (by linarith))
  · exact inv 0 (pairing_zero_smul_place_eq (by linarith) (by linarith) (by linarith)
      (by linarith))
  · exact ⟨pairing 3, cong_pairing 3, pairing_three_smul_place_eq (by linarith) (by linarith)
      (by linarith) (by linarith)⟩
  · exact ⟨pairing 0, cong_pairing 0, pairing_zero_smul_place_eq (by linarith) (by linarith)
      (by linarith) (by linarith)⟩
  · exact inv 1 (pairing_one_smul_place_eq (by linarith) (by linarith) (by linarith)
      (by linarith))
  · exact ⟨pairing 1, cong_pairing 1, pairing_one_smul_place_eq (by linarith) (by linarith)
      (by linarith) (by linarith)⟩
  · exact ⟨pairing 2, cong_pairing 2, pairing_two_smul_place_eq (by linarith) (by linarith)
      (by linarith) (by linarith)⟩

end Hyperbolic.Whitehead

end

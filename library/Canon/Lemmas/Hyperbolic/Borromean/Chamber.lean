/-
The six reflections of the right-angled chamber in coordinates.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Group
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.MoebiusHeight

/-!
# The six reflections in coordinates and the chamber

The six generators `Hyperbolic.Borromean.refl f` of the reflection group are given as Möbius
transformations composed with complex conjugation.  This file computes them in the coordinates
`(z, t)` of the upper half-space: four of them act on `z` by a reflection of the plane and keep
`t`, the two others are the inversions in the unit spheres centred at `0` and at `1 + i`.  Each
fixes the points of its plane `wallOf f`.  The chamber is a closed, hence measurable, set, and a
point of the chamber lies on at most one plane of each colour.
-/

open Matrix Complex Metric ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace

/-- The generator `refl f` sends a point to the image, under the Möbius transformation of the
matrix `reflMatrix f`, of its complex conjugate. -/
theorem refl_apply (f : Fin 6) (p : UpperHalfSpace) :
    refl f p = Picard.toSL (reflMatrix f) • reflection p := rfl

/-- The entries of the complex matrix of `reflMatrix f`, from the real and imaginary parts of the
Gaussian integers. -/
theorem toSL_reflMatrix_apply (f : Fin 6) (i j : Fin 2) :
    Picard.toSL (reflMatrix f) i j =
      ((reflMatrix f i j).re : ℂ) + ((reflMatrix f i j).im : ℂ) * I := by
  rw [Picard.toSL_apply, GaussianInt.toComplex_def]

/-- The first generator is the reflection `z ↦ -conj z` of the plane. -/
theorem refl_zero_apply_z (p : UpperHalfSpace) : (refl 0 p).z = -conj p.z := by
  rw [refl_apply, smul_z_of_lower_left_eq_zero _ (by rw [toSL_reflMatrix_apply]; simp [reflMatrix]),
    reflection_apply_z]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]

/-- The first generator keeps heights. -/
theorem refl_zero_apply_t (p : UpperHalfSpace) : (refl 0 p).t = p.t := by
  rw [refl_apply, smul_t_of_lower_left_eq_zero _ (by rw [toSL_reflMatrix_apply]; simp [reflMatrix]),
    reflection_apply_t]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]

/-- The second generator is the reflection `z ↦ 2 - conj z` of the plane. -/
theorem refl_one_apply_z (p : UpperHalfSpace) : (refl 1 p).z = 2 - conj p.z := by
  rw [refl_apply, smul_z_of_lower_left_eq_zero _ (by rw [toSL_reflMatrix_apply]; simp [reflMatrix]),
    reflection_apply_z]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]
  linear_combination (-2 : ℂ) * I_sq

/-- The second generator keeps heights. -/
theorem refl_one_apply_t (p : UpperHalfSpace) : (refl 1 p).t = p.t := by
  rw [refl_apply, smul_t_of_lower_left_eq_zero _ (by rw [toSL_reflMatrix_apply]; simp [reflMatrix]),
    reflection_apply_t]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]

/-- The third generator is the complex conjugation `z ↦ conj z`. -/
theorem refl_two_apply_z (p : UpperHalfSpace) : (refl 2 p).z = conj p.z := by
  rw [refl_apply, smul_z_of_lower_left_eq_zero _ (by rw [toSL_reflMatrix_apply]; simp [reflMatrix]),
    reflection_apply_z]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]

/-- The third generator keeps heights. -/
theorem refl_two_apply_t (p : UpperHalfSpace) : (refl 2 p).t = p.t := by
  rw [refl_apply, smul_t_of_lower_left_eq_zero _ (by rw [toSL_reflMatrix_apply]; simp [reflMatrix]),
    reflection_apply_t]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]

/-- The fourth generator is the reflection `z ↦ conj z + 2i` of the plane. -/
theorem refl_three_apply_z (p : UpperHalfSpace) : (refl 3 p).z = conj p.z + 2 * I := by
  rw [refl_apply, smul_z_of_lower_left_eq_zero _ (by rw [toSL_reflMatrix_apply]; simp [reflMatrix]),
    reflection_apply_z]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]

/-- The fourth generator keeps heights. -/
theorem refl_three_apply_t (p : UpperHalfSpace) : (refl 3 p).t = p.t := by
  rw [refl_apply, smul_t_of_lower_left_eq_zero _ (by rw [toSL_reflMatrix_apply]; simp [reflMatrix]),
    reflection_apply_t]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]

/-- The denominator of the fifth generator at the conjugate of `p`. -/
theorem denom_reflMatrix_four (p : UpperHalfSpace) :
    denom (Picard.toSL (reflMatrix 4)) (reflection p) = normSq p.z + p.t ^ 2 := by
  rw [denom, reflection_apply_z, reflection_apply_t]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix, normSq_apply]
  ring

/-- The fifth generator acts on `z` as the inversion in the unit sphere centred at `0`. -/
theorem refl_four_apply_z (p : UpperHalfSpace) :
    (refl 4 p).z = p.z / ((normSq p.z + p.t ^ 2 : ℝ) : ℂ) := by
  rw [refl_apply, smul_z, denom_reflMatrix_four, reflection_apply_z, reflection_apply_t]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix]
  rw [← mul_assoc, I_mul_I, neg_mul, one_mul, neg_neg]

/-- The fifth generator acts on heights as the inversion in the unit sphere centred at `0`. -/
theorem refl_four_apply_t (p : UpperHalfSpace) :
    (refl 4 p).t = p.t / (normSq p.z + p.t ^ 2) := by
  rw [refl_apply, smul_t, denom_reflMatrix_four, reflection_apply_t]

/-- The denominator of the sixth generator at the conjugate of `p`. -/
theorem denom_reflMatrix_five (p : UpperHalfSpace) :
    denom (Picard.toSL (reflMatrix 5)) (reflection p) = normSq (p.z - (1 + I)) + p.t ^ 2 := by
  rw [denom, reflection_apply_z, reflection_apply_t]
  simp only [toSL_reflMatrix_apply]
  simp [reflMatrix, normSq_apply]
  ring

/-- The sixth generator acts on `z` as the inversion in the unit sphere centred at `1 + i`. -/
theorem refl_five_apply_z (p : UpperHalfSpace) :
    (refl 5 p).z = 1 + I + (p.z - (1 + I)) / ((normSq (p.z - (1 + I)) + p.t ^ 2 : ℝ) : ℂ) := by
  have hD : ((normSq (p.z - (1 + I)) + p.t ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have h := denom_pos (Picard.toSL (reflMatrix 5)) (reflection p)
    rw [denom_reflMatrix_five] at h
    exact_mod_cast h.ne'
  have h2 : (1 + I + (p.z - (1 + I)) / ((normSq (p.z - (1 + I)) + p.t ^ 2 : ℝ) : ℂ)) *
      ((normSq (p.z - (1 + I)) + p.t ^ 2 : ℝ) : ℂ) =
      (1 + I) * ((normSq (p.z - (1 + I)) + p.t ^ 2 : ℝ) : ℂ) + (p.z - (1 + I)) := by
    rw [add_mul, div_mul_cancel₀ _ hD]
  rw [refl_apply, smul_z, denom_reflMatrix_five, reflection_apply_z, reflection_apply_t,
    div_eq_iff hD, h2]
  simp only [toSL_reflMatrix_apply]
  apply Complex.ext <;> simp [reflMatrix, normSq_apply, pow_two] <;> ring

/-- The sixth generator acts on heights as the inversion in the unit sphere centred at
`1 + i`. -/
theorem refl_five_apply_t (p : UpperHalfSpace) :
    (refl 5 p).t = p.t / (normSq (p.z - (1 + I)) + p.t ^ 2) := by
  rw [refl_apply, smul_t, denom_reflMatrix_five, reflection_apply_t]

/-- Each of the six generators fixes every point of its plane. -/
theorem refl_apply_of_mem_wallOf {f : Fin 6} {p : UpperHalfSpace} (hp : p ∈ wallOf f) :
    refl f p = p := by
  fin_cases f
  · have h : p.z.re = 0 := hp
    change refl 0 p = p
    refine UpperHalfSpace.ext ?_ (refl_zero_apply_t p)
    rw [refl_zero_apply_z]
    apply Complex.ext <;> simp [h]
  · have h : p.z.re = 1 := hp
    change refl 1 p = p
    refine UpperHalfSpace.ext ?_ (refl_one_apply_t p)
    rw [refl_one_apply_z]
    apply Complex.ext <;> simp [h]
    norm_num
  · have h : p.z.im = 0 := hp
    change refl 2 p = p
    refine UpperHalfSpace.ext ?_ (refl_two_apply_t p)
    rw [refl_two_apply_z]
    apply Complex.ext <;> simp [h]
  · have h : p.z.im = 1 := hp
    change refl 3 p = p
    refine UpperHalfSpace.ext ?_ (refl_three_apply_t p)
    rw [refl_three_apply_z]
    apply Complex.ext <;> simp [h]
    norm_num
  · have h : normSq p.z + p.t ^ 2 = 1 := hp
    change refl 4 p = p
    refine UpperHalfSpace.ext ?_ ?_
    · rw [refl_four_apply_z, h, ofReal_one, div_one]
    · rw [refl_four_apply_t, h, div_one]
  · have h : normSq (p.z - (1 + I)) + p.t ^ 2 = 1 := hp
    change refl 5 p = p
    refine UpperHalfSpace.ext ?_ ?_
    · rw [refl_five_apply_z, h, ofReal_one, div_one, add_sub_cancel]
    · rw [refl_five_apply_t, h, div_one]

/-- The chamber is a closed subset of hyperbolic 3-space. -/
theorem isClosed_chamber : IsClosed chamber := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have hre : Continuous fun p : UpperHalfSpace => p.z.re := continuous_re.comp hz
  have him : Continuous fun p : UpperHalfSpace => p.z.im := continuous_im.comp hz
  have h0 : Continuous fun p : UpperHalfSpace => normSq p.z + p.t ^ 2 :=
    (continuous_normSq.comp hz).add (ht.pow 2)
  have h1 : Continuous fun p : UpperHalfSpace => normSq (p.z - (1 + I)) + p.t ^ 2 :=
    (continuous_normSq.comp (hz.sub continuous_const)).add (ht.pow 2)
  exact (isClosed_le continuous_const hre).inter <| (isClosed_le hre continuous_const).inter <|
    (isClosed_le continuous_const him).inter <| (isClosed_le him continuous_const).inter <|
    (isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)

/-- The chamber is a measurable subset of hyperbolic 3-space. -/
theorem measurableSet_chamber : MeasurableSet chamber :=
  isClosed_chamber.measurableSet

/-- A point of the chamber that lies on two of the six planes of one colour lies on one plane
only: the two planes of a colour have no common point in hyperbolic 3-space. -/
theorem eq_of_colour_eq {p : UpperHalfSpace} (hp : p ∈ chamber) {f f' : Fin 6}
    (hf : p ∈ wallOf f) (hf' : p ∈ wallOf f') (h : colour f = colour f') : f = f' := by
  have ht := p.t_pos
  have key : ∀ g g' : Fin 6, p ∈ wallOf g → p ∈ wallOf g' → colour g = colour g' → g ≤ g' →
      g = g' := by
    intro g g' hg hg' hc hle
    fin_cases g <;> fin_cases g' <;> first
      | rfl
      | exact absurd hc (by decide)
      | exact absurd hle (by decide)
      | skip
    · have h0 : p.z.re = 0 := hg
      have h1 : p.z.re = 1 := hg'
      rw [h0] at h1
      exact absurd h1 zero_ne_one
    · have h0 : p.z.im = 0 := hg
      have h1 : normSq (p.z - (1 + I)) + p.t ^ 2 = 1 := hg'
      rw [normSq_apply] at h1
      simp [h0] at h1
      have hre : 0 ≤ p.z.re := hp.1
      nlinarith [mul_self_nonneg (p.z.re - 1), pow_pos ht 2, hre]
    · have h0 : p.z.im = 1 := hg
      have h1 : normSq p.z + p.t ^ 2 = 1 := hg'
      rw [normSq_apply, h0] at h1
      nlinarith [mul_self_nonneg p.z.re, pow_pos ht 2]
  rcases le_total f f' with hle | hle
  · exact key f f' hf hf' h hle
  · exact (key f' f hf' hf h.symm hle).symm

end Borromean

end Hyperbolic

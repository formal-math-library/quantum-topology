/-
The holomorphic automorphisms of the upper half-plane.
-/
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Automorphisms of the upper half-plane

A bijection of the upper half-plane which is holomorphic with holomorphic inverse is the Möbius
transformation of a real matrix of determinant one.  After composing with a Möbius transformation
it fixes `i`, and in the Cayley coordinate it is then a rotation by the lemma of Schwarz.

## Main statements

* `Kleinian.Uniformisation.exists_smul_eq_of_differentiableOn`: the automorphisms.
-/

open Complex Metric Set
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups Manifold

noncomputable section

namespace Kleinian.Uniformisation

/-- The Cayley coordinate `(z - i) / (z + i)` of the upper half-plane. -/
def cayleyCoord (z : ℂ) : ℂ := (z - I) / (z + I)

/-- The point of the upper half-plane with a given Cayley coordinate. -/
def cayleyPoint (u : ℂ) : ℂ := I * (1 + u) / (1 - u)

/-- A point above the real line is not the pole of the Cayley coordinate. -/
theorem add_I_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The Cayley coordinate takes the upper half-plane into the unit disc. -/
theorem norm_cayleyCoord_lt_one {z : ℂ} (hz : 0 < z.im) : ‖cayleyCoord z‖ < 1 := by
  rw [cayleyCoord, norm_div, div_lt_one (norm_pos_iff.2 (add_I_ne_zero_of_im_pos hz))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

/-- A point of the unit disc is not the pole of `cayleyPoint`. -/
theorem one_sub_ne_zero_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h, norm_one] at hu
  exact lt_irrefl _ hu

/-- The points with coordinate in the unit disc lie above the real line. -/
theorem im_cayleyPoint_pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < (cayleyPoint u).im := by
  have h1 : 0 < normSq (1 - u) := normSq_pos.2 (one_sub_ne_zero_of_norm_lt_one hu)
  have h2 : u.re * u.re + u.im * u.im < 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hu two_ne_zero
  have h3 : (cayleyPoint u).im = (1 - (u.re * u.re + u.im * u.im)) / normSq (1 - u) := by
    simp only [cayleyPoint, div_im, mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im,
      one_re, one_im]
    ring
  rw [h3]
  exact div_pos (by linarith) h1

/-- `cayleyPoint` undoes the Cayley coordinate. -/
theorem cayleyPoint_cayleyCoord {z : ℂ} (hz : 0 < z.im) : cayleyPoint (cayleyCoord z) = z := by
  have h := add_I_ne_zero_of_im_pos hz
  have h1 : 1 + cayleyCoord z = 2 * z / (z + I) := by
    rw [cayleyCoord, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring
  have h2 : 1 - cayleyCoord z = 2 * I / (z + I) := by
    rw [cayleyCoord, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  have hI := I_ne_zero
  rw [cayleyPoint, h1, h2]
  field_simp

/-- The coordinate of `cayleyPoint u` is `u`. -/
theorem cayleyCoord_cayleyPoint {u : ℂ} (hu : ‖u‖ < 1) : cayleyCoord (cayleyPoint u) = u := by
  have h := one_sub_ne_zero_of_norm_lt_one hu
  have h1 : cayleyPoint u - I = 2 * I * u / (1 - u) := by
    rw [cayleyPoint, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  have h2 : cayleyPoint u + I = 2 * I / (1 - u) := by
    rw [cayleyPoint, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring
  have hI := I_ne_zero
  rw [cayleyCoord, h1, h2]
  field_simp

/-- The rotation of the hyperbolic plane about `i` by the angle `2 t`. -/
def rotationAtI (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t], by
    rw [Matrix.det_fin_two_of]; linear_combination Real.cos_sq_add_sin_sq t⟩

/-- In the Cayley coordinate the rotation is multiplication by `exp (2 t i)`. -/
theorem cayleyCoord_rotationAtI_smul (t : ℝ) (z : ℍ) :
    cayleyCoord (↑(rotationAtI t • z) : ℂ) = Complex.exp (2 * t * I) * cayleyCoord z := by
  have hden : (-Real.sin t : ℂ) * z + Real.cos t ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos] at him
    rcases him with hs | him
    · rw [hs, ofReal_zero, neg_zero, zero_mul, zero_add, ofReal_eq_zero] at h
      nlinarith [Real.cos_sq_add_sin_sq t]
    · exact z.im_ne_zero him
  have hsm : (↑(rotationAtI t • z) : ℂ) =
      (Real.cos t * z + Real.sin t) / ((-Real.sin t : ℂ) * z + Real.cos t) := by
    rw [coe_specialLinearGroup_apply]
    simp [rotationAtI]
  have hadd := add_I_ne_zero_of_im_pos (rotationAtI t • z).im_pos
  have hz := add_I_ne_zero_of_im_pos z.im_pos
  rw [hsm] at hadd ⊢
  set c : ℂ := ((Real.cos t : ℝ) : ℂ)
  set s : ℂ := ((Real.sin t : ℝ) : ℂ)
  set d : ℂ := -s * z + c
  have hnum : ∀ w : ℂ, (c * z + s) / d + w = ((c * z + s) + w * d) / d := fun w => by
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
  have e1 : c * z + s - I * d = (c + s * I) * (z - I) := by
    simp only [d]; linear_combination s * I_mul_I
  have e2 : c * z + s + I * d = (c - s * I) * (z + I) := by
    simp only [d]; linear_combination s * I_mul_I
  have hp : c + s * I = Complex.exp (t * I) := by
    rw [Complex.exp_mul_I]; simp [c, s]
  have hm : c - s * I = Complex.exp (-(t * I)) := by
    rw [← neg_mul, Complex.exp_mul_I]; simp [c, s, sub_eq_add_neg]
  rw [cayleyCoord, cayleyCoord, sub_eq_add_neg _ I, hnum, hnum, div_div_div_cancel_right₀ hden,
    neg_mul, ← sub_eq_add_neg, e1, e2, hp, hm, Complex.exp_neg,
    show (2 * t * I : ℂ) = t * I + t * I by ring, Complex.exp_add]
  have hexp := Complex.exp_ne_zero (t * I : ℂ)
  field_simp

/-- **The holomorphic automorphisms of the upper half-plane** are the Möbius transformations of
the real matrices of determinant one. -/
theorem exists_smul_eq_of_differentiableOn (G : ℍ ≃ ℍ)
    (hG : DifferentiableOn ℂ (fun z => ((G (ofComplex z) : ℍ) : ℂ)) {z | 0 < z.im})
    (hG' : DifferentiableOn ℂ (fun z => ((G.symm (ofComplex z) : ℍ) : ℂ)) {z | 0 < z.im}) :
    ∃ g : SL(2, ℝ), ∀ z : ℍ, G z = g • z := by
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq SL(2, ℝ) (G UpperHalfPlane.I) UpperHalfPlane.I
  have hsmul : ∀ g : SL(2, ℝ),
      DifferentiableOn ℂ (fun z => ((g • ofComplex z : ℍ) : ℂ)) {z | 0 < z.im} := fun g =>
    mdifferentiable_iff.1 (mdifferentiable_coe.comp (mdifferentiable_smul (g := (g : GL (Fin 2) ℝ))
      (by simp)))
  -- the normalised map and its inverse, in the Cayley coordinate
  set F : ℍ ≃ ℍ := G.trans (MulAction.toPerm g₀) with hF
  set K : ℂ → ℂ := fun u => cayleyCoord (F (ofComplex (cayleyPoint u))) with hK
  set K' : ℂ → ℂ := fun u => cayleyCoord (F.symm (ofComplex (cayleyPoint u))) with hK'
  have hIcoord : ofComplex (cayleyPoint 0) = UpperHalfPlane.I := by
    rw [show cayleyPoint 0 = (UpperHalfPlane.I : ℂ) by simp [cayleyPoint], ofComplex_apply]
  have hbase : ∀ E : ℍ → ℍ, DifferentiableOn ℂ (fun z => ((E (ofComplex z) : ℍ) : ℂ))
      {z | 0 < z.im} →
      DifferentiableOn ℂ (fun u => cayleyCoord (E (ofComplex (cayleyPoint u)))) (ball 0 1) := by
    intro E hE
    have h1 : DifferentiableOn ℂ cayleyPoint (ball 0 1) := fun u hu => by
      have := one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.1 hu)
      exact DifferentiableAt.differentiableWithinAt (by unfold cayleyPoint; fun_prop (disch := assumption))
    have h2 : DifferentiableOn ℂ cayleyCoord {z | 0 < z.im} := fun z hz => by
      have := add_I_ne_zero_of_im_pos hz
      exact DifferentiableAt.differentiableWithinAt (by unfold cayleyCoord; fun_prop (disch := assumption))
    have h3 := hE.comp h1 fun u hu => im_cayleyPoint_pos (mem_ball_zero_iff.1 hu)
    exact h2.comp h3 fun u _ => (E (ofComplex (cayleyPoint u))).im_pos
  have hKd : DifferentiableOn ℂ K (ball 0 1) := by
    refine hbase (fun z => g₀ • G z) ?_
    refine ((hsmul g₀).comp hG fun z _ => (G (ofComplex z)).im_pos).congr fun z _ => ?_
    simp
  have hK'd : DifferentiableOn ℂ K' (ball 0 1) := by
    refine hbase (fun z => G.symm (g₀⁻¹ • z)) ?_
    refine (hG'.comp (hsmul g₀⁻¹) fun z _ => (g₀⁻¹ • ofComplex z).im_pos).congr fun z _ => ?_
    simp
  have hmaps : ∀ E : ℍ → ℍ,
      MapsTo (fun u => cayleyCoord (E (ofComplex (cayleyPoint u)))) (ball 0 1) (ball 0 1) :=
    fun E u _ => mem_ball_zero_iff.2 (norm_cayleyCoord_lt_one (E _).im_pos)
  have hK0 : K 0 = 0 := by
    simp [hK, hF, hIcoord, hg₀, cayleyCoord]
  have hK'0 : K' 0 = 0 := by
    have : F.symm UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [Equiv.symm_apply_eq]; simp [hF, hg₀]
    simp [hK', hIcoord, this, cayleyCoord]
  have hinv : ∀ u ∈ ball (0 : ℂ) 1, K' (K u) = u := by
    intro u hu
    have hu' := mem_ball_zero_iff.1 hu
    simp only [hK, hK']
    rw [cayleyPoint_cayleyCoord (F _).im_pos, ofComplex_apply, Equiv.symm_apply_apply,
      ofComplex_apply_of_im_pos (im_cayleyPoint_pos hu')]
    exact cayleyCoord_cayleyPoint hu'
  have hnorm : ∀ u ∈ ball (0 : ℂ) 1, ‖K u‖ = ‖u‖ := by
    intro u hu
    refine le_antisymm (norm_le_norm_of_mapsTo_ball hKd ?_ hK0 (mem_ball_zero_iff.1 hu)) ?_
    · exact (hmaps F).mono_right ball_subset_closedBall
    · have h := norm_le_norm_of_mapsTo_ball hK'd ((hmaps F.symm).mono_right ball_subset_closedBall)
        hK'0 (mem_ball_zero_iff.1 ((hmaps F) hu))
      rwa [hinv u hu] at h
  -- the lemma of Schwarz
  have hhalf : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]; norm_num
  obtain ⟨C, hC, hlin⟩ := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (c := (0 : ℂ))
    (R₁ := 1) (R₂ := 1) hKd (by rw [hK0]; exact (hmaps F).mono_right ball_subset_closedBall)
    ⟨2⁻¹, hhalf, by
      rw [dslope_of_ne _ (by norm_num : (2⁻¹ : ℂ) ≠ 0), slope_def_field, hK0, sub_zero, sub_zero,
        norm_div, hnorm _ hhalf]
      norm_num⟩
  refine ⟨g₀⁻¹ * rotationAtI (Complex.arg C / 2), fun z => ?_⟩
  rw [mul_smul, eq_inv_smul_iff]
  refine UpperHalfPlane.ext ?_
  rw [← cayleyPoint_cayleyCoord (g₀ • G z).im_pos,
    ← cayleyPoint_cayleyCoord (rotationAtI (Complex.arg C / 2) • z).im_pos]
  refine congrArg cayleyPoint ?_
  have hzb : cayleyCoord z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (norm_cayleyCoord_lt_one z.im_pos)
  have h := hlin hzb
  rw [hK0] at h
  simp only [hK, cayleyPoint_cayleyCoord z.im_pos, ofComplex_apply, zero_add, sub_zero,
    smul_eq_mul] at h
  have hC1 : Complex.exp (2 * ((Complex.arg C / 2 : ℝ) : ℂ) * I) = C := by
    have := norm_mul_exp_arg_mul_I C
    rw [hC, div_one, ofReal_one, one_mul] at this
    convert this using 2
    push_cast; ring
  rw [cayleyCoord_rotationAtI_smul, hC1, mul_comm]
  simpa [hF] using h

end Kleinian.Uniformisation

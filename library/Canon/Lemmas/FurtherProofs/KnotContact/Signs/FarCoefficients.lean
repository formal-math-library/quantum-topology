/-
Coefficients in the coordinate at infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Coefficients

/-!
# Coefficients at infinity

The coefficients of a problem on the half plane are seen in the coordinate `-1 / (ν * z)`, in which
infinity is the origin.  At the scale of the norm nearness does not depend on the coordinate.

## Main definitions

* `KnotContact.Coefficients.far T ν`: the coefficients in the coordinate `-1 / (ν * z)`.

## Main results

* `KnotContact.IsNearBy.far`: nearness.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The coefficients in the coordinate `-1 / (ν * z)`. -/
def Coefficients.far (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) (ν : ℝ) :
    Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec) :=
  (fun s => T.1 (-1 / (ν * s)), fun z => ν • invertForm T.2 (ν * z))

/-- The derivative in the coordinate `-1 / (ν * s)`. -/
private theorem deriv_comp_far {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V)
    {ν s : ℝ} (hν : ν ≠ 0) (hs : s ≠ 0) :
    deriv (fun s => f (-1 / (ν * s))) s = (ν * s ^ 2)⁻¹ • deriv f (-1 / (ν * s)) := by
  have h1 {s : ℝ} (hs : s ≠ 0) : HasDerivAt (fun s : ℝ => -1 / (ν * s)) (ν * s ^ 2)⁻¹ s := by
    refine ((hasDerivAt_const s (-1 : ℝ)).div ((hasDerivAt_id s).const_mul ν)
      (mul_ne_zero hν hs)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  by_cases hf : DifferentiableAt ℝ f (-1 / (ν * s))
  · exact (hf.hasDerivAt.scomp s (h1 hs)).deriv
  rw [deriv_zero_of_not_differentiableAt hf, smul_zero, deriv_zero_of_not_differentiableAt]
  refine fun h => hf ?_
  have h0 : -1 / (ν * s) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero hν hs)
  have h2 (t : ℝ) : -1 / (ν * (-1 / (ν * t))) = t := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
  have h3 : DifferentiableAt ℝ (fun s => f (-1 / (ν * s))) (-1 / (ν * (-1 / (ν * s)))) := by
    rwa [h2]
  exact (h3.comp (f := fun s : ℝ => -1 / (ν * s)) _ (h1 h0).differentiableAt).congr_of_eventuallyEq
    (.of_forall fun t => congrArg f (h2 t).symm)

/-- At the scale of the norm nearness does not depend on the coordinate. -/
theorem IsNearBy.far {O : Set ℂ} {η : ℝ}
    {T T' : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)}
    (h : IsNearBy (‖·‖) O η T T') {ν : ℝ} (hν : 0 < ν) :
    IsNearBy (‖·‖) {z | z ≠ 0 ∧ invert (ν * z) ∈ O} η (T.far ν) (T'.far ν) := by
  have hO {s : ℝ} (hs : invert (ν * s) ∈ O) : ((-1 / (ν * s) : ℝ) : ℂ) ∈ O := by
    rw [invert] at hs
    exact_mod_cast hs
  refine ⟨fun s hs => h.frame _ (hO hs.2), fun s hs => ?_, fun z hz => ?_⟩
  · have hs0 : s ≠ 0 := by simpa using hs.1
    refine (Eq.le ?_).trans (h.deriv _ (hO hs.2))
    simp only [Coefficients.far]
    rw [deriv_comp_far _ hν.ne' hs0, deriv_comp_far _ hν.ne' hs0, ← smul_sub, norm_smul,
      ← mul_assoc, Complex.norm_real, Complex.norm_real]
    congr 1
    rw [norm_inv, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one]
    have h1 := norm_pos_iff.2 hs0
    have h2 := norm_pos_iff.2 hν.ne'
    field_simp
  · have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν.ne'
    have h1 : invert (ν * z) ∈ upperHalf := invert_mem_upperHalf (by
      rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
      exact mul_nonneg hν.le hz.2)
    refine (Eq.le ?_).trans (h.potential _ ⟨hz.1.2, h1⟩)
    have h3 (A B : Vec →L[ℝ] Vec) (c : ℂ) : ‖ν • c • A - ν • c • B‖ = ν * ‖c‖ * ‖A - B‖ := by
      have h4 : ν • c • A - ν • c • B = ν • c • (A - B) := by
        rw [smul_sub c]
        exact (smul_sub ν _ _).symm
      rw [h4, norm_smul, norm_smul, Real.norm_of_nonneg hν.le, mul_assoc]
    refine (congrArg (‖z‖ * ·) (h3 _ _ _)).trans ?_
    rw [← mul_assoc, norm_invert]
    congr 1
    have h2 := norm_pos_iff.2 hz.1.1
    rw [norm_inv, norm_pow, RCLike.norm_conj, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hν.le]
    field_simp

end KnotContact

end

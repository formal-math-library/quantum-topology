import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.TwistValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.VertexFun

/-!
# The vertex function at a class twist

An element that acts as the transvection of sign `s` along a class `v` in the span of the first
generators, with crossed vector `c v`, has, with `p = ω(e, v)` for the sum `e` of the second
generators, the vertex function `(d - 2 c p - s p² + 3 s) / 4`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsClassTwist.inv`: the inverse of a twist.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsClassTwist.vertexFun_eq`: the value.
-/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  LinearMap.BilinForm Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g n : ℕ}

namespace IsClassTwist

variable {a : wordStabilizer g} {s c : ℤ} {v : Vec g}

/-- **The inverse of a twist.** -/
theorem inv (h : IsClassTwist a s c v) : IsClassTwist a⁻¹ (-s) (-c) v := by
  have hM : ∀ x, classMatrix (a : Aut g) *ᵥ (x + (-s * omega x v) • v) = x := fun x => by
    simp only [h.mulVec_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      omega_self, smul_eq_mul, mul_zero, add_zero]
    module
  have hinv : ∀ x, classMatrix ((a⁻¹ : wordStabilizer g) : Aut g) *ᵥ x =
      x + (-s * omega x v) • v := fun x => by
    conv_lhs => rw [← hM x, mulVec_mulVec, ← classMatrix_mul, ← Subgroup.coe_mul, inv_mul_cancel,
      Subgroup.coe_one, classMatrix_one, one_mulVec]
  refine ⟨hinv, ?_⟩
  have := crossed_mul a⁻¹ a
  rw [inv_mul_cancel, Subgroup.coe_one, crossed_one, h.crossed_eq, hinv] at this
  simp only [map_smul, LinearMap.smul_apply, omega_self, smul_zero, mul_zero, zero_smul,
    add_zero] at this
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left this.symm

/-- The action on the shift. -/
theorem mulVec_fieldShift (h : IsClassTwist a s c v) :
    classMatrix (a : Aut g) *ᵥ fieldShift g =
      fieldShift g + (s * omega (fieldShift g) v) • v :=
  h.mulVec_eq _

/-- The correction of the shift. -/
theorem shiftCorrection_eq (h : IsClassTwist a s c v) :
    shiftCorrection a =
      -2 * c * omega (fieldShift g) v - s * omega (fieldShift g) v ^ 2 := by
  rw [shiftCorrection, h.crossed_eq, h.mulVec_fieldShift]
  simp only [map_add, map_smul, LinearMap.smul_apply, omega_self, smul_eq_mul,
    omega_swap (fieldShift g) v]
  ring

/-- **The vertex function at a twist.** -/
theorem vertexFun_eq (h : IsClassTwist a s c v) (d : wordStabilizer g → ℚ) (hs : s * s = 1)
    (hv : ∀ i, v (.inr i) = 0) (hv₀ : v ≠ 0) :
    vertexFun d a = (d a - 2 * c * omega (fieldShift g) v -
      s * (omega (fieldShift g) v : ℚ) ^ 2 + 3 * s) / 4 := by
  have hv' : realVec v ∈ meridianSpace g := fun i => by simp [realVec, hv i]
  have hv₀' : realVec v ≠ 0 := fun e => hv₀ (funext fun i => by
    simpa [realVec] using congrFun e i)
  have hg : graphDefect (meyerSymplecticForm (Fin g)) (meridianSpace g) (realEquiv g a) =
      -(SignType.sign (s : ℝ) : ℤ) :=
    graphDefect_transvection Matrix.meyerSymplecticForm_isAlt
      Matrix.meyerSymplecticForm_nondegenerate isLagrangianB_meridianSpace hv₀' hv'
      h.realEquiv_apply
  rw [vertexFun, h.shiftCorrection_eq, hg]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hs with rfl | rfl
  · simp
    ring
  · simp
    ring

end IsClassTwist

/-- The class of a circle pairs to `-1` with the shift. -/
theorem omega_fieldShift_single (i : Fin g) :
    omega (fieldShift g) (Pi.single (.inl i) 1) = -1 := by
  simp [fieldShift]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

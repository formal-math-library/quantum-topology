/-
The trace on `SL(2, ℂ)` as an invariant function, with the trace form.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Goldman.CupPairing
import Canon.Lemmas.Links3.Goldman.SpecialLinear
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The trace on the special linear group

The real part of the trace is an invariant function on the real Lie group `SL(2, ℂ)`, and the real
part of the trace of a product is an orthogonal structure.  Both belong to the standard embedding in
the real matrices with four rows.  So a cup product of cocycles is a real part of a sum of traces.

## Main definitions

* `Published3.SpecialLinear.traceForm`: the orthogonal structure `2 Re tr (X Y)`.
* `Published3.SpecialLinear.realTrace`: the invariant function `2 Re tr A`.

## Main results

* `Published3.SpecialLinear.equivariantDifferential_realTrace`: the differential `2 Re tr (A X)`.
* `Published3.SpecialLinear.cocycle_iff`: the cocycles.
* `Published3.SpecialLinear.cupPairing_traceForm`: the cup product of two cochains.
-/

open Matrix
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Published3.SpecialLinear

attribute [local instance] chartedSpace lieGroup

/-- Twice the real part of the trace, as a linear functional. -/
def traceL : M₂ →L[ℝ] ℝ :=
  (2 : ℝ) • LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ traceLinearMap (Fin 2) ℝ ℂ)

/-- The form `2 Re tr (X Y)` on the matrices of trace zero is nondegenerate. -/
theorem eq_zero_of_trace_mul {X : Traceless} (hX : ∀ Y : Traceless, traceL (X.1 * Y.1) = 0) :
    X = 0 := by
  have hY : X.1ᴴ ∈ Traceless := by
    rw [LinearMap.mem_ker, traceLinearMap_apply, trace_conjTranspose]
    exact (congrArg star X.2).trans (star_zero ℂ)
  have h1 : star (X.1 * X.1ᴴ).trace = (X.1 * X.1ᴴ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : 2 * (X.1 * X.1ᴴ).trace.re = 0 := hX ⟨_, hY⟩
  exact Subtype.ext (trace_mul_conjTranspose_self_eq_zero_iff.1
    (Complex.ext (by simpa using h2) (Complex.conj_eq_iff_im.1 h1)))

/-- The orthogonal structure `(X, Y) ↦ 2 Re tr (X Y)`. -/
def traceForm : LieGroup.OrthogonalStructure 𝓘(ℝ, Traceless) SL(2, ℂ) where
  form := (realTraceForm (n := Fin 2)).compl₁₂ Traceless.subtype Traceless.subtype
  nondegenerate := ⟨fun _ hX => eq_zero_of_trace_mul hX, fun X hX => eq_zero_of_trace_mul fun Y =>
    (congrArg (2 * Complex.re ·) (trace_mul_comm X.1 Y.1)).trans (hX Y)⟩
  isSymm := ⟨fun X Y => congrArg (2 * Complex.re ·) (trace_mul_comm X.1 Y.1)⟩
  adjoint_invariant A X Y := by
    have h : A⁻¹.1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have h1 (X : Traceless) : (@id Traceless (LieGroup.adjointRep 𝓘(ℝ, Traceless) A X)).1 =
      A.1 * X.1 * A⁻¹.1 := adRepresentation_apply A X
    refine (congrArg traceL (congrArg₂ (· * ·) (h1 X) (h1 Y))).trans ?_
    show 2 * (A.1 * X.1 * A⁻¹.1 * (A.1 * Y.1 * A⁻¹.1)).trace.re = 2 * (X.1 * Y.1).trace.re
    rw [show A.1 * X.1 * A⁻¹.1 * (A.1 * Y.1 * A⁻¹.1) = A.1 * (X.1 * Y.1) * A⁻¹.1 by
      rw [mul_assoc, ← mul_assoc A⁻¹.1, ← mul_assoc A⁻¹.1, h, one_mul, mul_assoc, mul_assoc,
        mul_assoc], trace_mul_comm, ← mul_assoc, h, one_mul]

/-- The invariant function `A ↦ 2 Re tr A`. -/
def realTrace : LieGroup.InvariantFunction 𝓘(ℝ, Traceless) SL(2, ℂ) where
  toFun A := traceL A.1
  contMDiff_toFun := (traceL.contDiff.contMDiff.comp contMDiff_coe).of_le (by simp)
  apply_conj P A := by
    have h : P⁻¹.1 * P.1 = 1 := congrArg Subtype.val (inv_mul_cancel P)
    show 2 * (P.1 * A.1 * P⁻¹.1).trace.re = 2 * A.1.trace.re
    rw [trace_mul_comm, ← mul_assoc, h, one_mul]

/-- The differential of the trace: `X ↦ 2 Re tr (A X)`. -/
theorem equivariantDifferential_realTrace (A : SL(2, ℂ)) (X : Traceless) :
    realTrace.equivariantDifferential A X = 2 * (A.1 * X.1).trace.re := by
  have h : HasMFDerivAt 𝓘(ℝ, M₂) 𝓘(ℝ, ℝ)
      (traceL.comp (ContinuousLinearMap.mul ℝ _ A.1)) (1 : SL(2, ℂ)).1
        (traceL.comp (ContinuousLinearMap.mul ℝ _ A.1)) :=
    (ContinuousLinearMap.hasFDerivAt _).hasMFDerivAt
  exact DFunLike.congr_fun (h.comp (1 : SL(2, ℂ)) hasMFDerivAt_coe_one).mfderiv X

/-- The matrix of an element of the Lie algebra. -/
def toMatrix : GroupLieAlgebra 𝓘(ℝ, Traceless) SL(2, ℂ) →ₗ[ℝ] M₂ :=
  Traceless.subtype

/-- A matrix of trace zero as an element of the Lie algebra. -/
def ofSl (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : GroupLieAlgebra 𝓘(ℝ, Traceless) SL(2, ℂ) :=
  (⟨X.1, X.2⟩ : Traceless)

theorem toMatrix_ofSl (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : toMatrix (ofSl X) = X.1 :=
  rfl

variable {π : Type*} [Group π] {φ : π →* SL(2, ℂ)}

/-- The cocycles with values in the Lie algebra are those for the conjugation of matrices. -/
theorem cocycle_iff {v : π → GroupLieAlgebra 𝓘(ℝ, Traceless) SL(2, ℂ)} :
    (∀ x y, v (x * y) = v x + LieGroup.adRepresentation 𝓘(ℝ, Traceless) SL(2, ℂ) (φ x) (v y)) ↔
      ∀ x y, toMatrix (v (x * y)) =
        toMatrix (v x) + (φ x).1 * toMatrix (v y) * (φ x)⁻¹.1 :=
  forall₂_congr fun x y => (Subtype.ext_iff (p := (· ∈ Traceless))).trans
    (Eq.congr_right (congrArg (toMatrix (v x) + ·) (adRepresentation_apply (φ x) (v y))))

/-- The cup product of two cochains, paired by the trace form. -/
theorem cupPairing_traceForm (c : π × π →₀ ℤ)
    (u v : π → GroupLieAlgebra 𝓘(ℝ, Traceless) SL(2, ℂ)) :
    Goldman.cupPairing 𝓘(ℝ, Traceless) traceForm.form φ c u v =
      2 * (Finsupp.linearCombination ℤ (fun xy => (toMatrix (u xy.1) *
        ((φ xy.1).1 * toMatrix (v xy.2) * (φ xy.1)⁻¹.1)).trace) c).re := by
  have h (f : π × π → ℂ) : 2 * (Finsupp.linearCombination ℤ f c).re =
      Finsupp.linearCombination ℤ (fun xy => 2 * (f xy).re) c := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
  rw [h]
  exact Finset.sum_congr rfl fun xy _ => congrArg (fun X => c xy • traceL (toMatrix (u xy.1) * X))
    (adRepresentation_apply (φ xy.1) (v xy.2))

end Published3.SpecialLinear

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CrossingTwist
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandValues

/-!
# The closures of the crossings of two strands and the determinant of the dual tautological bundle

The closures of the crossings of two strands are members of one family: the Koszul complex of the
difference of the eigenvalues of `X`, times a power of the determinant of the dual `ℬ` of the
tautological bundle.

## Main results

* `FurtherTheory.TwoStrands.nonempty_eigenvalueComplex_succ`: the next member of the family.
* `FurtherTheory.TwoStrands.nonempty_closureFunctor_positiveCrossing`,
  `FurtherTheory.TwoStrands.nonempty_closureFunctor_negativeCrossing`: the crossings.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions vecEntry matrixPart)
open FurtherTheory.CrossingTwist

namespace FurtherTheory.TwoStrands

/-- The square of the last coordinate of the vector.  It has no zeros on the stable triples. -/
def volume : functions 2 :=
  vecEntry (1 : Fin 2) ^ 2

theorem weightCharacter_succ (a b k : ℤ) (h : EquivGroup Unit 2 1) (g : functions 2) :
    (weightCharacter a b (k + 1) h : ℂ) • functionRep 2 h (volume * g) =
      ((h.2.2.1 : ℂ) ^ 2 * (matrixPart h).val.det)⁻¹ •
        (volume * (weightCharacter a b k h : ℂ) • functionRep 2 h g) :=
  Subtype.ext (funext fun p => by
    have hv : (h⁻¹ • p).v 1 = ((h.2.2.1 * MatrixFactorization.borelEntry 1 (h.2.1 0))⁻¹ : ℂˣ) *
        p.v 1 := by
      rw [v_smul_last]
      congr 2
      simp [mul_comm]
    have hdet : (matrixPart h).val.det = (MatrixFactorization.borelEntry 0 (h.2.1 0) *
        MatrixFactorization.borelEntry 1 (h.2.1 0) : ℂˣ) := by
      have h0 : (matrixPart h).val 1 0 = 0 := FreeTriple.blockTriangular_matrixPart h (by decide)
      rw [Matrix.det_fin_two, h0, mul_zero, sub_zero]
      rfl
    show (weightCharacter a b (k + 1) h : ℂ) * ((h⁻¹ • p).v 1 ^ 2 * g.1 (h⁻¹ • p)) =
      ((h.2.2.1 : ℂ) ^ 2 * (matrixPart h).val.det)⁻¹ *
        (p.v 1 ^ 2 * ((weightCharacter a b k h : ℂ) * g.1 (h⁻¹ • p)))
    have hl := h.2.2.1.ne_zero
    have hb := (MatrixFactorization.borelEntry 0 (h.2.1 0)).ne_zero
    have hb' := (MatrixFactorization.borelEntry 1 (h.2.1 0)).ne_zero
    have e : (weightCharacter a b (k + 1) h : ℂ) = weightCharacter a b k h *
        ((MatrixFactorization.borelEntry 1 (h.2.1 0) : ℂ) *
          (MatrixFactorization.borelEntry 0 (h.2.1 0) : ℂ)⁻¹) := by
      rw [weightCharacter_apply, weightCharacter_apply, zpow_add_one, ← mul_assoc, Units.val_mul]
      congr 1
    rw [hv, hdet, e]
    push_cast
    field_simp)

/-- **The product with the determinant** of the dual `ℬ` of the tautological bundle is the next
member of the family. -/
theorem nonempty_eigenvalueComplex_succ (k : ℤ) :
    Nonempty ((stableQuasiIsos 2).Q.obj ((eigenvalueComplex k).tensorExteriorDual 2) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueComplex (k + 1))) := by
  let M : functions 2 × functions 2 →ₗ[functions 2] functions 2 × functions 2 :=
    LinearMap.lsmul (functions 2) (functions 2 × functions 2) volume
  let s : (eigenvalueComplex k).carrier →ₗ[functions 2] (eigenvalueComplex (k + 1)).carrier := M
  let s' : (eigenvalueComplex (k + 1)).carrier →ₗ[functions 2] (eigenvalueComplex k).carrier :=
    (LinearMap.id : functions 2 × functions 2 →ₗ[functions 2] functions 2 × functions 2)
  have hs : ∀ h m, (eigenvalueComplex (k + 1)).rep h (s m) =
      ((h.2.2.1 : ℂ) ^ 2 * (matrixPart h).val.det)⁻¹ • s ((eigenvalueComplex k).rep h m) :=
    fun h m => Prod.ext (weightCharacter_succ _ _ k h m.1) (weightCharacter_succ _ _ k h m.2)
  have hsign : ∀ m, s ((eigenvalueComplex k).sign m) = (eigenvalueComplex (k + 1)).sign (s m) :=
    fun m => Prod.ext rfl (smul_neg volume m.2)
  have hd : ∀ m, s ((eigenvalueComplex k).differential m) =
      (eigenvalueComplex (k + 1)).differential (s m) :=
    fun m => Prod.ext (mul_left_comm volume eigenvalueDifference m.2) (mul_zero volume)
  exact nonempty_line_iso (exteriorDualRep 2 2) (isRationalRep_exteriorDualRep 2) (topValue 2)
    topValue_volumeForm topValue_smul_volumeForm s _ topValue_exteriorDualRep hs hsign hd
    (c := volume) (fun p hp => by
      rw [volume, map_pow]
      exact pow_ne_zero 2 (v_last_ne_zero hp)) s' (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- The closure of the positive crossing is the Koszul complex. -/
theorem nonempty_closureFunctor_positiveCrossing : Nonempty ((closureFunctor 2).obj
    ((CategoryTheory.Quotient.functor _).obj (positiveCrossingFactorization (n := 2) 0)) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueComplex 0)) :=
  (closureFunctor_obj _).elim fun i => nonempty_closure_positiveCrossing.map (i ≪≫ ·)

/-- The closure of the negative crossing is its product with the determinant. -/
theorem nonempty_closureFunctor_negativeCrossing : Nonempty ((closureFunctor 2).obj
    ((CategoryTheory.Quotient.functor _).obj (negativeCrossingFactorization (n := 2) 0)) ≅
      (stableQuasiIsos 2).Q.obj ((eigenvalueComplex 0).tensorExteriorDual 2)) :=
  (closureFunctor_obj _).elim fun i => nonempty_closure_negativeCrossing.map fun j =>
    i ≪≫ j ≪≫ (nonempty_eigenvalueComplex_succ 0).some.symm

end FurtherTheory.TwoStrands

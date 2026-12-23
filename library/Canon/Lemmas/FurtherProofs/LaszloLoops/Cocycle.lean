/-
The scalar by which automorphisms over loops of matrices miss the conjugation.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.LoopOperator

/-!
# The cocycle of the loop group on the affine Lie algebra

An automorphism of a module over a matrix `B` of Laurent series carries the action of a traceless
matrix `X` to that of `B X B⁻¹` plus the level times the residue of `tr (B⁻¹ dB X)`.

## Main definitions

* `LaszloLoops.conjugationResidue`: the residue of `tr (B⁻¹ dB X)`.

## Main results

* `LaszloLoops.IsLoopOperator.apply_eq`: the exact formula.
-/

noncomputable section

open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

variable {N : ℕ}

/-- The derivative of a product. -/
theorem eulerMatrix_mul (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    eulerMatrix (X * Y) = eulerMatrix X * Y + X * eulerMatrix Y := by
  ext1 i j
  simp only [eulerMatrix, LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.add_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine ((LaurentSeries.eulerDerivation ℂ).leibniz _ _).trans ?_
  rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm (Y l j)]
  rfl

/-- The residue of `tr (B⁻¹ dB X)`. -/
def conjugationResidue (B : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ))
    (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) : ℂ :=
  ((B⁻¹).1 * eulerMatrix B.1 * X).trace.coeff 0

/-- The residue form of two conjugates. -/
theorem residueForm_conj (B : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ))
    (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    residueForm (B.1 * X * (B⁻¹).1) (B.1 * Y * (B⁻¹).1) =
      residueForm X Y + conjugationResidue B (X * Y - Y * X) := by
  set P := B.1
  set Q := (B⁻¹).1
  have hPQ : P * Q = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hQP : Q * P = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h1 : eulerMatrix (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) = 0 := by
    have h := eulerMatrix_mul (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) 1
    simpa using h
  have hQ : eulerMatrix Q * P = -(Q * eulerMatrix P) := by
    have h := eulerMatrix_mul Q P
    rw [hQP, h1] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have key : (eulerMatrix (P * X * Q) * (P * Y * Q)).trace =
      (eulerMatrix X * Y).trace + (Q * eulerMatrix P * (X * Y - Y * X)).trace := by
    have e : eulerMatrix (P * X * Q) * (P * Y * Q) =
        (eulerMatrix P * X + P * eulerMatrix X) * Y * Q -
          P * (X * (Q * eulerMatrix P) * Y) * Q := by
      rw [eulerMatrix_mul, eulerMatrix_mul, add_mul,
        show (eulerMatrix P * X + P * eulerMatrix X) * Q * (P * Y * Q) =
          (eulerMatrix P * X + P * eulerMatrix X) * (Q * P) * Y * Q by simp only [mul_assoc], hQP,
        show P * X * eulerMatrix Q * (P * Y * Q) = P * (X * (eulerMatrix Q * P) * Y) * Q by
          simp only [mul_assoc], hQ, mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.neg_mul, sub_eq_add_neg]
    rw [e, Matrix.trace_sub, Matrix.trace_mul_comm _ Q, Matrix.trace_mul_comm _ Q, ← mul_assoc Q P,
      hQP, one_mul, mul_sub, Matrix.trace_sub, add_mul, mul_add, Matrix.trace_add,
      show Q * (P * eulerMatrix X * Y) = Q * P * (eulerMatrix X * Y) by simp only [mul_assoc], hQP,
      one_mul, mul_assoc X, Matrix.trace_mul_comm X]
    simp only [mul_assoc]
    ring
  rw [residueForm, key, HahnSeries.coeff_add]
  rfl

variable [NeZero N]

/-- The commutators with traceless matrices add up to all traceless matrices. -/
theorem mem_of_commutator_mem {S : AddSubmonoid (Matrix (Fin N) (Fin N) (LaurentSeries ℂ))}
    (h : ∀ X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), Y.trace = 0 → X * Y - Y * X ∈ S)
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hX : X.trace = 0) : X ∈ S := by
  have hoff : ∀ (i j : Fin N) (f : LaurentSeries ℂ), i ≠ j → Matrix.single i j f ∈ S := by
    intro i j f hij
    have := h (Matrix.single i i f) (Matrix.single i j 1) (by rw [trace_single, if_neg hij])
    rwa [Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_of_ne (h := hij.symm),
      sub_zero] at this
  have hdiag : ∀ (i : Fin N) (f : LaurentSeries ℂ),
      Matrix.single i i f - Matrix.single 0 0 f ∈ S := by
    intro i f
    rcases eq_or_ne i 0 with rfl | hi
    · rw [sub_self]; exact zero_mem _
    have := h (Matrix.single i 0 f) (Matrix.single 0 i 1) (by rw [trace_single, if_neg hi.symm])
    rwa [Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_same, one_mul] at this
  have hsum : X = ∑ i, ∑ j, (if i = j then Matrix.single i i (X i i) - Matrix.single 0 0 (X i i)
      else Matrix.single i j (X i j)) := by
    have h0 : ∑ i, Matrix.single (0 : Fin N) (0 : Fin N) (X i i) = 0 := by
      rw [← Matrix.single_zero (0 : Fin N) (0 : Fin N), ← hX, Matrix.trace]
      exact (map_sum (Matrix.singleLinearMap ℂ (0 : Fin N) (0 : Fin N)) (fun i => X i i)
        Finset.univ).symm
    conv_lhs => rw [Matrix.matrix_eq_sum_single X, ← sub_zero (∑ i, ∑ j, Matrix.single i j (X i j)),
      ← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, add_sub_right_comm]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
    rw [if_neg (Finset.ne_of_mem_erase hj).symm]
  rw [hsum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  split_ifs with hij
  · exact hdiag i _
  · exact hoff i j _ hij

variable {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ρ : LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) ℓ M}

/-- **The loop group on the affine Lie algebra**: an automorphism over `B` carries the action of a
traceless matrix `X` to that of `B X B⁻¹` plus the level times the residue of `tr (B⁻¹ dB X)`. -/
theorem IsLoopOperator.apply_eq {B : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    {T : M ≃ₗ[ℂ] M} (hT : IsLoopOperator ρ B T)
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hX : X.trace = 0) (u : M) :
    T (matrixAction ρ X u) =
      matrixAction ρ (B.1 * X * (B⁻¹).1) (T u) + (ℓ * conjugationResidue B X) • T u := by
  let S : AddSubmonoid (Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :=
    { carrier := {X | ∀ u, T (matrixAction ρ X u) =
        matrixAction ρ (B.1 * X * (B⁻¹).1) (T u) + (ℓ * conjugationResidue B X) • T u}
      add_mem' := fun {X Y} hX hY u => by
        rw [map_add, LinearMap.add_apply, map_add, hX u, hY u, mul_add, add_mul, map_add,
          LinearMap.add_apply, conjugationResidue, conjugationResidue, conjugationResidue,
          mul_add (_ * _), Matrix.trace_add, HahnSeries.coeff_add, mul_add, add_smul]
        abel
      zero_mem' := fun u => by simp [conjugationResidue] }
  refine mem_of_commutator_mem (S := S) (fun X Y hY u => ?_) hX u
  obtain ⟨a, ha⟩ := hT X
  obtain ⟨b, hb⟩ := hT Y
  have htr : ∀ Z : Matrix (Fin N) (Fin N) (LaurentSeries ℂ),
      (B.1 * Z * (B⁻¹).1).trace = Z.trace := by
    intro Z
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  have hconj : B.1 * X * (B⁻¹).1 * (B.1 * Y * (B⁻¹).1) - B.1 * Y * (B⁻¹).1 * (B.1 * X * (B⁻¹).1) =
      B.1 * (X * Y - Y * X) * (B⁻¹).1 := by
    have e : (B⁻¹).1 * B.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [show B.1 * X * (B⁻¹).1 * (B.1 * Y * (B⁻¹).1) = B.1 * (X * ((B⁻¹).1 * B.1) * Y) * (B⁻¹).1 by
        simp only [mul_assoc],
      show B.1 * Y * (B⁻¹).1 * (B.1 * X * (B⁻¹).1) = B.1 * (Y * ((B⁻¹).1 * B.1) * X) * (B⁻¹).1 by
        simp only [mul_assoc], e, mul_one, mul_one, mul_sub, sub_mul]
  have h1 := LinearMap.congr_fun (matrixAction_commutator ρ X Y) u
  have h2 := LinearMap.congr_fun
    (matrixAction_commutator ρ (B.1 * X * (B⁻¹).1) (B.1 * Y * (B⁻¹).1)) (T u)
  rw [hconj, htr, htr, residueForm_conj] at h2
  rw [hY, map_zero, mul_zero, sub_zero] at h1 h2
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at h1 h2
  rw [← sub_eq_iff_eq_add] at h1 h2
  change T (matrixAction ρ (X * Y - Y * X) u) = _
  rw [← h1, ← h2, map_sub, map_sub, map_smul, ha, hb, hb, ha, map_add, map_add, map_smul, map_smul]
  module

end LaszloLoops

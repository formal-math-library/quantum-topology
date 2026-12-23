import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.Signature
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.HandleTwist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.TorusSignature

/-!
# The twist of a torus

In genus one the stabiliser of the commutator `[a, b]` maps to `SL(2, ℤ)`, where Meyer's
signature is the coboundary of `TorusSignature.core`.  The twists along `a` and along `b` satisfy
the braid and chain relations, so a function with coboundary `ω(k α⁻¹, k β) + 3 τ` that vanishes
on the conjugation by the commutator is `-3` at the first twist.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.torusTwist`,
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.torusDualTwist`: the twists.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.torusMatrix`: the map to `SL(2, ℤ)`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.apply_torusTwist`: the value `-3`.
-/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.TorusSignature Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped MatrixGroups

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

/-- The images under the twist along `a` and its inverse. -/
def twistImages (e : Bool) : Fin 1 ⊕ Fin 1 → FreeGroup (Fin 1 ⊕ Fin 1) :=
  Sum.elim (fun _ => FreeGroup.of (Sum.inl 0)) fun _ => FreeGroup.mk [((Sum.inr 0), true), ((Sum.inl 0), e)]

/-- The images under the twist along `b` and its inverse. -/
def dualTwistImages (e : Bool) : Fin 1 ⊕ Fin 1 → FreeGroup (Fin 1 ⊕ Fin 1) :=
  Sum.elim (fun _ => FreeGroup.mk [((Sum.inl 0), true), ((Sum.inr 0), e)]) fun _ => FreeGroup.of (Sum.inr 0)

/-- The twist along `a`. -/
def torusTwistAut : Aut 1 :=
  Surface.Johnson.autOfImages (twistImages false) (twistImages true)
    (by rintro (i | i) <;> fin_cases i <;> decide +kernel)
    (by rintro (i | i) <;> fin_cases i <;> decide +kernel)

/-- The twist along `b`. -/
def torusDualTwistAut : Aut 1 :=
  Surface.Johnson.autOfImages (dualTwistImages true) (dualTwistImages false)
    (by rintro (i | i) <;> fin_cases i <;> decide +kernel)
    (by rintro (i | i) <;> fin_cases i <;> decide +kernel)

/-- The twist along `a` fixes the commutator. -/
theorem torusTwistAut_mem : torusTwistAut ∈ wordStabilizer 1 := by
  change FreeGroup.lift (twistImages false) (Surface.surfaceRelator 1) = Surface.surfaceRelator 1
  decide +kernel

/-- The twist along `b` fixes the commutator. -/
theorem torusDualTwistAut_mem : torusDualTwistAut ∈ wordStabilizer 1 := by
  change FreeGroup.lift (dualTwistImages true) (Surface.surfaceRelator 1) = Surface.surfaceRelator 1
  decide +kernel

/-- **The twist along `a`**, which sends `b` to `b a⁻¹`. -/
def torusTwist : wordStabilizer 1 := ⟨torusTwistAut, torusTwistAut_mem⟩

/-- **The twist along `b`**, which sends `a` to `a b`. -/
def torusDualTwist : wordStabilizer 1 := ⟨torusDualTwistAut, torusDualTwistAut_mem⟩

/-- The two twists braid. -/
theorem torusTwist_braid :
    torusTwist * torusDualTwist * torusTwist = torusDualTwist * torusTwist * torusDualTwist := by
  refine Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (FreeGroup.ext_hom
    ((torusTwistAut * torusDualTwistAut * torusTwistAut).toMonoidHom)
    ((torusDualTwistAut * torusTwistAut * torusDualTwistAut).toMonoidHom) fun a => ?_) x)
  change FreeGroup.lift (twistImages false) (FreeGroup.lift (dualTwistImages true)
      (FreeGroup.lift (twistImages false) (FreeGroup.of a))) =
    FreeGroup.lift (dualTwistImages true) (FreeGroup.lift (twistImages false)
      (FreeGroup.lift (dualTwistImages true) (FreeGroup.of a)))
  rcases a with i | i <;> fin_cases i <;> decide +kernel

/-- The chain relation. -/
theorem torusTwist_chain : (torusTwist * torusDualTwist) ^ 6 = relatorConj 1 := by
  refine Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (FreeGroup.ext_hom
    (((torusTwistAut * torusDualTwistAut) ^ 6).toMonoidHom)
    ((MulAut.conj (Surface.surfaceRelator 1)).toMonoidHom) fun a => ?_) x)
  let f : FreeGroup (Fin 1 ⊕ Fin 1) → FreeGroup (Fin 1 ⊕ Fin 1) := fun w =>
    FreeGroup.lift (twistImages false) (FreeGroup.lift (dualTwistImages true) w)
  change f (f (f (f (f (f (FreeGroup.of a)))))) =
    Surface.surfaceRelator 1 * FreeGroup.of a * (Surface.surfaceRelator 1)⁻¹
  rcases a with i | i <;> fin_cases i <;> decide +kernel

/-- The crossed vector of the twist along `a`. -/
theorem crossed_torusTwist : crossed (torusTwist : Aut 1) =
    Sum.elim (fun _ => 1) fun _ => 0 := by
  funext p
  rcases p with i | i <;> fin_cases i <;>
    simp [crossed, dualVec, torusTwist, torusTwistAut, MulAut.inv_def,
      Surface.Johnson.autOfImages, twistImages, formFun, quadraticLift, extensionLift] 

/-- The crossed vector of the twist along `b`. -/
theorem crossed_torusDualTwist : crossed (torusDualTwist : Aut 1) =
    Sum.elim (fun _ => 0) fun _ => -1 := by
  funext p
  rcases p with i | i <;> fin_cases i <;>
    simp [crossed, dualVec, torusDualTwist, torusDualTwistAut, MulAut.inv_def,
      Surface.Johnson.autOfImages, dualTwistImages, formFun, quadraticLift, extensionLift]

/-- The action of the twist along `a`. -/
theorem classMatrix_torusTwist (v : Vec 1) : classMatrix (torusTwist : Aut 1) *ᵥ v =
    Sum.elim (fun _ => v (Sum.inl 0) - v (Sum.inr 0)) fun _ => v (Sum.inr 0) := by
  funext p
  rcases p with i | i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, classMatrix, torusTwist, torusTwistAut,
      Surface.Johnson.autOfImages, twistImages, cl, freeClass, Fintype.sum_sum_type]
  ring

/-- The action of the twist along `b`. -/
theorem classMatrix_torusDualTwist (v : Vec 1) : classMatrix (torusDualTwist : Aut 1) *ᵥ v =
    Sum.elim (fun _ => v (Sum.inl 0)) fun _ => v (Sum.inl 0) + v (Sum.inr 0) := by
  funext p
  rcases p with i | i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, classMatrix, torusDualTwist, torusDualTwistAut,
      Surface.Johnson.autOfImages, dualTwistImages, cl, freeClass, Fintype.sum_sum_type]

/-- The matrix of the action in the order `a`, `b` has determinant one. -/
theorem det_classMatrix_one (α : wordStabilizer 1) :
    ((classMatrix (α : Aut 1)).submatrix (finSumFinEquiv (m := 1) (n := 1)).symm
      (finSumFinEquiv (m := 1) (n := 1)).symm :
      Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  have h := omega_mulVec α (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1)
  simp only [omega_apply, Fin.sum_univ_one, Matrix.mulVec_single, Pi.single_apply] at h
  rw [Matrix.det_fin_two]
  simpa [finSumFinEquiv, Fin.addCases, mul_comm] using h

/-- The map to `SL(2, ℤ)`. -/
def torusMatrix : wordStabilizer 1 →* SL(2, ℤ) where
  toFun α := ⟨_, det_classMatrix_one α⟩
  map_one' := Subtype.ext (by simp)
  map_mul' α β := Subtype.ext (by
    show (classMatrix ((α * β : wordStabilizer 1) : Aut 1)).submatrix _ _ = _ * _
    rw [Subgroup.coe_mul, classMatrix_mul, Matrix.submatrix_mul_equiv])

/-- The entries of the matrix. -/
theorem coe_torusMatrix (α : wordStabilizer 1) :
    ((torusMatrix α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![classMatrix (α : Aut 1) (.inl 0) (.inl 0), classMatrix (α : Aut 1) (.inl 0) (.inr 0);
        classMatrix (α : Aut 1) (.inr 0) (.inl 0), classMatrix (α : Aut 1) (.inr 0) (.inr 0)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The real action is that of the matrix. -/
theorem vecEquiv_torusMatrix (α : wordStabilizer 1) :
    vecEquiv (realMatrix (torusMatrix α)) = realEquiv 1 α := by
  refine LinearEquiv.ext fun x => ?_
  rw [vecEquiv_realMatrix_apply]
  funext p
  rcases p with i | i <;> fin_cases i <;>
    simp [coe_torusMatrix, realEquiv, coe_realHom, Matrix.linearEquivHom_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type]

/-- Meyer's signature of two elements is that of their matrices. -/
theorem sigma_eq_signature (α β : wordStabilizer 1) :
    sigma α β = signature (torusMatrix α) (torusMatrix β) := by
  rw [sigma, signature, vecEquiv_torusMatrix, vecEquiv_torusMatrix]

variable {d : wordStabilizer 1 → ℚ}

/-- The difference with the function of the matrices has the cocycle of `k` as coboundary. -/
theorem apply_sub_core_mul (hd : IsCoreFun 3 d) (α β : wordStabilizer 1) :
    d (α * β) - core (torusMatrix (α * β)) = (d α - core (torusMatrix α)) +
      (d β - core (torusMatrix β)) +
        (omega (crossed (α : Aut 1)) (classMatrix (α : Aut 1) *ᵥ crossed (β : Aut 1)) : ℤ) := by
  have h1 := hd α β
  have h2 := core_coboundary (torusMatrix α) (torusMatrix β)
  rw [← sigma_eq_signature, ← map_mul] at h2
  rw [pairCocycle_eq, crossed_mul, map_add, omega_self, zero_add] at h1
  push_cast at h1
  linear_combination -h1 + h2

/-- The matrix of the twist along `a`. -/
theorem torusMatrix_torusTwist : torusMatrix torusTwist = ModularGroup.T⁻¹ := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_torusMatrix, classMatrix, torusTwist, torusTwistAut, Surface.Johnson.autOfImages,
      twistImages, cl, freeClass]

/-- The value of the function of the matrices at the inverse shear. -/
theorem core_T_inv : core ModularGroup.T⁻¹ = -2 := by
  norm_num [core, Matrix.SpecialLinearGroup.rademacherPhi, ModularGroup.coe_T_inv]

/-- **The value at the twist along `a`.** -/
theorem apply_torusTwist (hd : IsCoreFun 3 d) (h0 : d (relatorConj 1) = 0) :
    d torusTwist = -3 := by
  set p : wordStabilizer 1 → ℚ := fun α => d α - core (torusMatrix α) with hp
  have hm : ∀ α β : wordStabilizer 1, p (α * β) = p α + p β +
      (omega (crossed (α : Aut 1)) (classMatrix (α : Aut 1) *ᵥ crossed (β : Aut 1)) : ℤ) :=
    apply_sub_core_mul hd
  have e := congrArg p torusTwist_braid
  rw [hm, hm, hm, hm, crossed_mul, crossed_mul] at e
  simp only [Subgroup.coe_mul, classMatrix_mul, ← Matrix.mulVec_mulVec,
    crossed_torusTwist, crossed_torusDualTwist, classMatrix_torusTwist,
    classMatrix_torusDualTwist] at e
  norm_num [omega_apply, Pi.single_apply] at e
  have hP : crossed ((torusTwist * torusDualTwist : wordStabilizer 1) : Aut 1) =
      Sum.elim (fun _ => 2) fun _ => -1 := by
    rw [crossed_mul, crossed_torusTwist, crossed_torusDualTwist, classMatrix_torusTwist]
    funext q
    rcases q with i | i <;> fin_cases i <;> simp
  have hPc : ∀ v, classMatrix ((torusTwist * torusDualTwist : wordStabilizer 1) : Aut 1) *ᵥ v =
      Sum.elim (fun _ => -v (Sum.inr 0)) fun _ => v (Sum.inl 0) + v (Sum.inr 0) := fun v => by
    rw [Subgroup.coe_mul, classMatrix_mul, ← Matrix.mulVec_mulVec, classMatrix_torusDualTwist,
      classMatrix_torusTwist]
    funext q
    rcases q with i | i <;> fin_cases i <;> simp
  have c := congrArg p torusTwist_chain
  have hR : p (relatorConj 1) = 0 := by
    have hM : torusMatrix (relatorConj 1) = 1 := Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [coe_torusMatrix, classMatrix, relatorConj,
          cl_surfaceRelator])
    simp [hp, h0, hM, core_one]
  simp only [pow_succ', pow_zero, mul_one, hR, hm] at c
  simp only [crossed_mul, hP, hPc, crossed_torusTwist, crossed_torusDualTwist,
    classMatrix_torusTwist] at c
  norm_num [omega_apply, Pi.single_apply] at c
  have ha : d torusTwist = p torusTwist - 2 := by
    simp [hp, torusMatrix_torusTwist, core_T_inv]
  linarith

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

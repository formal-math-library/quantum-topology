import Canon.Lemmas.Links3.Proofs.Crystal.HighestWeightPart
import Canon.Lemmas.Links3.QuantumCrystal.Polarization
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Polarisation
import Canon.Published3.QuantumCrystal.Polarization

/-!
# The polarization and the weight spaces of a highest weight module

The proofs about crystal bases build the polarization of the highest weight module `V(λ)` on the
negative half of the quantum group, and write its weight space of weight `λ - ν` as the space of the
vectors `P v_λ` with `P` of degree `ν`.  Along the isomorphism with the official module these are
the official polarization and the official weight spaces.

## Main results

* `Published3.Links.Polarization.isPolarization_iff`: the polarization.
* `Published3.Links.Polarization.map_degreeSpace`: the weight spaces.
-/

noncomputable section

open QuantumGroup IntegrableModule

namespace Published3.Links.Polarization

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
  (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- **The weight spaces.**  The space of the vectors `P v_λ` with `P` of degree `ν` is the weight
space of weight `λ - ∑ ν_i α_i`. -/
theorem map_degreeSpace (ν : I →₀ ℕ) :
    (Canon.QuantumGroup.degreeSpace C.toOther (labels W lam) ν).map
        (HighestWeightLattice.ofOther W lam hlam).toLinearMap =
      weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (AddMonoidHom.eval (lam - ν.sum fun j k => k • W.root j)) := by
  have := W.free
  rw [weightSpace_eq_of_free]
  exact HighestWeightPart.map_map_weightSpace (labels W lam) ν

/-- The polarization of the proofs, on the official module. -/
def transported : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam) :=
  (Canon.QuantumGroup.polarisation C.toOther (labels W lam)).compl₁₂
    (HighestWeightLattice.ofOther W lam hlam).symm.toLinearMap
    (HighestWeightLattice.ofOther W lam hlam).symm.toLinearMap

/-- The values of the transported form. -/
theorem transported_ofOther
    (v w : Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam)) :
    transported W lam hlam (HighestWeightLattice.ofOther W lam hlam v)
        (HighestWeightLattice.ofOther W lam hlam w) =
      Canon.QuantumGroup.polarisation C.toOther (labels W lam) v w := by
  simp [transported]

/-- The adjoint `q_i E_i K_i` of `F_i` is `q_i⁻¹ K_i E_i`. -/
theorem adjointF_eq (D : Canon.CartanDatum I) (i : I) :
    Canon.QuantumGroup.adjointF D i = ((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹ •
      ((Canon.QuantumGroup.Ki i : Canon.QuantumGroup D.rootLattice Canon.qVar) *
        Canon.QuantumGroup.E i) := by
  have h : (RatFunc.X : RatFunc ℚ) ^ D.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [Canon.QuantumGroup.adjointF, Canon.QuantumGroup.Ki_mul_E, D.a_self, smul_smul]
  congr 1
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Canon.coe_qVar]
  field_simp

/-- The form of the proofs has the properties of the official one. -/
theorem isPolarization_transported :
    QuantumCrystal.IsPolarization W lam hlam (transported W lam hlam) := by
  refine ⟨fun x y => Canon.QuantumGroup.polarisation_comm _ _, ?_, fun i x y => ?_⟩
  · rw [← HighestWeightLattice.ofOther_vector, transported_ofOther,
      Canon.QuantumGroup.polarisation_highestWeightVector]
  · obtain ⟨v, rfl⟩ := (HighestWeightLattice.ofOther W lam hlam).surjective x
    obtain ⟨w, rfl⟩ := (HighestWeightLattice.ofOther W lam hlam).surjective y
    have hF : Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i •
        HighestWeightLattice.ofOther W lam hlam v = HighestWeightLattice.ofOther W lam hlam
          ((Canon.QuantumGroup.F i : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) :=
      (F_smul W lam hlam i _).trans (RootForm.ofOther_F_smul C (labels W lam) i v).symm
    have hE : RootForm.opG C (labels W lam) i (HighestWeightLattice.ofOther W lam hlam w) =
        HighestWeightLattice.ofOther W lam hlam (Canon.QuantumGroup.adjointF C.toOther i • w) := by
      rw [adjointF_eq, smul_assoc, mul_smul, map_smul]
      refine (RootForm.opG_apply C (labels W lam) i _).trans
        (congrArg (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • ·) ?_)
      exact ((RootForm.ofOther_K_smul C (labels W lam) i _).trans
        (congrArg _ (RootForm.ofOther_E_smul C (labels W lam) i w))).symm
    rw [QuantumCrystal.smul_K_E_smul, hF]
    refine (transported_ofOther W lam hlam _ _).trans ?_
    rw [Canon.QuantumGroup.polarisation_F_smul]
    exact (transported_ofOther W lam hlam _ _).symm.trans (congrArg _ hE.symm)

/-- **The polarization** of `V(λ)` in the two forms. -/
theorem isPolarization_iff (B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)) :
    QuantumCrystal.IsPolarization W lam hlam B ↔
      ∀ v w, B (HighestWeightLattice.ofOther W lam hlam v)
          (HighestWeightLattice.ofOther W lam hlam w) =
        Canon.QuantumGroup.polarisation C.toOther (labels W lam) v w := by
  have h := isPolarization_transported W lam hlam
  constructor
  · intro hB v w
    rw [QuantumCrystal.eq_loopForm W lam hlam hB.symm hB.vector hB.adjoint,
      ← QuantumCrystal.eq_loopForm W lam hlam h.symm h.vector h.adjoint, transported_ofOther]
  · intro hB
    convert h
    refine LinearMap.ext₂ fun x y => ?_
    obtain ⟨v, rfl⟩ := (HighestWeightLattice.ofOther W lam hlam).surjective x
    obtain ⟨w, rfl⟩ := (HighestWeightLattice.ofOther W lam hlam).surjective y
    rw [hB, transported_ofOther]

end Published3.Links.Polarization

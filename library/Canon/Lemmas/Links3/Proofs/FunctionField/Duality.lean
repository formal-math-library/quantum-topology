import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.Links3.Proofs.FunctionField.Cohomology
import Canon.Lemmas.Links3.Proofs.FunctionField.RegularForms
import Canon.Lemmas.Links3.Proofs.FunctionField.Residue
import Canon.Published3.FunctionField.Duality

/-!
# Serre duality for a bundle on a curve

For a vector bundle on a curve over an algebraically closed field, the sections of the Serre dual,
their residue pairing with the adeles and the pairing of Serre duality are the same in the proofs
and in the official notions.

## Main results

* `dualForms_eq`: the sections of the Serre dual.
* `formPairing_eq`: the residue pairing.
* `dualityPairing_eq`: the pairing of Serre duality.
-/

open AlgebraicSet KaehlerDifferential

namespace Published3.Links.FunctionField

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsAlgClosed k] [CurveField.IsCurveField k K] {L : Place k K → Submodule k V}

variable (L) in
/-- **The sections of the Serre dual.** -/
theorem dualForms_eq : CurveField.dualForms L = Published3.FunctionField.dualForms L := by
  ext φ
  simp only [CurveField.mem_dualForms, RegularForms.regularForms_eq]
  exact (Submodule.mem_iInf (Published3.FunctionField.serreDual L)).symm

variable [IsScalarTower k K V] [CharZero k]

/-- **The residue pairing** of a map to the differentials with an adele. -/
theorem formPairing_eq (hL : CurveField.IsLatticeFamily L) (φ : V →ₗ[K] Ω[K⁄k])
    (r : CurveField.adeles L) :
    CurveField.formPairing hL φ r = Published3.FunctionField.formPairing φ r := by
  simp only [CurveField.formPairing_apply, placeResidue_eq]
  rfl

/-- **The pairing of Serre duality** of a section of the Serre dual with a class of adeles. -/
theorem dualityPairing_eq (hL : CurveField.IsLatticeFamily L) (φ : CurveField.dualForms L)
    (c : CurveField.H1 L) :
    CurveField.dualityPairing hL φ c =
      Published3.FunctionField.dualityPairing L ⟨φ, dualForms_eq L ▸ φ.2⟩ (h1Equiv L c) := by
  have h : Published3.FunctionField.trivialAdeles L ≤
      LinearMap.ker (Published3.FunctionField.adelePairing L) := fun r hr =>
    LinearMap.ext fun ψ => by
      rw [← submoduleOf_principalPart] at hr
      have hψ : ψ.1 ∈ CurveField.dualForms L := (dualForms_eq L).symm ▸ ψ.2
      exact (formPairing_eq hL ψ.1 r).symm.trans (CurveField.formPairing_eq_zero hL hψ hr)
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [CurveField.dualityPairing_mk, formPairing_eq, Published3.FunctionField.dualityPairing,
    dif_pos h]
  rfl

end Published3.Links.FunctionField

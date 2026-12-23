import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.ModelSigns
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Pentagon

/-!
# The cocycles of a pentagonator

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.cocycle_of_pentagonator`: the twist and the
  charge are cocycles if the associator of the charge has a pentagonator.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- Isomorphic lines are equal. -/
theorem FermionLines.eq_of_iso [Simple (𝟙_ M)] (F : FermionLines M) {a b : ZMod 2}
    (e : F.line a ≅ F.line b) : a = b := by
  by_contra h
  have h' : a + b = 1 := by
    obtain rfl | rfl := bit_cases a <;> obtain rfl | rfl := bit_cases b <;> simp_all
  exact F.isEmpty_iso.false ((F.mul h').symm ≪≫ whiskerRightIso e _ ≪≫
    F.mul (CharTwo.add_self_eq_zero b) ≪≫ F.unit.symm)

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

open StepDelooping in
/-- **A pentagonator makes the twist and the charge cocycles.** -/
theorem FermionDelooping.cocycle_of_pentagonator (P : LineCrossing F) (hc : c.elt ≠ 1)
    {x : AssociatorCochain c} (π : Bicategory.Pentagonator (tensorAssociator P x)) (p q r s : K) :
    x.twist p (q * r) + x.twist q r = x.twist (p * q) r + x.twist p q ∧
      x.charge p q r + x.charge p (q * r) s + x.charge q r s =
        x.charge (p * q) r s + x.charge p q (r * s) := by
  refine ⟨((associatorSigns_tensorAssociator P x).pentagon π hc p q r 1).2.2.2, ?_⟩
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  have e : (F.line (x.charge p q r) ⊗ 𝟙_ M) ⊗
      (F.line (x.charge p (q * r) s) ⊗ (𝟙_ M ⊗ F.line (x.charge q r s))) ≅
        F.line (x.charge (p * q) r s) ⊗ F.line (x.charge p q (r * s)) :=
    morIso (π.app ⟨p⟩ ⟨q⟩ ⟨r⟩ ⟨s⟩)
  exact F.eq_of_iso ((F.mul rfl).symm ≪≫ whiskerRightIso (F.mul rfl).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (λ_ _).symm) ≪≫ whiskerRightIso (ρ_ _).symm _ ≪≫ e ≪≫
      F.mul rfl)

end FurtherProofs.EmergentFermions

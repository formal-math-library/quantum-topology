import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Charge
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Involution
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Labelling
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.StepDuals
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Steps are closed under sums and duals

The objects of a given charge, as steps between the elements of a group with a central involution,
are closed under finite sums and retracts, and a dual of a step is a step back.  Monoidal
equivalences keep both properties.

## Main results

* `FurtherProofs.EmergentFermions.FermionLines.isAdditive_steps`,
  `FurtherProofs.EmergentFermions.FermionLines.hasDuals_steps`: the steps of a fermion.
* `FurtherProofs.EmergentFermions.StepRelation.isAdditive_map`,
  `FurtherProofs.EmergentFermions.StepRelation.hasDuals_map`: images of steps.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace FurtherProofs.EmergentFermions

section Steps

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] (F : FermionLines E)
  {K : Type w} [Group K] (c : CentralInvolution K)

/-- **Steps are closed under sums.** -/
theorem FermionLines.isAdditive_steps (hc : c.elt ≠ 1) : (F.steps c).IsAdditive where
  of_sum {k l X J _ Y} i r h hY := by
    by_cases he : ∃ e, l = c.shift e k
    · obtain ⟨e, rfl⟩ := he
      refine .inr ⟨e, .of_sum i r h fun j _ => ?_, rfl⟩
      obtain hj | ⟨e', hj, he⟩ := hY j
      · exact .of_isZero hj
      · exact CentralInvolution.shift_injective hc k he ▸ hj
    · refine .inl ((IsZero.iff_id_eq_zero X).2 (h.symm.trans (Finset.sum_eq_zero fun j _ => ?_)))
      exact ((hY j).resolve_right fun ⟨e, _, h⟩ => he ⟨e, h⟩).eq_zero_of_tgt (i j) ▸ zero_comp

omit [Linear ℂ E] [BraidedCategory E] [MonoidalLinear ℂ E] in
/-- A right dual of a zero object is zero. -/
theorem isZero_of_exactPairing {X Y : E} [ExactPairing X Y] (hX : IsZero X) : IsZero Y := by
  have h := ExactPairing.coevaluation_evaluation X Y
  rw [(isZero_tensor_left hX Y).eq_zero_of_tgt (η_ X Y), MonoidalPreadditive.whiskerLeft_zero,
    zero_comp] at h
  rw [IsZero.iff_id_eq_zero, ← (ρ_ Y).inv_hom_id, ← cancel_mono (λ_ Y).inv, Category.assoc, ← h,
    comp_zero, zero_comp]

/-- **Duals of steps are steps back.** -/
theorem FermionLines.hasDuals_steps : (F.steps c).HasDuals where
  isStep_dual := by
    rintro k l X Y _ (hX | ⟨e, hX, rfl⟩)
    · exact .inl (isZero_of_exactPairing hX)
    · exact .inr ⟨e, hX.of_exactPairing, by
        rw [c.shift_shift, CharTwo.add_self_eq_zero, c.shift_zero]⟩

end Steps

section Map

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {E' : Type u'} [Category.{v'} E']
  [MonoidalCategory E'] (Φ : E ⥤ E') [Φ.Monoidal] [Φ.IsEquivalence] {K : Type w} [Monoid K]
  (R : StepRelation E K)

/-- Equivalences keep closed steps. -/
theorem StepRelation.isAdditive_map [Preadditive E] [Preadditive E'] [Φ.Additive] [R.IsAdditive] :
    (R.map Φ).IsAdditive where
  of_sum {k l X J _ Y} i r h hY := by
    choose Z hZ e using hY
    let e j := (e j).some
    let a := Φ.objObjPreimageIso X
    refine ⟨Φ.objPreimage X, ?_, ⟨a⟩⟩
    refine StepRelation.IsAdditive.of_sum (fun j => Φ.preimage (a.hom ≫ i j ≫ (e j).inv))
      (fun j => Φ.preimage ((e j).hom ≫ r j ≫ a.inv)) (Φ.map_injective ?_) hZ
    have key (j : J) : Φ.map (Φ.preimage (a.hom ≫ i j ≫ (e j).inv) ≫
        Φ.preimage ((e j).hom ≫ r j ≫ a.inv)) = a.hom ≫ (i j ≫ r j) ≫ a.inv := by simp
    rw [Φ.map_sum, Finset.sum_congr rfl fun j _ => key j, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, h, Category.id_comp, a.hom_inv_id, Φ.map_id]

/-- Equivalences keep steps with duals. -/
theorem StepRelation.hasDuals_map [R.HasDuals] : (R.map Φ).HasDuals where
  isStep_dual := by
    rintro k l X Y _ ⟨Z, hZ, ⟨e⟩⟩
    have : ExactPairing (Φ.obj Z) (Φ.obj (Φ.objPreimage Y)) :=
      exactPairingCongr e (Φ.objObjPreimageIso Y)
    have := ExactPairing.ofFullyFaithful Φ Z (Φ.objPreimage Y)
    exact ⟨Φ.objPreimage Y, StepRelation.HasDuals.isStep_dual hZ, ⟨Φ.objObjPreimageIso Y⟩⟩

end Map

end FurtherProofs.EmergentFermions

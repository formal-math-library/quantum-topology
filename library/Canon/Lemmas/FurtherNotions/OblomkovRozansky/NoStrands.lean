import Canon.FurtherTheory.OblomkovRozansky.Shift
import Canon.Lemmas.FurtherTheory.EquivariantTensor.PointFactorizations
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.OblomkovRozansky.ReducedSpace

/-!
# The trivial factorization for no strands

The reduced space of no strands is a point.  The trivial factorization there is not isomorphic to
its shifts.

## Main definitions

* `FurtherTheory.noStrands`: the trivial factorization.

## Main results

* `FurtherTheory.isEmpty_shiftParity_iso`, `FurtherTheory.isEmpty_twist_iso`: the parity shift and
  the shift of the degree change it.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky

namespace FurtherTheory

/-- The trivial factorization `𝒪` on the reduced space of no strands, a point. -/
def noStrands : MixedFactorization (reducedSpace 0) fun z => -reducedPotential 0 z :=
  ofPotentialEqObj (fun z => by simp [reducedPotential]) (EquivariantTensor.trivialLine _)

/-- If all maps from it to another factorization vanish, then they are not isomorphic. -/
theorem isEmpty_noStrands_iso
    {B : MixedFactorization (reducedSpace 0) fun z => -reducedPotential 0 z}
    (hf : ∀ (f : noStrands ⟶ B) z w, f.field ∅ z w = 0) :
    IsEmpty ((Quotient.functor homotopic).obj noStrands ≅ (Quotient.functor homotopic).obj B) := by
  have : IsEmpty (Root 0 2) := ⟨fun a => a.row.elim0⟩
  refine ⟨fun r => ?_⟩
  obtain ⟨f, hr⟩ : ∃ f : noStrands ⟶ B, (Quotient.functor homotopic).map f = r.hom :=
    (Quotient.functor homotopic).map_surjective r.hom
  obtain ⟨g, hr'⟩ : ∃ g : B ⟶ noStrands, (Quotient.functor homotopic).map g = r.inv :=
    (Quotient.functor homotopic).map_surjective r.inv
  obtain ⟨k, -, e⟩ := (Quotient.functor_map_eq_iff _ _ _).1
    (((Functor.map_comp _ f g).trans ((congrArg₂ (· ≫ ·) hr hr').trans r.hom_inv_id)).trans
      ((Quotient.functor homotopic).map_id _).symm).symm
  have hfg : (f ≫ g).field = 0 := by
    rw [comp_field, show f.field = 0 from funext fun T => funext fun z => LinearMap.ext fun w => by
      rw [Finset.eq_empty_of_isEmpty T]
      exact hf f z w]
    simp [BorelSpace.compField]
  let z : (reducedSpace 0).Point := ReducedPoint.mk 0 1 0 (fun i => i.elim0) fun i => i.elim0
  let v : noStrands.carrier := (1 : ℂ)
  have h1 := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) ∅) z
  have hd : noStrands.diff = 0 := EquivariantTensor.diff_trivialLine _
  have hc : ∀ m, (reducedSpace 0).ce noStrands.rep m = 0 := fun m => by
    simp [BorelSpace.ce, BorelSpace.ceOn]
  rw [id_field, hfg, sub_zero, BorelSpace.act_idField noStrands.sign_sign,
    Forms.single_apply_self] at h1
  simp only [total, BorelSpace.totalOp, hc, hd, BorelSpace.zero_act, BorelSpace.act_zero,
    add_zero] at h1
  exact one_ne_zero (α := ℂ) h1

/-- The parity shift changes it. -/
theorem isEmpty_shiftParity_iso : IsEmpty ((Quotient.functor homotopic).obj noStrands ≅
    (Quotient.functor homotopic).obj ((shiftParity 1).obj noStrands)) :=
  isEmpty_noStrands_iso fun f z w => by
    have hp := f.homogeneous.parity ∅ z w
    rw [Finset.card_empty, Nat.cast_zero, add_zero, zpow_zero, one_smul] at hp
    have h : (-1 : ℂ) ^ 1 • noStrands.sign (f.field ∅ z w) = f.field ∅ z (noStrands.sign w) := hp
    rw [pow_one, neg_one_smul] at h
    exact (smul_eq_zero.1 (show (2 : ℂ) • f.field ∅ z w = 0 by
      rw [two_smul]; exact neg_eq_iff_add_eq_zero.1 h)).resolve_left two_ne_zero

/-- The shift of the degree `t` changes it. -/
theorem isEmpty_twist_iso {χ : EquivGroup Unit 0 2 →* ℂˣ} (hχ) (h : ∀ g, χ g = g.2.2.2) :
    IsEmpty ((Quotient.functor homotopic).obj noStrands ≅
      (Quotient.functor homotopic).obj ((characterTwist χ hχ).obj noStrands)) :=
  isEmpty_noStrands_iso fun f z w => by
    let s : StrongGroup Unit 0 2 := (1, 1, 1, Units.mk0 2 two_ne_zero)
    have hz : strongIncl Unit 0 2 s • z = z := ReducedPoint.ext (Subsingleton.elim _ _)
      (Units.ext (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
    have hp := f.homogeneous.equivariant s ∅ z w
    rw [hz, zpow_zero, mul_one, monomialWeight, Finset.prod_empty, MonoidHom.one_apply,
      Units.val_one, one_smul] at hp
    have e : f.field ∅ z w = (χ (strongIncl Unit 0 2 s) : ℂ) • f.field ∅ z w := hp
    rw [h] at e
    exact add_eq_left.1 ((two_smul ℂ _).symm.trans e.symm)

end FurtherTheory

import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Classes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.PointClasses

/-!
# Supercohomology classes modulo the point as cocycles

Two cocycles on a finite supergroup have the same class modulo the point exactly when elementary
changes lead from one to the other.
-/

open CategoryTheory Opposite HigherFusion StatementNotions StatementNotions.Supercocycle

namespace FurtherProofs.EmergentFermions

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}

/-- **Two cocycles have the same class modulo the point exactly when elementary changes lead from
one to the other.** -/
theorem mk_cls_eq_iff (hS : S.IsFermionic) (x y : GroupCocycle S γ) :
    (QuotientAddGroup.mk x.cls : SupercohomologyModPoint S) = QuotientAddGroup.mk y.cls ↔
      Relation.EqvGen Move x y := by
  constructor
  · intro h
    obtain ⟨ω, hω⟩ := QuotientAddGroup.eq.1 h
    obtain ⟨n, rfl⟩ := exists_zsmul_twistClass ω
    rw [map_zsmul, map_twistClass] at hω
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · obtain ⟨z, h1, h2⟩ := x.exists_cls_eq_add m
      refine .trans _ _ _ h1 (GroupCocycle.eqvGen_of_cls_eq hS (h2.trans ?_))
      rw [← natCast_zsmul, hω, add_neg_cancel_left]
    · obtain ⟨z, h1, h2⟩ := y.exists_cls_eq_add m
      refine .trans _ _ _ (GroupCocycle.eqvGen_of_cls_eq hS (Eq.symm (h2.trans ?_))) (.symm _ _ h1)
      rw [neg_smul, neg_eq_iff_eq_neg] at hω
      rw [← natCast_zsmul, hω, neg_add, neg_neg, add_comm x.cls, add_neg_cancel_left]
  · intro h
    induction h with
    | rel x y h => exact h.mk_cls_eq
    | refl x => rfl
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans h'

end FurtherProofs.EmergentFermions

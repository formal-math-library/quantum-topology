import Canon.FactorizationHomology.DiskOperad
import Canon.FactorizationHomology.Models.MemberTransformation
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Families of manifolds with a property

`FactorizationHomology.MfldOp.memberSubcomplex P` is the full simplicial subset of `MfldOp n` on the
families all of whose members have the property `P`.  The official `FactorizationHomology.DiskOp n`
is the case where `P` says that the manifold is a finite disjoint union of copies of `ℝⁿ`, and no
other property gives it.

## Main results

* `Published2.Links.MemberSubcomplex.memberSubcomplex_eq_diskOp_iff`: for which properties the two
  agree.
-/

open CategoryTheory FactorizationHomology

universe u

namespace Published2.Links.MemberSubcomplex

variable {n : ℕ}

/-- The official simplicial subset of disks consists of the families all of whose members are finite
disjoint unions of copies of `ℝⁿ`. -/
theorem memberSubcomplex_isDisk :
    MfldOp.memberSubcomplex.{u} (n := n)
      (fun M => ∃ m : ℕ, Nonempty (M ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))) = DiskOp n :=
  rfl

/-- **Families of disks.** The families all of whose members have the property `P` form the official
simplicial subset of disks exactly when `P` holds for the finite disjoint unions of copies of `ℝⁿ`
and for no other manifold. -/
theorem memberSubcomplex_eq_diskOp_iff (P : Mfld.{u} n → Prop) :
    MfldOp.memberSubcomplex P = DiskOp n ↔
      ∀ M, P M ↔ ∃ m : ℕ, Nonempty (M ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun h M => ?_, fun h => ?_⟩
  · have key (Q : Mfld.{u} n → Prop) : MfldOp.pt M ∈ (MfldOp.memberSubcomplex Q).obj _ ↔ Q M :=
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
    rw [← key P, h, ← memberSubcomplex_isDisk, key]
  · rw [← memberSubcomplex_isDisk, funext fun M => propext (h M)]

end Published2.Links.MemberSubcomplex

/-
Unions of marked and unmarked discs: the property used in the proofs and the official ∞-category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShrink
import Canon.FactorizationHomology.MarkedPointSurface

/-!
# Unions of marked and unmarked discs

The proofs on the factorization homology of marked surfaces single out the surfaces that are
disjoint unions of discs, each with no marked point or with its centre marked. These are the
surfaces of which the objects of the official ∞-category of marked discs,
`FactorizationHomology.Disk2MkdOp`, are made.

## Main results

* `Published2.Links.FactorizationHomology.isMarkedDiscs_iff`: a surface has the property exactly
  when it is an object of the official ∞-category.
* `Published2.Links.FactorizationHomology.mem_disk2MkdOp_iff`: all simplices.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology _root_.FactorizationHomology.Bridge

/-- A simplex of the official ∞-category of marked surfaces lies in that of marked discs exactly
when each member of the family at each of its vertices is, in the sense of the proofs, a union of
marked and unmarked discs. -/
theorem mem_disk2MkdOp_iff {n : ℕ} (x : (Mkd2Op.{w}).1 _⦋n⦌) :
    x ∈ (Disk2MkdOp.{w}).obj (op ⦋n⦌) ↔ ∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (i),
      IsMarkedDiscs ⟨(OperadicNerve.family ((Mkd2Op.{w}).1.map v.op x).1).2 i⟩ :=
  Iff.rfl

/-- **Marked discs.**  A marked surface is a union of marked and unmarked discs in the sense of the
proofs exactly when it is an object of the official ∞-category of marked discs. -/
theorem isMarkedDiscs_iff (X : CoveredSurface.{w}) :
    IsMarkedDiscs X ↔ (Mkd2Op.vertex X.marked).1 ∈ (Disk2MkdOp.{w}).obj (op ⦋0⦌) := by
  have e : ∀ v : ⦋0⦌ ⟶ ⦋0⦌, (Mkd2Op.{w}).1.map v.op (Mkd2Op.vertex X.marked).1 =
      (Mkd2Op.vertex X.marked).1 := fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
  rw [mem_disk2MkdOp_iff]
  constructor
  · intro h v
    rw [e]
    exact fun _ => h
  · intro h
    have h' := h (𝟙 _)
    rw [e] at h'
    exact h' (0 : Fin 1)

end Published2.Links.FactorizationHomology

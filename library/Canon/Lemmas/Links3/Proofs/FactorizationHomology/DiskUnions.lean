/-
Disk unions among the members of a class of manifolds and among open subsets.
-/
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.OpensDiagram
import Canon.Published3.FactorizationHomology.DiskUnions

/-!
# Disk unions in a class of manifolds

A disk union is a space homeomorphic to a disjoint union of finitely many copies of `ℝ^n`.  The
gluing of manifolds of a class uses the same notion for the members of the class, and for the open
subsets of a member.  Both are the notion of `Published3.IsDiskUnion` for the underlying spaces.

## Main results

* `Published3.Links.DiskUnions.isDiskUnion_member_iff`: the members of a class.
* `Published3.Links.DiskUnions.isDiskOpen_iff`: the open subsets of a member.
-/

universe u

open TopologicalSpace FurtherTheory.GluedHomology

namespace Published3.Links.DiskUnions

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- A member of a class of manifolds is a disjoint union of disks exactly when its underlying space
is a disk union. -/
theorem isDiskUnion_member_iff (M : Mfld P) : M.IsDiskUnion ↔ Published3.IsDiskUnion n M :=
  Iff.rfl

/-- An open subset of a member of a class of manifolds is a disjoint union of disks exactly when it
is a disk union as a space. -/
theorem isDiskOpen_iff {M : Mfld P} (V : Opens M) : IsDiskOpen V ↔ Published3.IsDiskUnion n V :=
  Iff.rfl

end Published3.Links.DiskUnions

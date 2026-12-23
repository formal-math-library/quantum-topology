import Canon.FactorizationHomology.GluedHomology
import Canon.Lemmas.FurtherTheory.GluedHomology.Excisive
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class

/-!
# The class of manifolds glued from disks

The members of the class `FurtherTheory.gluedClass n` are the official manifolds glued from disks,
and ⊗-excision for this class is the official ⊗-excision.

## Main results

* `Published3.Links.GluedClass.mem_gluedClass_iff`
* `Published3.Links.GluedClass.isExcisive_gluedClass_iff`
-/

universe u

open CategoryTheory SSet InfinityCat

namespace Published3.Links.GluedClass

open FurtherTheory

variable {n : ℕ}

/-- The members of the class are the manifolds glued from disks. -/
theorem mem_gluedClass_iff (M : Type u) [TopologicalSpace M] :
    (gluedClass n).Mem M ↔ IsGluedManifold n M :=
  Iff.rfl

/-- The symmetric monoidal ∞-category of the manifolds glued from disks is that of the class. -/
theorem gluedMfldOp_eq : GluedMfldOp.{u} n =
    ⟨GluedHomology.MfldOp (gluedClass n), GluedHomology.MfldOp.proj (gluedClass n)⟩ :=
  rfl

/-- A functor on the manifolds glued from disks satisfies ⊗-excision for the class exactly when it
satisfies the official ⊗-excision. -/
theorem isExcisive_gluedClass_iff {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
    {F : (GluedMfldOp.{u} n).1 ⟶ V} :
    GluedHomology.IsExcisive (gluedClass n) q F ↔ IsGluedExcisive n q F :=
  Iff.rfl

end Published3.Links.GluedClass

/-
Group von Neumann algebras and groups with infinite conjugacy classes.
-/
import Canon.Other.Proofs.Subfactor.GroupAlgebra
import Canon.Published2.GroupVonNeumann.Algebra
import Canon.Published2.GroupVonNeumann.ICC

/-!
# Group von Neumann algebras

The proofs and the official definitions use the same Hilbert space of square-summable functions on a
group. The regular representations have the same operators, so they generate the same von Neumann
algebras, for the group and for its subgroups. Groups with infinite conjugacy classes agree too.

## Main results

* `Published2.Links.GroupAlgebra.coe_leftRegular`, `coe_rightRegular`: the regular representations.
* `Published2.Links.GroupAlgebra.algebra_eq`: the group von Neumann algebra.
* `Published2.Links.GroupAlgebra.mem_subgroupSubalgebra_iff`: the algebra of a subgroup.
* `Published2.Links.GroupAlgebra.isICC_iff`: infinite conjugacy classes.
-/

namespace Published2.Links.GroupAlgebra

open _root_.GroupVonNeumann (GroupL2)

universe u

variable {G : Type u} [Group G]

/-- The left translations are the same operators. -/
theorem coe_leftRegular (g : G) :
    (GroupVonNeumann.leftRegular G g : GroupL2 G →L[ℂ] GroupL2 G) =
      Canon.GroupAlgebra.leftRegular G g :=
  rfl

/-- The right translations are the same operators. -/
theorem coe_rightRegular (g : G) :
    (GroupVonNeumann.rightRegular G g : GroupL2 G →L[ℂ] GroupL2 G) =
      Canon.GroupAlgebra.rightRegular G g := by
  ext f h
  exact congrArg (fun k ↦ f (h * k)) (inv_inv g)

variable (G) in
/-- **The von Neumann algebras of a group agree.** -/
theorem algebra_eq : GroupVonNeumann.algebra G = Canon.groupVonNeumannAlgebra G :=
  rfl

/-- **The von Neumann algebras of a subgroup agree.** -/
theorem mem_subgroupSubalgebra_iff {H : Subgroup G}
    {a : (Canon.groupVonNeumannAlgebra G).toStarSubalgebra} :
    a ∈ Canon.GroupAlgebra.subgroupSubalgebra H ↔
      (a : GroupL2 G →L[ℂ] GroupL2 G) ∈ GroupVonNeumann.subgroupAlgebra H :=
  Iff.rfl

variable (G) in
/-- **A group has infinite conjugacy classes in one sense exactly when it does in the other.** -/
theorem isICC_iff : Canon.IsICC G ↔ GroupVonNeumann.IsICC G :=
  ⟨fun h ↦ h.infinite_conjClass, fun h ↦ ⟨h⟩⟩

end Published2.Links.GroupAlgebra

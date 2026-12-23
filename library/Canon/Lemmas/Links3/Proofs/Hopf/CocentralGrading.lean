import Canon.Lemmas.Links3.Proofs.Hopf.ComoduleMaps
import Canon.Lemmas.Links3.Proofs.Hopf.FiniteComodules
import Canon.Other.Proofs.HopfAlgebra.Comodule.Degree
import Canon.Published3.Comodule.CocentralGrading
import Canon.Published3.Comodule.DualAction

/-!
# Cocentral maps and the gradings of comodules

The proofs have their own versions of cocentral maps from a bialgebra to a group algebra, of the
action of a linear form on a comodule, and of the grading of the category of comodules by a
cocentral map.  They agree with the official versions.

## Main results

* `Published3.Links.CocentralGrading.isCentralHom_iff`
* `Published3.Links.CocentralGrading.act_eq`
* `Published3.Links.CocentralGrading.component_iff`
-/

noncomputable section

open Canon CategoryTheory TensorProduct

universe u v

namespace Published3.Links.CocentralGrading

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- **The two conditions that a map to a monoid algebra is cocentral** agree. -/
theorem isCentralHom_iff {G : Type*} [Monoid G] (π : H →ₐc[k] MonoidAlgebra k G) :
    FDComodule.IsCentralHom π ↔ IsCocentral π.toCoalgHom := by
  have key (t : H ⊗[k] H) : Algebra.TensorProduct.comm k _ _
      (Algebra.TensorProduct.map (AlgHom.id k H) π.toAlgHom t) =
        π.toCoalgHom.toLinearMap.rTensor H (TensorProduct.comm k H H t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  exact ⟨fun h => LinearMap.ext fun x => (AlgHom.congr_fun h x).trans (key _),
    fun h => AlgHom.ext fun x => (LinearMap.congr_fun h x).trans (key _).symm⟩

/-- **The actions of a linear form** on a comodule are equal. -/
theorem act_eq (f : H →ₗ[k] k) (V : FDComodule k H) :
    FDComodule.act f V = comoduleDualAction (ComoduleMaps.rightComodule V) f :=
  rfl

/-- **The grading by a cocentral map**: a comodule is homogeneous of degree `g` in the official
grading exactly when the projection of the proofs onto its part of degree `g` is the identity. -/
theorem component_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {π : H →ₐc[k] MonoidAlgebra k G} (hπ : FDComodule.IsCentralHom π) (g : G)
    (V : FDComodule k H) :
    (cocentralGrading π ((isCentralHom_iff π).1 hπ)).component g
        ((FiniteComodules.toFDComod k H).obj V) ↔
      (FDComodule.degreeDecomposition hπ).proj g V = 𝟙 V := by
  constructor
  · intro h
    refine FDComodule.Hom.ext (LinearMap.ext fun v => ?_)
    exact (FDComod.HasDegree.act_eq h g v).trans (if_pos rfl)
  · intro h
    refine FDComod.hasDegree_of_act_eq fun a v => ?_
    have h' := (FDComodule.degreeDecomposition hπ).proj_comp g a V
    rw [h, Category.id_comp] at h'
    refine (LinearMap.congr_fun (congrArg FDComodule.Hom.hom h') v).trans ?_
    split_ifs <;> rfl

end Published3.Links.CocentralGrading

end

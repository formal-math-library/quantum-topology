import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameTorsors
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Action
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The matrices of a representation of a power of a group

In a basis the action of the points of `Gᵐ` on a representation is given by invertible matrices,
naturally in the algebra, and so for any group with the same points.  A change of frames takes a
basis vector to the combination of the basis by its column.

## Main results

* `LanglandsTheory.actionHom`, with `isNaturalAction_actionHom`;
* `LanglandsTheory.frameChange_basis`.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {m d : ℕ}
  (V : PowerRepresentation k H m) (b : Module.Basis (Fin d) k V.carrier)

/-- A basis of the representation, over an algebra. -/
abbrev frameBasis (R : CommAlgCat.{u} k) :
    Module.Basis (ULift.{u} (Fin d)) R (R ⊗[k] V.carrier) :=
  (b.baseChange R).reindex Equiv.ulift.symm

/-- The coordinates in the basis over an algebra. -/
theorem frameBasis_repr (R : CommAlgCat.{u} k) (t : R ⊗[k] V.carrier) (i : Fin d) :
    (frameBasis V b R).repr t ⟨i⟩ = (b.baseChange R).repr t i := by
  rw [frameBasis, Module.Basis.repr_reindex, Finsupp.mapDomain_equiv_apply]
  rfl

/-- Coordinates commute with maps of algebras. -/
theorem frameBasis_repr_natural {R S : CommAlgCat.{u} k} (f : R ⟶ S) (t : R ⊗[k] V.carrier)
    (i : ULift.{u} (Fin d)) :
    (frameBasis V b S).repr (f.hom.toLinearMap.rTensor V.carrier t) i =
      f.hom ((frameBasis V b R).repr t i) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r v =>
    obtain ⟨i⟩ := i
    rw [LinearMap.rTensor_tmul, frameBasis_repr, frameBasis_repr]
    simp [Module.Basis.baseChange_repr_tmul]

/-- The matrix of the action of a point of `Gᵐ`. -/
def actionMatrix (R : CommAlgCat.{u} k) : (powerGroup k H m).obj R →* Matrix (ULift.{u} (Fin d))
    (ULift.{u} (Fin d)) R where
  toFun g := LinearMap.toMatrixAlgEquiv (frameBasis V b R) (V.action R g)
  map_one' := (congrArg _ (RepresentationAction.action_one V)).trans (map_one _)
  map_mul' g g' := (congrArg _ (RepresentationAction.action_mul V g g')).trans (map_mul _ _ _)

/-- The matrices are natural in the algebra. -/
theorem actionMatrix_natural {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (powerGroup k H m).obj R) :
    actionMatrix V b S ((powerGroup k H m).map f g) = (actionMatrix V b R g).map f.hom := by
  ext i l
  change LinearMap.toMatrixAlgEquiv (frameBasis V b S) (V.action S _) i l =
    f.hom (LinearMap.toMatrixAlgEquiv (frameBasis V b R) (V.action R g) i l)
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_apply,
    ← frameBasis_repr_natural V b f]
  refine congrArg (fun t => (frameBasis V b S).repr t i) ?_
  refine Eq.trans ?_ (RepresentationAction.action_natural V f g (frameBasis V b R l)).symm
  refine congrArg (V.action S _) ?_
  simp [frameBasis]

/-- A change of frames takes a basis vector to the combination by its column. -/
theorem frameChange_basis {o o' : PowerTorsor k H m} (f : o ⟶ o') (l : Fin d) :
    V.frameChange f (b l) = ∑ i, actionMatrix V b o'.base f.elem ⟨i⟩ ⟨l⟩ ⊗ₜ[k] b i := by
  refine ((frameBasis V b o'.base).sum_repr _).symm.trans
    (Fintype.sum_equiv Equiv.ulift _ _ fun i => ?_)
  obtain ⟨i⟩ := i
  have hB : ∀ j : Fin d, frameBasis V b o'.base ⟨j⟩ = (1 : o'.base) ⊗ₜ[k] b j := fun j => by
    simp [frameBasis]
  rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine congrArg (· ⊗ₜ[k] b i) (Eq.trans ?_
    (LinearMap.toMatrixAlgEquiv_apply (frameBasis V b o'.base) (V.action o'.base f.elem) _ _).symm)
  rw [hB]
  rfl

variable {K : Type u} [CommRing K] [HopfAlgebra k K]

/-- The matrices, for a group with the points of `Gᵐ`. -/
def actionHom (e : affineGroupFunctor k K ⟶ powerGroup k H m) (R : CommAlgCat.{u} k) :
    (affineGroupFunctor k K).obj R →* (Matrix (ULift.{u} (Fin d)) (ULift.{u} (Fin d)) R)ˣ :=
  MonoidHom.toHomUnits ((actionMatrix V b R).comp (e.app R).hom)

/-- They form a natural action. -/
theorem isNaturalAction_actionHom [Algebra ℚ k] (e : affineGroupFunctor k K ⟶ powerGroup k H m) :
    Frame.IsNaturalAction (actionHom V b e) := fun f g =>
  (congrArg (actionMatrix V b _) (ConcreteCategory.congr_hom (e.naturality f) g)).trans
    (actionMatrix_natural V b f _)

end LanglandsTheory

end

import Canon.Lemmas.Monoidal.ModuleMonObj
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.VecRibbon
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Traces of multiplications in a finite-dimensional algebra

A finite-dimensional algebra over a field is an algebra in the pivotal category of
finite-dimensional vector spaces. There the categorical traces of the multiplications by an element
are the traces of linear maps. In the algebra of a finite monoid they count fixed points, and for
the monoid of all maps of a set with two elements to itself the traces of the right and of the left
multiplication by a constant map are `2` and `1`.

## Main definitions

* `Published.Links.AlgebraTrace.vecMonObj`: a finite-dimensional algebra as an algebra in
  the category of vector spaces.
* `Published.Links.AlgebraTrace.vecPivotal`: the pivotal structure of finite-dimensional
  vector spaces.
* `Published.Links.AlgebraTrace.element`: an element as a morphism from the unit object.

## Main statements

* `Published.Links.AlgebraTrace.leftTrace_mul_element`,
  `Published.Links.AlgebraTrace.rightTrace_element_mul`: the categorical traces of the two
  multiplications by an element.
* `Published.Links.AlgebraTrace.trace_mulRight_constantMap`,
  `Published.Links.AlgebraTrace.trace_mulLeft_constantMap`: the two traces for a constant
  map.
-/

namespace Published.Links.AlgebraTrace

universe u

open CategoryTheory MonoidalCategory MonObj PivotalCategoryB TensorCat

section Trace

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A]

/-- A finite-dimensional algebra as an algebra in the category of finite-dimensional vector
spaces. -/
@[instance_reducible]
noncomputable def vecMonObj : MonObj (FGModuleCat.of k A) where
  one := ObjectProperty.homMk (moduleMonObj k A).one
  mul := ObjectProperty.homMk (moduleMonObj k A).mul
  one_mul := ObjectProperty.hom_ext _ (moduleMonObj k A).one_mul
  mul_one := ObjectProperty.hom_ext _ (moduleMonObj k A).mul_one
  mul_assoc := ObjectProperty.hom_ext _ (moduleMonObj k A).mul_assoc

/-- The pivotal structure of finite-dimensional vector spaces. -/
@[instance_reducible]
noncomputable def vecPivotal : PivotalCategoryB (FGModuleCat.{u} k) :=
  twistPivotal (Iso.refl _) isTwist_refl_of_symmetric

attribute [local instance] vecMonObj vecPivotal

/-- An element of an algebra as a morphism from the unit object. -/
noncomputable def element (a : A) : 𝟙_ (FGModuleCat.{u} k) ⟶ FGModuleCat.of k A :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k A a))

/-- The trace of the multiplication by an element on the right is the trace of that linear map. -/
theorem leftTrace_mul_element (a : A) :
    leftTrace ((ρ_ (FGModuleCat.of k A)).inv ≫ FGModuleCat.of k A ◁ element k A a ≫ μ) =
      LinearMap.trace k A (LinearMap.mulRight k a) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine (isRibbon_refl_of_symmetric.ribbonTrace_eq_leftTrace_twistPivotal _).symm.trans
    ((fgModuleCat_ribbonTrace_refl k _ _).trans ?_)
  congr 2
  refine LinearMap.ext fun x => ?_
  change x * ((1 : k) • a) = x * a
  rw [one_smul]

/-- The trace of the multiplication by an element on the left is the trace of that linear map. -/
theorem rightTrace_element_mul (a : A) :
    rightTrace ((λ_ (FGModuleCat.of k A)).inv ≫ element k A a ▷ FGModuleCat.of k A ≫ μ) =
      LinearMap.trace k A (LinearMap.mulLeft k a) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine (fgModuleCat_ribbonTrace_refl k _ _).trans ?_
  congr 2
  refine LinearMap.ext fun x => ?_
  change ((1 : k) • a) * x = a * x
  rw [one_smul]

end Trace

section Monoid

variable (M : Type) [Monoid M] [Fintype M] [DecidableEq M]

/-- The trace of the right multiplication by an element of a finite monoid on the algebra of the
monoid is a number of fixed points. -/
theorem trace_mulRight_single (m : M) :
    LinearMap.trace ℚ (MonoidAlgebra ℚ M) (LinearMap.mulRight ℚ (MonoidAlgebra.single m 1)) =
      (Finset.univ.filter fun x => x * m = x).card := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (MonoidAlgebra.basis M ℚ)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    LinearMap.mulRight_apply, MonoidAlgebra.single_mul_single, _root_.mul_one]
  simp [MonoidAlgebra.basis, Finsupp.single_apply]

/-- So is the trace of the left multiplication. -/
theorem trace_mulLeft_single (m : M) :
    LinearMap.trace ℚ (MonoidAlgebra ℚ M) (LinearMap.mulLeft ℚ (MonoidAlgebra.single m 1)) =
      (Finset.univ.filter fun x => m * x = x).card := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (MonoidAlgebra.basis M ℚ)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    LinearMap.mulLeft_apply, MonoidAlgebra.single_mul_single, _root_.mul_one]
  simp [MonoidAlgebra.basis, Finsupp.single_apply]

end Monoid

/-- The maps of a set with two elements to itself are finite in number. -/
@[instance_reducible]
def fintypeEnd : Fintype (Function.End (Fin 2)) := inferInstanceAs (Fintype (Fin 2 → Fin 2))

/-- Equality of maps of a set with two elements to itself is decidable. -/
@[instance_reducible]
def decidableEqEnd : DecidableEq (Function.End (Fin 2)) :=
  inferInstanceAs (DecidableEq (Fin 2 → Fin 2))

attribute [local instance] fintypeEnd decidableEqEnd

/-- A constant map of a set with two elements to itself. -/
def constantMap : Function.End (Fin 2) := fun _ => 0

/-- The trace of the right multiplication by a constant map is `2`. -/
theorem trace_mulRight_constantMap :
    LinearMap.trace ℚ (MonoidAlgebra ℚ (Function.End (Fin 2)))
      (LinearMap.mulRight ℚ (MonoidAlgebra.single constantMap 1)) = 2 := by
  rw [trace_mulRight_single,
    show (Finset.univ.filter fun x => x * constantMap = x).card = 2 by decide, Nat.cast_ofNat]

/-- The trace of the left multiplication by a constant map is `1`. -/
theorem trace_mulLeft_constantMap :
    LinearMap.trace ℚ (MonoidAlgebra ℚ (Function.End (Fin 2)))
      (LinearMap.mulLeft ℚ (MonoidAlgebra.single constantMap 1)) = 1 := by
  rw [trace_mulLeft_single,
    show (Finset.univ.filter fun x => constantMap * x = x).card = 1 by decide, Nat.cast_one]

end Published.Links.AlgebraTrace

import Canon.Lemmas.FurtherTheory.LinearFunctors.UnitValue

/-!
# The value of linear functors at an object

The functor from linear endofunctors of a module to the underlying infinity-category that takes the
value at an object can be read off from the linear functors or from their underlying functors.

## Main results

* `FurtherTheory.evalAt_fibreSource_ι`: the value at an object.
* `FurtherTheory.exists_unit_fibreSource`: the unit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open leftModuleOfFunctor (toAlgebra source)

namespace FurtherTheory

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  (hf : f ≫ q = p) {Z : ((ihom (leftModuleOfFunctor q f)).obj (leftModuleOfFunctor q f)).Subcomplex}
  (hZ : Z ≤ linearFunctors p (toAlgebra q f) (toAlgebra q f))

/-- The value at an object `x` of the functors underlying the linear functors in `Z`. -/
theorem evalAt_fibreSource_ι (x : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) _⦋0⦌) :
    ((Subcomplex.homOfLE hZ ≫ linearFunctorsForget p _ _ ≫ SSet.evalAt _ x) ≫
      ModuleAlong.fibreSource hf 0) ≫ (deltaUnderlying 1 q).ι =
        Z.ι ≫ SSet.evalAt _ x.1 ≫ source q f := by
  have h : linearFunctorsForget p (toAlgebra q f) (toAlgebra q f) ≫ SSet.evalAt _ x ≫
      (tensoredUnderlying p _).ι = (linearFunctors p _ _).ι ≫ SSet.evalAt _ x.1 := by
    rw [UnitValue.linearFunctorsForget_comp_evalAt, ← SSet.curry_comp_evalAt,
      MonoidalClosed.curry_uncurry]
  rw [show Z.ι = Subcomplex.homOfLE hZ ≫ (linearFunctors p _ _).ι from rfl,
    Category.assoc (Subcomplex.homOfLE hZ) (linearFunctors p _ _).ι, ← reassoc_of% h]
  simp only [Category.assoc]
  exact congrArg (fun φ => Subcomplex.homOfLE hZ ≫ linearFunctorsForget p _ _ ≫ SSet.evalAt _ x ≫ φ)
    (ModuleAlong.fibreSource_ι hf 0)

include hf in
/-- The module `B` has a unit of `B` among its objects. -/
theorem exists_unit_fibreSource (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q) :
    ∃ x, IsMonoidalUnit q ((ModuleAlong.fibreSource hf 0).app _ x) := by
  obtain ⟨u, hu⟩ := UnitValue.exists_unit hq
  obtain ⟨_, _, s, -, h⟩ := ModuleAlong.isEquivalence_fibreSource_zero hp hq hf
  obtain ⟨e, he⟩ := h.symm.exists_edge _
  exact ⟨_, FoundationalLemmas.MonoidalTensor.isMonoidalUnit_of_isInvertibleEdge hu he⟩

end FurtherTheory

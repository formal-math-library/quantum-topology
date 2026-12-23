import Canon.LanglandsStatement.LocalSystem.NilpotentSupport

/-!
# The points of the global nilpotent cone on an affine

## Main definitions

* `LanglandsStatement.nilpotentPoints X H η y`: the points of the singularities of an affine smooth
  over the stack of `G`-local systems that annihilate the deformations of a reduction to a
  parabolic.

## Main results

* `LanglandsStatement.nilpotentSupport_eq_ofCharts`: the cone is the union of their images.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : Over (Spec (CommRingCat.of k))) (H : Type u) [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj)

/-- The points of the singularities of an affine `Spec R` smooth over the stack of `G`-local systems
that are under the kernel of the singular codifferential of an affine smooth over the stack of
`P`-local systems, for a parabolic `P` of `G`. -/
def nilpotentPoints (y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) :
    Set (ChartSingularities (localSystems X Z) y) :=
  {p | ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H')
      (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
    HopfAlgebra.IsParabolic π ∧ IsClassifyingStack k H' η' ∧
      IsInducedClassifyingMap π η' η f ∧
      ∃ (y' : (smoothPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge y.1 ((dgPointsMap (localSystemsMap X f)).app _ y'.1))
        (φ : (algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)).1 ⟶
          (algebraOf ((smoothPoints.algebra (localSystems X Z')).app _ y')).1)
        (x : PrimeSpectrum (DG.SingularityRingAlong φ)),
        (algebraEdge φ).edge = (dgPoints.algebra (localSystems X Z)).app _ e.edge ∧
          DG.AnnihilatesImage φ x ∧
            PrimeSpectrum.comap (DG.singularityProjection φ) x = p}

/-- The global nilpotent cone is the union of the images of these points. -/
theorem nilpotentSupport_eq_ofCharts :
    nilpotentSupport X H η = .ofCharts (nilpotentPoints X H η) :=
  rfl

variable {X H η} in
/-- These points lie in the cone. -/
theorem nilpotentPoints_subset {y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌} :
    nilpotentPoints X H η y ⊆ nilpotentSupport X H η y :=
  SupportCondition.subset_ofCharts (nilpotentPoints X H η)

end LanglandsStatement

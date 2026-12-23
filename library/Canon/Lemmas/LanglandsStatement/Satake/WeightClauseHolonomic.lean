import Canon.Lemmas.ClassicalLanglands.SixOperations.Assembly
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDual
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjection
import Canon.Lemmas.LanglandsStatement.Satake.WeightClause

/-!
# Weight functors map to the closures and split cohomology

By the six operations on holonomic complexes the vanishing of the compactly supported cohomology
of a Satake module off the degree of each semi-infinite cell is all that the bijections to the
closures and the splitting of cohomology by weights need.

## Main results

* `LanglandsStatement.MatrixRealisation.bijective_and_exists_split_of_cell_vanishing`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DirectSum

universe u

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

include hG in
/-- **The second and third properties of weight functors follow from the first.** -/
theorem bijective_and_exists_split_of_cell_vanishing
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A)
    (hcell : ∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho →
      Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
        (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A)) :
    (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
          ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
          ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
            ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
              (l P.twoRho)).app A).hom a := by
  let _ := fun X : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  exact bijective_weightFunctorToClosure_and_exists_split_of_vanishing holonomicPreservation
    (fun g hg => holonomicPreservation.exists_closedAdjunction g hg)
    (fun g hg => holonomicPreservation.nonempty_holDual_comp_holPush_iso g hg)
    (fun g hg => haveI := hg; holonomicPreservation.nonempty_holPush_comp g _)
    (fun f d hf => haveI : SmoothOfRelativeDimension d f.hom.left := hf
      nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension f.hom d)
    hG ρ P N hA hcell

end LanglandsStatement.MatrixRealisation

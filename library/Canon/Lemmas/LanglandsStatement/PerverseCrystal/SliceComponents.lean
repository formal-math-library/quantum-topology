import Canon.Lemmas.DerivedGeometry.EtaleLift.EdgePoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SliceMaps

/-!
# The components of the dg algebras under a given one

The dg algebras under `A` map to the algebras under the components of `A`.

## Main definitions and results

* `DerivedGeometry.componentsOf`, `DerivedGeometry.componentsHom`: the components;
* `DerivedGeometry.exists_underComponents`: the map of slices.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The components of an algebra. -/
abbrev componentsOf (v : (DGAlgebra k) _⦋0⦌) : CommAlgCat.{u} k :=
  (animatedAlgebras.piZeroChain ((toAnimated k).app _ v)).obj (0 : Fin 1)

/-- A morphism on components. -/
abbrev componentsHom {v w : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge v w) :
    componentsOf v ⟶ componentsOf w :=
  nerve.homEquiv ((e.map (toAnimated k)).map (animatedAlgebras.piZero k))

variable (v : (DGAlgebra k) _⦋0⦌)

/-- **The components of the algebras under a given one.** -/
theorem exists_underComponents :
    ∃ q : altSlice (SSet.const v : Δ[0] ⟶ DGAlgebra k) ⟶ nerve (Under (componentsOf v)),
      ((q ▷ Δ[1]) ≫ nerveHomotopy (animatedAlgebras.underForgetHom (componentsOf v)) =
        altSlice.pointCylinder v ≫ toAnimated k ≫ animatedAlgebras.piZero k) ∧
      q ≫ nerveMap (Under.forget (componentsOf v)) =
        altSlice.forget _ ≫ toAnimated k ≫ animatedAlgebras.piZero k ∧
      ∀ {w : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge v w), (q.app _ (altSlice.edgeVertex v e) :
        (nerve (Under (componentsOf v))) _⦋0⦌) = nerveEquiv.symm (Under.mk (componentsHom e)) := by
  obtain ⟨F, hF, hf, he⟩ := altSlice.exists_map_slice (toAnimated k) v
  refine ⟨F ≫ animatedAlgebras.underPiZero _, ?_, ?_, fun e => ?_⟩
  · refine (comp_whiskerRight_assoc _ _ _ _).trans ((congrArg ((F ▷ Δ[1]) ≫ ·)
      (animatedAlgebras.underPiZero_cylinder _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ animatedAlgebras.piZero k) hF).trans
      (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (F ≫ ·)
      (animatedAlgebras.nerveLift_comp_forget _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ animatedAlgebras.piZero k) hf).trans
      (Category.assoc _ _ _))
  · exact (congrArg ((animatedAlgebras.underPiZero _).app _) (he e)).trans
      (Prestack.underPiZero_edgePoint _)

end DerivedGeometry

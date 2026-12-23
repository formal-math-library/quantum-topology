import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafArrows
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.ChartCover
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.FlatArrows

/-!
# Maps of crystals on affine space and their values at the identity

The value of a crystal on affine space at the identity of affine space bounds its maps, as the dg
points that are flat over the identity detect sections of left fibrations.

## Main results

* `DerivedGeometry.hom_ext_of_chart`: maps between two crystals are determined by their values at
  the identity if the homology of the two modules there meets in one degree only.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry

open SpacePoints

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- The identity of affine space has an edge to every dg point of the de Rham prestack. -/
theorem nonempty_edge_affineSpaceChart
    (y : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (Edge (affineSpaceChart k n) y) := by
  obtain ⟨S, hS⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra _).app _ y)
  obtain ⟨-, e, -⟩ := exists_edge hS.symm
  exact ⟨e⟩

variable {F M : (Prestack.QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌} {a : ℤ}
  (hF : ∀ m < a, ∀ i, ((tupleOf
    (Prestack.sectionValue _ F (affineSpaceChart k n))).obj i).toDGModule.HomologyVanishes m)

include hF

/-- **Maps of crystals with the same value at the identity are equal** if the homology of the values
there meets in one degree only. -/
theorem hom_ext_of_chart (hM : ∀ m, a < m → ∀ i, ((tupleOf
    (Prestack.sectionValue _ M (affineSpaceChart k n))).obj i).toDGModule.HomologyVanishes m)
    {f g : hoObj F ⟶ hoObj M} (hfg :
      (hoFunctor.map (Prestack.underlyingEvaluation _ (affineSpaceChart k n))).toFunctor.map f =
        (hoFunctor.map (Prestack.underlyingEvaluation _ (affineSpaceChart k n))).toFunctor.map g) :
    f = g :=
  hom_ext_of_detectsSections detectsSections_flatPoints (fun y hy =>
    let ⟨e⟩ := nonempty_edge_affineSpaceChart y
    let ⟨_, _, _, hφ, he⟩ := exists_isFlatMap_of_edge e (hy e)
    exists_filler_fibre_sheafArrows e hφ he hF hM) nonempty_edge_affineSpaceChart hfg

end DerivedGeometry

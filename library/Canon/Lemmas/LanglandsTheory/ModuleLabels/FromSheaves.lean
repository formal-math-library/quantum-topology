import Canon.LanglandsStatement.LocalSystemFamily
import Canon.Lemmas.LanglandsTheory.ModuleLabels.LabelPoints
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre

/-!
# The fibre of the spectral family over the module with labels

The sheaves on local systems with a tuple of `n` points of the curve map to the fibre of the
spectral family over the module with `n` labels, and are that fibre.

## Main definitions and results

* `LanglandsTheory.ModuleLabels.fromTupleSheaves`: the map.
* `LanglandsTheory.ModuleLabels.isEquivalence_fromTupleSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory.ModuleLabels

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (n : ℕ)

/-- **Sheaves on local systems with a tuple in the fibre over the module with labels**: a sheaf
gives at a point over the identity of the module its module at the local system and tuple of the
point. -/
def fromTupleSheaves :
    (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre (spectralFamily.proj X W)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} n)) :=
  correspondenceFamily.sectionsToFibre (eq_labelRoot.{u} n) _ _ (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n))))
    (labelPointsToDgPoints X W n) (labelPointsToDgPoints_algebra X W n)

/-- **Sheaves on local systems with a tuple of points are the fibre of the spectral family over the
module with labels.** -/
theorem isEquivalence_fromTupleSheaves : IsEquivalence (fromTupleSheaves X W n) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := (SpectralFibration.isCoCartesianFibration_spectralFamily X W).1
  let v := nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} n)
  have : Quasicategory (fibre (correspondenceFamily.proj
      (Limits.pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (Limits.pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k))
      (moduleFamilyProj k)) v : SSet.{u + 1}) :=
    quasicategory_fibre (spectralFamily.proj X W) v
  exact SpectralFibre.isEquivalence_sectionsToFibre (eq_labelRoot.{u} n) _ _ _ _ _
    (labelPointsToDgPoints_algebra X W n) (isCoCartesianFamily_moduleFamilyProj k).1
    (hasLiftingProperty_labelPointsToDgPoints X W n)

end LanglandsTheory.ModuleLabels

end

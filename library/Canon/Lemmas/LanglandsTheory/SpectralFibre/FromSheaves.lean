import Canon.LanglandsStatement.LocalSystemFamily
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsTheory.SpectralFibre.PointsFibration
import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre

/-!
# The fibre of the spectral family over the module without labels

The points of the spectral spaces over the identity of the module without labels form a trivial
fibration over the dg points of the prestack of local systems, so sheaves on local systems are the
fibre of the spectral family over the module.

## Main results

* `LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory.SpectralFibre

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Sheaves on the prestack of local systems are the fibre of the spectral family over the
module without labels.** -/
theorem isEquivalence_fromSheaves : IsEquivalence (spectralFamily.fromSheaves X W) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := (SpectralFibration.isCoCartesianFibration_spectralFamily X W).1
  let v := nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)
  have : Quasicategory (fibre (correspondenceFamily.proj
      (Limits.pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (Limits.pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k))
      (moduleFamilyProj k)) v : SSet.{u + 1}) :=
    quasicategory_fibre (spectralFamily.proj X W) v
  exact isEquivalence_sectionsToFibre eq_moduleRoot _ _ _ _ _
    (identityPointsToDgPoints_algebra X W) (isCoCartesianFamily_moduleFamilyProj k).1
    (hasLiftingProperty_identityPointsToDgPoints X W)

end LanglandsTheory.SpectralFibre

end

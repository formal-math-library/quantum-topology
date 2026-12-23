import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityMirror.Proofs.TowerCount
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.OneTower
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.Uniform
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.TotalIndex.Proofs.Sphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.FirstHomologyOrder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.LargeCount

/-!
# As many towers as elements of the first homology

The number of towers modulo two is invariant, one on the 3-sphere, subadditive in surgery
triangles, blind to the orientation, and a positive surgery on a Seifert framed tube at least
multiplies it by the coefficient.  So it is the order of the first homology, and each structure of
a rational homology sphere has one tower.

## Main results

* `FurtherProofs.DInvariant.SurgeryCounts.towerCount_eq_firstHomologyOrder`
* `FurtherProofs.DInvariant.SurgeryCounts.holdsForGenericPath_infinity_equiv_laurent`
-/

open scoped Manifold ContDiff

open Set FloerTheory FurtherProofs.DInvariant.FloerTheory FloerTheory.LargeSurgery
  FurtherProofs.DInvariant.FloerTheory.LargeSurgery
  FurtherProofs.DInvariant.FloerTheory.MeridianDescent Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryCounts

/-- **As many towers as elements of the first homology.** -/
theorem towerCount_eq_firstHomologyOrder {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    towerCount M = firstHomologyOrder M.carrier :=
  count_eq_firstHomologyOrder towerCount_congr towerCount_sphere InfinityMirror.towerCount_neg
    (fun Y _ _ _ _ _ hY ho hu hc hN =>
      mul_towerCount_le Y hY ho hu exists_towerCount_eq_mul (fun a ha W hW => by
        obtain ⟨h₁, h₂⟩ := firstHomologyOrder_of_isSeifertMap hY ho hu hW
        exact ⟨h₂ (by omega), by rwa [Int.natAbs_natCast] at h₁⟩) hc hN)
    (fun Y N N' _ _ _ hY _ _ h h' => by
      have := hY.2.2.2.2.1
      exact towerCount_triangle Y N N' h h') hM

open _root_.HeegaardFloer _root_.FloerAnalysis _root_.FloerAnalysis.GradedTower
  _root_.FloerAnalysis.FlavourLevels Polynomial LaurentPolynomial in
/-- **One tower modulo two in each structure** of a rational homology sphere, on every diagram. -/
theorem holdsForGenericPath_infinity_equiv_laurent {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : IsRationalHomologySphere (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    D.HoldsForGenericPath fun J =>
      (∀ v, levelDifferential (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels
        (levelDifferential (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels v) = 0) ∧
      Nonempty (levelHomology (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) :=
  LargeSurgery.holdsForGenericPath_infinity_equiv_laurent hY
    (towerCount_eq_firstHomologyOrder (M := { carrier := Y, orientation := o }) hY) t D hg

end FurtherProofs.DInvariant.SurgeryCounts

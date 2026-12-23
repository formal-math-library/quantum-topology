import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.IntegralBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SignedLevels

/-!
# Rational towers on all diagrams of a rational homology sphere

At generic paths the signed counts square to zero and reduce to the counts modulo two, so the one
tower of `HF^∞` over the field with two elements alone makes `HF^∞` over `ℤ` one rational tower
on every diagram.  That is all the correction term over the integers needs of `HF^∞` for its
existence, uniqueness and inequalities; no odd prime enters.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.RationalTower.hasRationalTowers_of_two`: the towers from the
  prime two.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set Module HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.RationalTower

open _root_.FloerTheory _root_.FloerTheory.RationalTower

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Rational towers from the tower modulo two.** -/
theorem hasRationalTowers_of_two (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (htwo : ∀ D : AnalyticDiagram o, 0 < D.genus → D.HoldsForGenericPath fun J =>
      Nonempty (levelHomology (fun x y : D.spinGenerators t =>
        levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
          (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels
            ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹])) :
    HasRationalTowers o t := by
  intro D hg or
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (CorrectionTerm.holdsForGenericPath_signedLevels hY hg t) (htwo D hg))
    fun J ⟨hJ, he⟩ M hM => ?_
  obtain ⟨hsq, hred⟩ := hJ or
  have H := isGradedBy_integralCoefficients or J hM
    (RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t))
  rw [← hred] at he
  obtain ⟨e⟩ := he
  refine IsRationalTower.of_folded_two H hsq
    (finrank_ker_folded_of_equiv_laurent (CorrectionTerm.isGradedBy_castTwo H) (fun v => ?_) e)
  obtain ⟨u, rfl⟩ := reduceModulo_surjective 2 v
  rw [foldedDifferential_reduceModulo H, foldedDifferential_reduceModulo H,
    foldedDifferential_foldedDifferential H hsq, map_zero]

end FurtherProofs.DInvariant.FloerTheory.RationalTower

end

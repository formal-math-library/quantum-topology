import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.IntegralBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SignedLevels

/-!
# `HF^∞` over the integers on all diagrams of a rational homology sphere

The signed counts square to zero at generic paths, so `HF^∞` over `ℤ` is one tower once at a
generic path the folded complexes modulo all primes have homology of dimension one.  The primes
share the path: the neighbourhood in a generic property is open, so infinitely many such
properties need not hold together.  Modulo two the signed counts are the counts, so that prime
asks for the tower of `HF^∞` over the field with two elements alone.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.hasInfinityTowers_of_forall_prime`: from every prime.
* `FurtherProofs.DInvariant.FloerTheory.hasInfinityTowers_of_two_of_odd_primes`: from the tower
  modulo two and the odd primes.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set Module HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **One tower over `ℤ` from every prime**: on a rational homology sphere `HF^∞` of every diagram
is `ℤ[T, T⁻¹]` once, at generic paths, the folded complex modulo each prime has homology of
dimension one. -/
theorem hasInfinityTowers_of_forall_prime (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hq : ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations,
      D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
        finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y n =>
            (integralCoefficients or J (D.spinGenerators t) x y n : ZMod q))) =
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y n =>
            (integralCoefficients or J (D.spinGenerators t) x y n : ZMod q))) + 1) :
    HasInfinityTowers o t := by
  intro D hg or
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨M, hM'⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have hM := hM' (D.spinGenerators t)
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t)
  exact AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (CorrectionTerm.holdsForGenericPath_signedLevels hY hg t)
    (hq D hg or))
    fun J ⟨hJ, hp⟩ => nonempty_infinityHomology_equiv_laurent or J hM h0 (hJ or).1 hp

/-- **One tower over `ℤ` from the tower modulo two and the odd primes.** -/
theorem hasInfinityTowers_of_two_of_odd_primes (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (htwo : ∀ D : AnalyticDiagram o, 0 < D.genus → D.HoldsForGenericPath fun J =>
      Nonempty (levelHomology (fun x y : D.spinGenerators t =>
        levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
          (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels
            ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]))
    (hodd : ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations,
      D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime → q ≠ 2 →
        finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y n =>
            (integralCoefficients or J (D.spinGenerators t) x y n : ZMod q))) =
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y n =>
            (integralCoefficients or J (D.spinGenerators t) x y n : ZMod q))) + 1) :
    HasInfinityTowers o t := by
  refine hasInfinityTowers_of_forall_prime hY fun D hg or => ?_
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨M, hM'⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have hM := hM' (D.spinGenerators t)
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t)
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticDiagram.holdsForGenericPath_and
      (CorrectionTerm.holdsForGenericPath_signedLevels hY hg t) (htwo D hg)) (hodd D hg or))
    fun J ⟨⟨hJ, he⟩, hp⟩ q hq => ?_
  obtain rfl | h := eq_or_ne q 2
  swap
  · exact hp q hq h
  obtain ⟨hsq, hred⟩ := hJ or
  have hZ := isGradedBy_integralCoefficients or J hM h0
  rw [← hred] at he
  obtain ⟨e⟩ := he
  refine finrank_ker_folded_of_equiv_laurent (CorrectionTerm.isGradedBy_castTwo hZ)
    (fun v => ?_) e
  obtain ⟨u, rfl⟩ := reduceModulo_surjective 2 v
  rw [foldedDifferential_reduceModulo hZ, foldedDifferential_reduceModulo hZ,
    foldedDifferential_foldedDifferential hZ hsq, map_zero]

end FurtherProofs.DInvariant.FloerTheory

end

/-
The sandwich of involutive correction terms on a diagram of a rational homology sphere.
-/
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.Involutive.Levels
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading

/-!
# The sandwich on a diagram

On a diagram of a rational homology sphere the relative grading is by the integers and the
generators are finite, so the sandwich of correction terms follows for each homotopy involution of
`CF⁻(D, s)` once, for a generic path, the differential of `CF^∞` squares to zero and `HF^∞` is a
copy of the Laurent polynomials.

## Main result

* `HeegaardFloer.InvolutiveCone.holdsForMinusComplex_sandwich`.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Polynomial

namespace HeegaardFloer.InvolutiveCone

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- Multiplication by the units in `U` makes a copy of the Laurent polynomials one copy of the
localisation at the variable. -/
theorem nonempty_equiv_localization :
    Nonempty ((ZMod 2)[T;T⁻¹] ≃ₗ[(ZMod 2)[X]] (Localization (Submonoid.powers (Polynomial.X : (ZMod
        2)[X])))) :=
  ⟨(IsLocalization.algEquiv (Submonoid.powers (X : (ZMod 2)[X])) (ZMod 2)[T;T⁻¹] (Localization
      (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))).toLinearEquiv⟩

/-- **The sandwich for a diagram, from `∂∞ ∂∞ = 0` and `HF^∞ = F[U, U⁻¹]`.** -/
theorem holdsForMinusComplex_sandwich (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (hJ : D.HoldsForGenericPath fun J =>
      levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
          (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels ∘ₗ
        levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
          (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels = 0 ∧
      Nonempty (levelHomology (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
          (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹])) :
    D.HoldsForMinusComplex s fun U δ gr => ∀ (c : ℚ) ι,
      Involutive.IsHomotopyInvolution U δ gr ι →
        (Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
            (Involutive.Localized U δ ι) ∧
          Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod
              2)[X]))) (Involutive.Localized U δ ι) = 2 ∧
          Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod
              2)[X]))) ↥(Involutive.qLocalized U δ ι) ∧
          Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod
              2)[X]))) ↥(Involutive.qLocalized U δ ι) = 1 ∧
          Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod
              2)[X]))) (Involutive.Localized U δ ι ⧸ Involutive.qLocalized U δ ι) ∧
          Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod
              2)[X]))) (Involutive.Localized U δ ι ⧸ Involutive.qLocalized U δ ι) = 1) ∧
        ∃ dl d du : ℚ,
          Involutive.IsLowerCorrectionTerm U δ gr ι c dl ∧
          IsCorrectionTerm U δ gr c d ∧
          Involutive.IsUpperCorrectionTerm U δ gr ι c du ∧
          dl ≤ d ∧ d ≤ du := by
  have h0 := FloerAnalysis.RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators s)
  obtain ⟨M₀, hM₀⟩ := FloerAnalysis.RationalGrading.exists_isRelativeGrading hY D hg
  have : Finite D.Generator := FloerAnalysis.AnalyticBridge.finite_generator D
  obtain ⟨W, hW, hcW, S, hS, hdS, hP⟩ := hJ
  refine ⟨FloerAnalysis.RationalGrading.isAdmissibleFor hY D _ s,
    W, hW, hcW, S, hS, hdS, fun J hmem => ⟨⟨M₀, hM₀ _⟩, fun M hM c ι hι => ?_⟩⟩
  obtain ⟨hsq, ⟨e⟩⟩ := hP J hmem
  obtain ⟨e'⟩ := nonempty_equiv_localization
  rw [h0] at hι ⊢
  exact sandwich_levels hsq (FloerAnalysis.GradedTower.isGradedBy_levelCount _ hM h0)
    ⟨e.trans e'⟩ hι c

end HeegaardFloer.InvolutiveCone

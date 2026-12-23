import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTermInvariance.Proofs.MonotoneOfKnots
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.KnotInputs

/-!
# Invariance under rational homology cobordism from its inputs

The statement follows from one tower of `HF^∞` over the integers and from what the bound for
negative definite fillings asks of single knots.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.correctionTerm_eq_of_rationalHomologyCobordism_of_inputs`:
  the statement from these inputs. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open CategoryTheory AlgebraicTopology HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance

open FurtherProofs.DInvariant

/-- **The statement from its inputs.** -/
theorem correctionTerm_eq_of_rationalHomologyCobordism_of_inputs
    {ord : BordismB.ClosedOrientedManifold 3 → ℕ} (hrev : ∀ M, ord M.reverse = ord M)
    (hZ : KnotInputs integralCorrectionTerms ord)
    (hinf : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      ∀ D : AnalyticDiagram M.orientation, 0 < D.genus → (∀ f, D.IsAdmissibleFor f t) →
        letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
        let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
          D.spinGenerators t
        ∀ or : D.Orientations, D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]))
    (Y₁ : Type) [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁] [ConnectedSpace Y₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
    (Y₂ : Type) [TopologicalSpace Y₂] [T2Space Y₂] [CompactSpace Y₂] [ConnectedSpace Y₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
    (hY₁ : Manifold3.IsRationalHomologySphere (𝓡 3) Y₁)
    (hY₂ : Manifold3.IsRationalHomologySphere (𝓡 3) Y₂)
    (o₁ : Manifold.Orientation (𝓡 3) Y₁) (o₂ : Manifold.Orientation (𝓡 3) Y₂)
    (t₁ : Manifold.VectorFieldClass (𝓡 3) Y₁) (t₂ : Manifold.VectorFieldClass (𝓡 3) Y₂)
    (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (oW : Manifold.Orientation (𝓡∂ 4) W) (j : C(Y₁ ⊕ Y₂, W))
    (hW : Manifold.IsOrientedCobordism o₁ o₂ oW j)
    (h₁ : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom (j.comp ⟨Sum.inl, continuous_inl⟩))))
    (h₂ : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom (j.comp ⟨Sum.inr, continuous_inr⟩))))
    (s : SpinCStructure oW) (hs₁ : RestrictsTo o₁ (j ∘ Sum.inl) s t₁)
    (hs₂ : RestrictsTo o₂ (j ∘ Sum.inr) s t₂) :
    (∀ D : AnalyticDiagram o₁, 0 < D.genus → (∀ f, D.IsAdmissibleFor f t₁) →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
        D.spinGenerators t₁
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])) ∧
    (∀ D : AnalyticDiagram o₂, 0 < D.genus → (∀ f, D.IsAdmissibleFor f t₂) →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
        D.spinGenerators t₂
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])) ∧
    (∃! d₁, IsCorrectionTerm o₁ t₁ d₁) ∧ (∃! d₂, IsCorrectionTerm o₂ t₂ d₂) ∧
      ∀ d₁ d₂, IsCorrectionTerm o₁ t₁ d₁ → IsCorrectionTerm o₂ t₂ d₂ → d₁ = d₂ :=
  eq_of_inputs hY₁ hY₂ hW h₁ s hs₁ hs₂ hinf hZ.existsUnique
    (isMonotone_of_knots ord hrev (fun M t hM => (hZ.existsUnique M t hM).exists) hZ.upsideDown hZ.rise
      hZ.keep hZ.oneTwo)

end FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance

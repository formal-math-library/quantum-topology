import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.EqualBottoms
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs

/-!
# The correction term from its inputs

Ozsváth and Szabó's theorem that the correction term is a well-defined invariant of a rational
homology sphere with a `Spin^c` structure follows once `HF^∞` of a rational homology sphere is
`ℤ[U, U⁻¹]`.  An absolute grading exists, two gradings agree and the steps between stages match
the plus homologies, so the bottoms on any two diagrams are equal, and the other clauses, on
torsion classes, diagrams, orientations, pieces, diffeomorphisms and the value on the sphere,
follow.

## See more

* P. Ozsváth, Z. Szabó (2003), the paper on absolute gradings, Adv. Math. 173.

## Main result

* `FurtherProofs.DInvariant.FloerTheory.correctionTerm_wellDefined_of_inputs`: the theorem from this
  fact. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

/-- **The correction term is well defined**, granted the towers of `HF^∞`. -/
theorem correctionTerm_wellDefined_of_inputs
    (hinf : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y), Manifold3.IsRationalHomologySphere (𝓡 3) Y →
      ∀ t, HasInfinityTowers o t)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) :
    (∀ s : Manifold.VectorFieldClass (𝓡 3) Y, HasTorsionChernClass o s) ∧
    (∃ deg : DegreeFamily, IsAbsoluteGrading deg) ∧
    (∀ deg deg' : DegreeFamily, IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ (D : AnalyticDiagram o) (t : Manifold.VectorFieldClass (𝓡 3) Y), 0 < D.genus →
        let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) := D.spinGenerators t
        ∀ x ∈ G, deg D x = deg' D x) ∧
    (∀ t : Manifold.VectorFieldClass (𝓡 3) Y,
      (∃ D : AnalyticDiagram o, 0 < D.genus ∧ (∀ f, D.IsAdmissibleFor f t)) ∧
      ∃ d : ℚ, (∀ d', IsCorrectionTerm o t d' ↔ d' = d) ∧
        ∀ deg : DegreeFamily, IsAbsoluteGrading deg → ∀ D : AnalyticDiagram o, 0 < D.genus →
          (∀ f, D.IsAdmissibleFor f t) → Nonempty D.Orientations ∧
          letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
          let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) := D.spinGenerators t
          ∀ or : D.Orientations, D.HoldsForGenericPath fun
            (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
            Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) ∧
            ∃ (M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ)
              (hM : D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0) (a : ℚ),
              IsLiftedGrading deg D t M a ∧
              let piece := plusPiece or J G ⟨M, hM⟩
              let pieceInfinity := infinityPiece or J G ⟨M, hM⟩
              DirectSum.IsInternal piece ∧
              (∀ k g, g ∈ piece k → (Polynomial.X : ℤ[X]) • g ∈ piece (k - 2)) ∧
              (∃ k₀, ∀ k < k₀, piece k = ⊥) ∧
              (∃ k₁, ∀ k ≥ k₁, (∀ g ∈ piece k, ∃ h ∈ pieceInfinity k, MapsToPlus or J G h g) ∧
                ∀ h ∈ pieceInfinity k, MapsToPlus or J G h 0 → h = 0) ∧
              IsTowerBottom or J t d) ∧
    (∀ (Y' : Type) [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y'] [ConnectedSpace Y']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
      (o' : Manifold.Orientation (𝓡 3) Y') (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
      (t : Manifold.VectorFieldClass (𝓡 3) Y) (t' : Manifold.VectorFieldClass (𝓡 3) Y') (d : ℚ),
      o.Preserves o' f → IsCarriedBy f t t' →
        (IsCorrectionTerm o t d ↔ IsCorrectionTerm o' t' d)) ∧
    ∀ (deg : DegreeFamily)
      (o₀ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (D : AnalyticDiagram o₀) (t₀), IsAbsoluteGrading deg → 0 < D.genus →
      (∀ f, D.IsAdmissibleFor f t₀) → Nonempty D.Orientations ∧
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) := D.spinGenerators t₀
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (plusHomology or J G ≃ₗ[ℤ[X]]
          ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])}) ∧
        ∃ (M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ)
          (hM : D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0) (a : ℚ),
          IsLiftedGrading deg D t₀ M a ∧
          IsLeast {q : ℚ | ∃ (k : ℤ) (g : plusHomology or J G),
            g ∈ plusPiece or J G ⟨M, hM⟩ k ∧ g ≠ 0 ∧ q = k + a} 0 := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  obtain ⟨deg₀, hdeg₀⟩ := TorsionNonvanishing.exists_isAbsoluteGrading
  have heq : ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
      (o : Manifold.Orientation (𝓡 3) Z), Manifold3.IsRationalHomologySphere (𝓡 3) Z →
      ∀ t, HaveEqualBottoms o t := fun {Z} _ _ _ _ _ o hZ t => by
    have : ConnectedSpace Z := hZ.2.2.2.2.1
    exact CorrectionTerm.haveEqualBottoms_of_stageSteps hZ ((hinf o hZ t).hasRationalTowers hZ)
      fun _ _ h => haveMatchedHomologies_of_step h
  have hsphere : HasSphereInvariance := by
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
    exact hasSphereInvariance_of_stageSteps fun _ _ _ _ h => haveMatchedHomologies_of_step h
  have hagree : ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
      (o : Manifold.Orientation (𝓡 3) Z), Manifold3.IsRationalHomologySphere (𝓡 3) Z →
      ∀ (t : Manifold.VectorFieldClass (𝓡 3) Z) (deg deg' : DegreeFamily),
        IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
        ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ x ∈ D.spinGenerators t, deg D x = deg' D x :=
    fun o hZ t _ _ h h' D hg => GradingAgreement.agree_of_isAbsoluteGrading o hZ t h h' D hg
  refine ⟨hasTorsionChernClass_of_isRationalHomologySphere o hY, ⟨deg₀, hdeg₀⟩,
    fun deg deg' h h' D t hg => hagree o hY t deg deg' h h' D hg, fun t => ⟨?_, ?_⟩,
    fun Y' _ _ _ _ _ _ o' f t t' d hf hs => CorrectionTerm.isCorrectionTerm_iff_of_diffeomorph
        hY f hf hs,
    fun deg o₀ D t₀ hdeg hg _ => ⟨D.nonempty_orientations, fun or =>
      sphere_normalisation hsphere (fun o t => (hinf o hS t).hasRationalTowers hS)
        (fun o => heq o hS) (fun o => hagree o hS) deg o₀ D t₀ hdeg hg or⟩⟩
  · obtain ⟨D, hg, hadm⟩ := RationalGrading.exists_diagram o hY
    exact ⟨D, hg, fun f => hadm f t⟩
  obtain ⟨d, hd, hall⟩ := existsUnique_isCorrectionTerm hY ⟨deg₀, hdeg₀⟩
    ((hinf o hY t).hasRationalTowers hY)
    (heq o hY t) (hagree o hY t)
  refine ⟨d, hd, fun deg hdeg D hg _ => ⟨D.nonempty_orientations, fun or =>
    AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
      (hinf o hY t D hg or) (hall ⟨deg, hdeg⟩ D hg or)) fun J ⟨he, hJ⟩ => ?_⟩⟩
  obtain ⟨M, hM, a, hMa, h₁, h₂, h₃, h₄, -⟩ := exists_lift_properties hY ⟨deg, hdeg⟩ hJ.2.1 hJ.1
  exact ⟨he, M, hM, a, hMa, h₁, h₂, h₃, h₄, hJ.2.isTowerBottom fun deg deg' h h' =>
    hagree o hY t deg deg' h h' D hg⟩

end FurtherProofs.DInvariant.FloerTheory

end

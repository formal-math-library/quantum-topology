/-
Absolute gradings are the degree of a family of models.
-/
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus

/-!
# Absolute gradings and the degree of the models

The degree of a family of models, read on the pointed diagrams of diagrams with analytic data, is an
absolute grading.  Absolute gradings agree on rational homology spheres, so they are this degree
there.

## Main results

* `FurtherProofs.FloerNaturality.isAbsoluteGrading_gradingFamily`: the degree of the models.
* `FurtherProofs.FloerNaturality.eq_modelDegree_of_isAbsoluteGrading`: all absolute gradings.
-/

open HeegaardFloer FloerAnalysis
open FurtherProofs.DInvariant.FloerTheory FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.AnalyticBridge (pointed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {t : Manifold.VectorFieldClass (𝓡 3) Y}
  {J : D.StructurePath}

/-- The degrees of the zero class are those of another class up to integers. -/
theorem hasPlusDegree_zero_iff {deg : DegreeFamily} {g : D.homology J .plus (D.spinGenerators t)}
    (hg : g ≠ 0) {q : ℚ} (hq : HasPlusDegree deg D t J q g) (r : ℚ) :
    HasPlusDegree deg D t J r 0 ↔ ∃ j : ℤ, r = q + j := by
  obtain ⟨M, a, k, hM, -, rfl⟩ := hq
  obtain ⟨x, hx⟩ := nonempty_of_ne_zero hg
  have e := hM.2 x hx
  constructor
  · rintro ⟨M', a', k', hM', -, rfl⟩
    have e' := hM'.2 x hx
    exact ⟨k' - M' x - k + M x, by push_cast; linarith⟩
  · rintro ⟨j, rfl⟩
    exact ⟨M, a, k + j, hM, AddSubgroup.zero_mem _, by push_cast; ring⟩

variable {Ms : GradingModels} (h : IsGradingFamily Ms)
include h

/-- **The degree of a family of models** is an absolute grading. -/
theorem isAbsoluteGrading_gradingFamily : IsAbsoluteGrading (gradingFamily (modelDegree Ms)) := by
  have hδ := isMoveDegree_modelDegree h
  have htwo := hasTwoHandleLaw_modelDegree h
  have key : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
      (x : D.Generator), gradingFamily (modelDegree Ms) D x = modelDegree Ms (pointed D hd) x :=
    fun D hd x => gradingFamily_eq _ D hd x
  refine Supplements.isAbsoluteGrading_of_hasInvariantDegrees
    (fun D t hg ht =>
      have hd : 0 < D.genus + 1 - 1 := by omega
      exists_isLiftedGrading_of_isGradedSet hδ ht (fun x _ => key D hd x)
        (isGradedSet_spinGenerators ht D hd))
    (fun Φ t t' D D' hΦ hc ht hg hg' hD hD' => ?_)
    (fun D t hg hD => holdsForGenericPath_hasPlusBottomZero hδ (hasSingleGeneratorValue hδ)
      (fun D hd x _ => key D hd x) D t hg hD) ⟨?_, ?_⟩
  · have hd : 0 < D.genus + 1 - 1 := by omega
    have hd' : 0 < D'.genus + 1 - 1 := by omega
    have hgr := isGradedSet_spinGenerators ht D hd
    obtain ⟨M, a, hM⟩ := exists_isLiftedGrading_of_isGradedSet hδ ht (fun x _ => key D hd x) hgr
    refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
      (TorsionNonvanishing.hasNonzeroPlus D t ht hg hD)
        (holdsForGenericPath_exists_equiv_hasPlusDegree_iff hδ hΦ hc ht D D' hd hd'
          (fun x _ => key D hd x) (fun x _ => key D' hd' x) hD hD')) fun J hJ => ?_
    obtain ⟨⟨g₀, h₀⟩, hJ⟩ := hJ
    obtain ⟨g, q, hg₀, hq⟩ := exists_ne_zero_hasPlusDegree
      (gradingIndeterminacy_eq_zero_of_isGradedSet hgr) hM h₀
    refine AnalyticDiagram.holdsForGenericPath_mono hJ fun J' ⟨φ, hφ⟩ => ⟨φ, fun r g' => ?_⟩
    obtain rfl | h' := eq_or_ne g' 0
    · rw [map_zero, hasPlusDegree_zero_iff hg₀ hq,
        hasPlusDegree_zero_iff (mt φ.map_eq_zero_iff.1 hg₀) ((hφ q g hg₀).1 hq)]
    · exact hφ r g' h'
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ D D' t t' e h₁ c n x y θ p ψ r F ht ht' hx hy hg hlow hc hp
      htri hθ hF hr
    have hd : 0 < D.genus + 1 - 1 := by omega
    have hd' : 0 < D'.genus + 1 - 1 := by omega
    rw [key D hd, key D' hd']
    exact sub_eq_triangleDegree hδ htwo D D' hd hd' e h₁ c n x y θ p ψ r F
      (isTorsionAt_of_mem_spinGenerators ht D hd hx)
      (isTorsionAt_of_mem_spinGenerators ht' D' hd' hy) hlow hc hp htri hθ hF hr
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ D D' t t' f a b x x₁ x₂ θ₁ θ₂ ht ht' hg hsum hx hx₁ hx₂ hne
      hθ h₁ h₂
    have hd : 0 < D.genus + 1 - 1 := by omega
    have hd' : 0 < D'.genus + 1 - 1 := by have := hsum.1; omega
    rw [key D hd, key D' hd', key D' hd']
    exact hasOneHandleLaw hδ htwo D D' hd hd' f a b x x₁ x₂ θ₁ θ₂ hsum
      (isTorsionAt_of_mem_spinGenerators ht D hd hx)
      (isTorsionAt_of_mem_spinGenerators ht' D' hd' hx₁)
      (isTorsionAt_of_mem_spinGenerators ht' D' hd' hx₂) hne hθ h₁ h₂

/-- **Absolute gradings** are the degree of the models. -/
theorem eq_modelDegree_of_isAbsoluteGrading {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hd : 0 < D.genus + 1 - 1) {x : D.Generator}
    (hx : x ∈ D.spinGenerators t) : deg D x = modelDegree Ms (pointed D hd) x :=
  (GradingAgreement.agree_of_isAbsoluteGrading o hY t hdeg (isAbsoluteGrading_gradingFamily h) D
    (by omega) x hx).trans (gradingFamily_eq _ D hd x)

end FurtherProofs.FloerNaturality

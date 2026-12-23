/-
The Chern form of the line bundle of theta functions on a quotient glued from charts.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.PointRatios
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic
import Canon.Lemmas.FurtherProofs.ThetaMetric.Generators

/-!
# The Chern form of the line bundle of theta functions

A line bundle with sections whose ratios are those of theta functions has the metric of the lengths
of theta functions.  On a scheme glued from the quotients of charts these ratios are functions on
the charts.

## Main results

* `ThetaMetric.IsThetaLength.hasChernForm`: line bundles on any scheme.
* `ThetaMetric.IsThetaLength.hasChernForm_quotient`: line bundles on a quotient.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory FlatConnection LaszloRoute LaszloTheta QuantumRep.SUn
open QuotientCharts Scheme.Modules StatementNotions StatementNotions.SchemePoints UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

namespace ThetaMetric

variable {g N n q r : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {xs : Fin q → ℍ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  {π G : Type} [Group π] [Group G] {U : Set (π →* G)} {R : U → Rep g N} {p : U → M}
  {J : ∀ y : M, TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y}
  {w : (y : M) → TangentSpace 𝓘(ℝ, F) y [⋀^Fin 2]→L[ℝ] ℝ} {f : (Fin q → Fin r → ℂ) → M → ℝ}

/-- **The line bundle of the theta functions.** -/
theorem IsThetaLength.hasChernForm {X : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X}
    {L : X.left.Modules} (hf : IsThetaLength h n xs R p J w f) (hp : Function.Surjective p)
    (hL : L.IsInvertible) (hJ : IsComplexStructure 𝓘(ℝ, F) j J) {ι : Type}
    {lam : ι → Fin q → Fin r → ℂ} (hlam : ∀ i, IsGoodCovector (mirrorMarking h) n xs (lam i))
    {W : ι → X.left.Opens} {s : ∀ i, Γ(L, W i)} (hs : ∀ i, IsGenerator L (s i))
    (hW : ∀ φ, ∃ i, p φ ∈ pointsOver j (W i))
    (hker : ∀ i φ, p φ ∈ pointsOver j (W i) →
      (sectionEquations (mirrorMarking h) (R φ).value n xs (lam i)).ker = ⊥)
    (hdet : ∀ i k (O : X.left.Opens) (hi : O ≤ W i) (hk : O ≤ W k) (f : Γ(X.left, O)),
      f • L.res hi (s i) = L.res hk (s k) → ∀ φ, p φ ∈ pointsOver j O →
        ∃ B : Module.End ℂ (Fin q → Fin N → ℂ),
          B ∘ₗ sectionEquations (mirrorMarking h) (R φ).value n xs (lam i) =
            sectionEquations (mirrorMarking h) (R φ).value n xs (lam k) ∧
          regularFunction j f (p φ) = LinearMap.det B) :
    HasChernForm 𝓘(ℝ, F) j L w := by
  refine hasChernForm_of_generators hL hJ hs (hp.forall.2 hW) (a := fun i => f (lam i))
    (fun i k O hi hk g hg => hp.forall.2 fun φ hφ => ?_) fun i => hp.forall.2 fun φ hφ =>
      hf.eq_extDeriv (hlam i) (hker i φ hφ)
  obtain ⟨B, hB, hgB⟩ := hdet i k O hi hk g hg φ hφ
  rw [hgB]
  exact hf.eq_mul (hlam i) (hlam k) (hker i φ fun _ hy => hi (hφ hy)) hB

/-- **The line bundle of the theta functions on a quotient**, for covectors that give the charts and
their ratios. -/
theorem IsThetaLength.hasChernForm_quotient (hf : IsThetaLength h n xs R p J w f)
    (hp : Function.Surjective p) {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Y : Type*} [Category Y]
    {S : Y ⥤ Over (Spec (CommRingCat.of ℂ))} {ι : Type} {A : QuotientCharts H S ι}
    [∀ i, Algebra.FiniteType ℂ (A.B i)] {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    (Q : A.Quotient) {j : M → analyticPoints Q.pt} (hJ : IsComplexStructure 𝓘(ℝ, F) j J)
    {l : ι → Fin q → Fin r → ℂ} (hl : ∀ i, IsGoodCovector (mirrorMarking h) n xs (l i))
    (hker : ∀ φ i, (sectionEquations (mirrorMarking h) (R φ).value n xs (l i)).ker = ⊥ ↔
      ∃ b, Q.point i b = j (p φ))
    (hdet : ∀ φ i k b (B : Module.End ℂ (Fin q → Fin N → ℂ)), Q.point i b = j (p φ) →
      B ∘ₗ sectionEquations (mirrorMarking h) (R φ).value n xs (l i) =
        sectionEquations (mirrorMarking h) (R φ).value n xs (l k) → b (A.ratio i k) = B.det)
    {L : Q.pt.left.Modules} [L.IsQuasicoherent] (hL : L.IsInvertible) {σ : ι → Γ(L, ⊤)}
    (hσ : ∀ i, (nonvanishingLocus L (σ i) : Set Q.pt.left) = Set.range (Q.chart i).left)
    (hratio : ∀ i k, Q.pull L (σ k) (A.obj i) = ratioFunction A i k • Q.pull L (σ i) (A.obj i)) :
    HasChernForm 𝓘(ℝ, F) j L w := by
  have hmem (φ i) : (∃ b, Q.point i b = j (p φ)) ↔
      p φ ∈ pointsOver j (nonvanishingLocus L (σ i)) := by
    rw [Q.exists_point_eq_iff hμ, ← hσ]
    exact mem_pointsIn_iff.symm
  refine hf.hasChernForm hp hL hJ hl (fun i => isGenerator_res_nonvanishingLocus hL (σ i))
    (fun φ => ?_) (fun i φ hφ => (hker φ i).2 ((hmem φ i).2 hφ)) fun i k O hi hk a ha φ hφ => ?_
  · obtain ⟨i, hi⟩ := Q.exists_mem_range (basePoint (j (p φ)))
    exact ⟨i, (hmem φ i).1 ((Q.exists_point_eq_iff hμ).2 hi)⟩
  · obtain ⟨b, hb⟩ := (hmem φ i).2 fun _ hy => hi (hφ hy)
    obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective _ ((hker φ i).2 ⟨b, hb⟩)
    have hB : (sectionEquations (mirrorMarking h) (R φ).value n xs (l k) ∘ₗ G) ∘ₗ
        sectionEquations (mirrorMarking h) (R φ).value n xs (l i) =
          sectionEquations (mirrorMarking h) (R φ).value n xs (l k) := by
      rw [LinearMap.comp_assoc, hG, LinearMap.comp_id]
    refine ⟨_, hB, ?_⟩
    rw [← hdet φ i k b _ hb hB, regularFunction, ← hb]
    have h₁ := (isGenerator_res_nonvanishingLocus hL (σ i)).res hi
    rw [res_res] at ha h₁
    rw [res_res] at ha
    exact Q.evalOrZero_point_eq hL (hratio i k) h₁ ha (hb ▸ hφ)

end ThetaMetric

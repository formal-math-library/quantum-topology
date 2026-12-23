import Canon.Lemmas.FloerApplications.Signs.OrbitEndSign
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitEvalPair
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Proofs.OrbitSquare

/-!
# The ends of the orbit space of a pointed diagram

Let every disc of index one and of index two of a path of the data be regular.  In the orbit space
of a class of index two a half line that breaks into two rigid orbits runs, far out, in the
direction of minus the product of their signs, so the products over the broken pairs add up to
zero (Ozsváth and Szabó, proof of Theorem 4.1).

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.eventually_isDirectedAt_of_isRegularDisc`: the
  direction at a broken pair.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton

open FloerAnalysis FloerAnalysis.TR

open FloerAnalysis.MinusDifferential (BrokenPair)

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x z : D.Generator} {χ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 z.1}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}

/-- **The direction at a broken pair.**  At a path with regular discs a half line of orbits of a
class of index two that breaks into two rigid orbits runs in the direction of minus the product
of their signs. -/
theorem eventually_isDirectedAt_of_isRegularDisc {W : Type*} [MetricSpace W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsEmbedding e)
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J)
    (hreg : ∀ (a b : D.Generator) (u : C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface D.d)), IsDisc A ⟨J, hJ⟩ a b u → (∃ q q', u q ≠ u q') →
      IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 b.1 u)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    (b : BrokenPair D J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (hw₁ : w₁ ∈ b.2.2.2.1.1) (hw₂ : w₂ ∈ b.2.2.2.2.1)
    (γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D)
      x.1 z.1 χ) :
    letI := he.comapMetricSpace e
    ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
    (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D)
        (upperTorus D) x.1 z.1 χ,
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D)
        x.1 z.1 χ u = γ t ∧
      GLUB.IsNearBroken (GLUB.stripCurve e w₁) (GLUB.stripCurve e w₂) ε
        (GLUB.stripCurve e u.1)) →
    ∀ᶠ t in atTop, GLUB.IsDirectedAt
      {c | IsPositiveCoordinate (x := x) (y := z) o J χ c} γ
      (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
        o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1)) t := by
  intro hc hi hnear
  -- the direction, refuted: eliminating into `False` keeps the cases cheap
  by_contra hbad
  obtain ⟨-, hm₁⟩ := GLUB.eq_setOf_isTranslate b.2.2.2.1.2 hw₁
  obtain ⟨-, hm₂⟩ := GLUB.eq_setOf_isTranslate b.2.2.2.2.2 hw₂
  have hne : ∀ {a c : D.Generator}
      {ψ : WhitneyClass (lowerTorus D) (upperTorus D) a.1 c.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) a.1 c.1 ψ,
        ∃ q q', u q ≠ u q' := by
    intro a c ψ μ h h0 u hu
    obtain ⟨-, hw, hψ, -⟩ := hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      a.2 h h0 hw hψ
  have hreg' : ∀ {a c : D.Generator}
      {ψ : WhitneyClass (lowerTorus D) (upperTorus D) a.1 c.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) a.1 c.1 ψ,
        IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 c.1 u := fun {a c _ _} h h0 u hu =>
    hreg a c u (mem_moduliSpace_iff_isDisc.1 hu).1 (hne h h0 u hu)
  have hC := (isOrientingFamily_positiveCoordinates_of_isRegularDisc A he o hp hp' hJ (h𝒥 J hJ)
    hμ (hreg' hμ two_ne_zero)).1
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  have hscaled := fun c (hc : c ∈ Icc (0 : ℝ) 1) =>
    h𝒥 _ (A.toNearlySymmetricData.isPath_scaledPath hJ hc)
  have hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := D.d) (X := SymmetricProductSpace D.Surface D.d) J ▸
      hscaled 0 (left_mem_Icc.2 zero_le_one)
  have hS := isOrbitSetting_of_isPath (F := F) (χ := χ) A hp hp' hF hJ
  have hu₁ := diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o hJ (x := x) (y := b.1) b.2.1.2
    (hreg' b.2.1.2 one_ne_zero) b.2.2.2.1.2
  have hu₂ := diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o hJ (x := b.1) (y := z)
    b.2.2.1.2.1 (hreg' b.2.2.1.2.1 one_ne_zero) b.2.2.2.2.2
  obtain ⟨Kj, hW, Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, R', r, P₁, P₂, p₁, p₂, ℓ₁, ℓ₂, hP, hs₁,
      hs₂, ⟨k₁, hk₁, hv₁⟩, k₂, hk₂, hv₂⟩ :=
    exists_isEvalPair A he h𝒥 o hp hp' hJ b.2.1.2 b.2.2.1.2.1 hm₁ hm₂
      (hreg' b.2.1.2 one_ne_zero _ hm₁) (hreg' b.2.2.1.2.1 one_ne_zero _ hm₂) b.2.2.2.1.2
      b.2.2.2.2.2 hw₁ hw₂
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hglue := GLUA.isGluable_of_isRegularDisc A (J := ⟨J, hJ⟩) hp hp'
    (hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A))
    (fun a c v hv => hasSmoothDiscs A a c ⟨J, hJ⟩ v hv) Topology.IsEmbedding.id b.2.1.2
    b.2.2.1.2.1 b.2.2.1.2.2 hm₁ hm₂ (hreg' b.2.1.2 one_ne_zero _ hm₁)
    (hreg' b.2.2.1.2.1 one_ne_zero _ hm₂)
  exact hbad <| hP.eventually_isDirectedAt (a := x) (a' := b.1) (a'' := z) (F := F) hI
    (h𝒥 J hJ) hscaled
    hS hm₁.2.choose_spec.1 hm₂.2.choose_spec.1 b.2.2.1.2.2 hs₁ hs₂ hu₁ hu₂ hk₁ hv₁ hk₂ hv₂
    hC hglue hc hi fun ε hε => (hnear ε hε).mono
      fun t ⟨u, hu, s, s', δ, hδ, hs, hdist⟩ => ⟨u, hu, s, s', δ, hδ, hs, fun σ τ =>
        (congrArg (dist _) (apply_ite e _ _ _)).trans_le (hdist σ τ)⟩

end FurtherProofs.DInvariant.FarFloer.Signs

end

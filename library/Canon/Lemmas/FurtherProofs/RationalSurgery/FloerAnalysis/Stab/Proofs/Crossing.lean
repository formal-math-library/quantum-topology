/-
Invariance under stabilisation passes across a circle by two handleslides.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.PointInvariance

/-!
# Invariance across a circle

When near a point of an upper circle every region is that of one of two points whose
stabilisations differ by handleslides through an admissible diagram, invariance under
stabilisation at one of these points gives it at the other, so it passes across the circle.

## Main definitions

* `FloerAnalysis.Stab.HasHandleslideInvariance`: what is used about handleslides.

## Main results

* `FloerAnalysis.Stab.exists_nhds_of_regions`: a property of the regions passes.
* `FloerAnalysis.Stab.exists_nhds_isInvariantAt_of_handleslides`: invariance passes.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open PointedDiagram

/-- Admissible diagrams that differ by a handleslide have equivalent hat complexes. -/
def HasHandleslideInvariance : Prop :=
  ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
    D.IsAdmissible → D'.IsAdmissible →
    D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface) →
    ∀ (data : AnalyticData D) (data' : AnalyticData D'),
      AreHatEquivalentForGenericPaths data z data' z'

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- A property that depends on the region only passes across a point near which every region
is that of one of two points at which it holds together. -/
theorem exists_nhds_of_regions {I : D.Surface → Prop}
    (hregion : ∀ a b, I a → b ∈ connectedComponentIn (avoided D z)ᶜ a → I b)
    {p p' : D.Surface} (hpp' : I p → I p') (hp'p : I p' → I p) {q : D.Surface}
    (hnear : ∀ᶠ x in 𝓝 q, x ∉ avoided D z →
      x ∈ connectedComponentIn (avoided D z)ᶜ p ∪ connectedComponentIn (avoided D z)ᶜ p') :
    ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U, a ∉ avoided D z → b ∉ avoided D z → I a → I b := by
  refine ⟨_, hnear, fun a ha b hb haA hbA hInv => ?_⟩
  have hback : ∀ r, a ∈ connectedComponentIn (avoided D z)ᶜ r → I r := fun r har =>
    hregion a r hInv <| by
      rw [← connectedComponentIn_eq har]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨a, har⟩)
  rcases ha haA with ha | ha <;> rcases hb hbA with hb | hb
  exacts [hregion p b (hback p ha) hb, hregion p' b (hpp' (hback p ha)) hb,
    hregion p b (hp'p (hback p' ha)) hb, hregion p' b (hback p' ha) hb]

/-- **Invariance passes across a circle.** -/
theorem exists_nhds_isInvariantAt_of_handleslides (hdiffeo : HasDiffeomorphismInvariance)
    (hslide : HasHandleslideInvariance)
    (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) (hD : D.IsAdmissible)
    {p p' : D.Surface} {D₀ D₁ D₂ : PointedDiagram} {z₀ : Finset D₀.Surface}
    {z₁ : Finset D₁.Surface} {z₂ : Finset D₂.Surface}
    (h₀ : IsStabilisationAt D (z : Set D.Surface) D₀ (z₀ : Set D₀.Surface) p)
    (h₂ : IsStabilisationAt D (z : Set D.Surface) D₂ (z₂ : Set D₂.Surface) p')
    (hD₁ : D₁.IsAdmissible)
    (hz₁ : ∀ x ∈ z₁, ∀ i, x ∉ range (D₁.lower i) ∪ range (D₁.upper i))
    (h₀₁ : D₀.IsHandleslide (z₀ : Set D₀.Surface) D₁ (z₁ : Set D₁.Surface))
    (h₁₂ : D₁.IsHandleslide (z₁ : Set D₁.Surface) D₂ (z₂ : Set D₂.Surface))
    {q : D.Surface}
    (hnear : ∀ᶠ x in 𝓝 q, x ∉ avoided D z →
      x ∈ connectedComponentIn (avoided D z)ᶜ p ∪ connectedComponentIn (avoided D z)ᶜ p') :
    ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U, a ∉ avoided D z → b ∉ avoided D z →
      IsInvariantAt D z a → IsInvariantAt D z b := by
  have hs₀ : D.IsStabilisation (z : Set D.Surface) D₀ (z₀ : Set D₀.Surface) :=
    (isStabilisation_iff _ _ _ _).2 ⟨p, h₀⟩
  have hs₂ : D.IsStabilisation (z : Set D.Surface) D₂ (z₂ : Set D₂.Surface) :=
    (isStabilisation_iff _ _ _ _).2 ⟨p', h₂⟩
  have h₀₂ : ∀ (A₀ : AnalyticData D₀) (A₂ : AnalyticData D₂),
      AreHatEquivalentForGenericPaths A₀ z₀ A₂ z₂ := fun A₀ A₂ => by
    obtain ⟨A₁⟩ := Diag.nonempty_analyticData D₁
    exact (hslide D₀ D₁ z₀ z₁ (hs₀.notMem_circles hz) (hs₀.isAdmissible hD) hD₁ h₀₁ A₀ A₁).comp
      (hslide D₁ D₂ z₁ z₂ hz₁ hD₁ (hs₂.isAdmissible hD) h₁₂ A₁ A₂)
  refine exists_nhds_of_regions (fun a b ha hb => isInvariantAt_of_mem hdiffeo hz hD ha hb)
    (fun h => isInvariantAt_of_stabilisation hdiffeo hz hD h₂ (fun A A₂ => ?_)
      (mem_connectedComponentIn ?_))
    (fun h => isInvariantAt_of_stabilisation hdiffeo hz hD h₀ (fun A A₀ => ?_)
      (mem_connectedComponentIn ?_)) hnear
  · obtain ⟨A₀⟩ := Diag.nonempty_analyticData D₀
    exact (h D₀ z₀ h₀ A A₀).comp (h₀₂ A₀ A₂)
  · obtain ⟨_, _, _, _, hp', -⟩ := h₂
    exact hp'
  · obtain ⟨A₂⟩ := Diag.nonempty_analyticData D₂
    exact (h D₂ z₂ h₂ A A₂).comp (h₀₂ A₀ A₂).symm
  · obtain ⟨_, _, _, _, hp', -⟩ := h₀
    exact hp'

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

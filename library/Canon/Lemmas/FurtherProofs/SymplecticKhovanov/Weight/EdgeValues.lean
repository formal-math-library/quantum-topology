/-
The values at the edges of the discs over the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionValues

/-!
# The values at the edges

In the product with a pair of planes consider the discs over the bigon along which the degree falls
by at most two, or by at most three if one of finitely many conditions holds on the middle line.
Their values at a point of the strip are a compact set that lies on countably many curves.

## Main results

* `SeidelSmith.edgeValues`: the values.
* `SeidelSmith.IsConfinedPair.edgeValues`: they are a compact set on countably many curves.
-/

open Set HeegaardFloer FloerAnalysis
open Metric (closedBall)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ K : Set (X × PlanePair)}
  {J : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] {e : X × PlanePair → W} {θ : W → W →L[ℝ] ℝ}
  {gα gβ : W → ℝ} {deg : X × PlanePair → ℤ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : ℝ × ℝ}

/-- The values at the point `b` of the strip of the discs over the bigon along which the degree
falls by at most two, or by at most three if they have a value in `D` on the middle line. -/
def edgeValues (Tα Tβ : Set (X × PlanePair))
    (J : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)) (deg : X × PlanePair → ℤ)
    (D : Set (X × PlanePair)) (b : ℝ × ℝ) : Set X :=
  {m | ∃ x y u, IsDiscBetween Tα Tβ J x y u ∧ IsOverBigon 0 u ∧ (stripForm u b).1 = m ∧
    (deg x - deg y ≤ 2 ∨ deg x - deg y ≤ 3 ∧ ∃ s, stripForm u (1 / 2, s) ∈ D)}

/-- **These values are a compact set on countably many curves**, if `D` is where one of finitely
many conditions holds for regular values. -/
theorem IsConfinedPair.edgeValues [SecondCountableTopology X]
    (h : IsConfinedPair Tα Tβ J e θ gα gβ K) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : HasRegularDiscs p Tα Tβ J deg) {κ : Type*} [Finite κ]
    {H : κ → PointCondition (d + (1 + 1)) (X × PlanePair)} {c : κ → ℂ}
    (hcl : ∀ k, IsClosed ((H k).fibre (c k))) (hc : ∀ k, (H k).IsRegularValue p Tα Tβ J (c k))
    (hb : b ∈ HeegaardFloer.strip) {f : X × PlanePair → W'}
    (hf : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, W') ∞ f) :
    IsCompact (edgeValues Tα Tβ J deg (⋃ k, (H k).fibre (c k)) b) ∧
      (∃ γ : ℕ → ℝ → W', (∀ j, ContDiff ℝ 1 (γ j)) ∧ ∀ x y u, IsDiscBetween Tα Tβ J x y u →
        IsOverBigon 0 u → (deg x - deg y ≤ 2 ∨ deg x - deg y ≤ 3 ∧
          ∃ s k, stripForm u (1 / 2, s) ∈ (H k).fibre (c k)) →
          f (stripForm u b) ∈ ⋃ j, range (γ j)) ∧
      ∀ x y u k s, IsDiscBetween Tα Tβ J x y u → stripForm u (1 / 2, s) ∈ (H k).fibre (c k) →
        2 ≤ deg x - deg y := by
  have hu0 : ∀ {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}, IsOverBigon 0 u ↔
      ∀ z ∈ HeegaardFloer.strip, (stripForm u z).2 = (rightCorner, stripForm planeBigon z) :=
    fun {u} => forall₂_congr fun z hz => by rw [add_zero]
  refine ⟨?_, ?_, fun x y u k s hu hs => ?_⟩
  · convert (h.isCompact_sectionValues (N := 2) hp hp' hreg hb).union (isCompact_iUnion fun k =>
      h.isCompact_dottedSectionValues (N := 3) hp hp' hreg hb (hcl k) (hc k)) using 1
    ext m
    simp only [SeidelSmith.edgeValues, hu0, mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, u, hu, hz, rfl, hN | ⟨hN, s, k, hk⟩⟩
      · exact .inl ⟨x, y, u, hu, hN, hz, rfl⟩
      · exact .inr ⟨k, x, y, u, hu, hz, rfl, .inl ⟨hN, s, hk⟩⟩
    · rintro (⟨x, y, u, hu, hN, hz, rfl⟩ | ⟨k, x, y, u, hu, hz, rfl, ⟨hN, s, hk⟩ | hN⟩)
      · exact ⟨x, y, u, hu, hz, rfl, .inl hN⟩
      · exact ⟨x, y, u, hu, hz, rfl, .inr ⟨hN, s, k, hk⟩⟩
      · exact ⟨x, y, u, hu, hz, rfl, .inl (by omega)⟩
  · obtain ⟨σ, hσ, hσu⟩ := h.exists_sectionCurves hp hp' hreg hb.1 hf
    choose γ hγ hγu using fun k => h.exists_dottedCurves hp hp' hreg hb.1 (hc k) hf
    obtain ⟨g, hg⟩ := exists_surjective_nat (Option κ × ℕ)
    refine ⟨fun j => (g j).1.elim σ γ (g j).2, fun j => ?_, fun x y u hu hz hN => ?_⟩
    · beta_reduce
      obtain ⟨_ | k, i⟩ := g j
      exacts [hσ i, hγ k i]
    · rw [hg.iUnion_comp fun q => range (q.1.elim σ γ q.2), iUnion_prod']
      obtain hN | ⟨hN, s, k, hk⟩ := hN
      · exact mem_iUnion.2 ⟨none, hσu x y u hu hN (hu0.1 hz)⟩
      · exact mem_iUnion.2 ⟨some k, hγu k x y u hu (hu0.1 hz) (.inl ⟨hN, s, hk⟩)⟩
  · have h1 := h.add_two_le hreg (H k) (hc k) (hu.translate h.tamedPath.1 s) (by
      rw [NICE.stripForm_translate s u PointCondition.centre_mem_strip]
      simpa [PointCondition.centre] using hs)
    omega

end SeidelSmith

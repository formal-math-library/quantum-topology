/-
The limits of discs over the bigon itself with one pole.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.PairLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionLimits

/-!
# Breaking of discs over the bigon with one pole

The discs over the bigon itself with one pole, whose place and residue are in a given set, converge
to such discs, and the parts that move off lie over a corner and have no pole.

## Main definitions

* `SeidelSmith.bigonSections O f τ P`: the discs over the bigon itself.

## Main results

* `SeidelSmith.hasLimits_bigonSections`: their limits.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The place and the residue of a pole do not change under translation. -/
theorem translate_mem_poleDiscs {X : Type*} [TopologicalSpace X] {O : Set X} {f g : X → ℂ} {τ : ℝ}
    {P : Set (ℝ × ℝ)} {u : C(closedBall (0 : ℂ) 1, X)} (hu : u ∈ poleDiscs O f g τ P) (t : ℝ) :
    translate t u ∈ poleDiscs O f g τ P := by
  obtain ⟨a, s, r, hsr, hr, hg⟩ := hu
  refine ⟨_, s, r, hsr, hr.translate t, ?_⟩
  rw [← hg, Continuation.stripForm_translate _ _ ⟨by simpa using Ioo_subset_Icc_self hr.re_mem,
    mem_univ _⟩]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The discs over the bigon itself with one pole, at the time `τ`, for the places and residues in
`P`. -/
abbrev bigonSections {X : Type*} [TopologicalSpace X] (O : Set X) (f : X → ℂ) (τ : ℝ)
    (P : Set (ℝ × ℝ)) : Set C(closedBall (0 : ℂ) 1, X × PlanePair) :=
  poleSections O f τ P ∩ {u | IsOverBigon 0 u}

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [MetricSpace W] {e : X × PlanePair → W} {O : Set X}
  {f : X → ℂ} {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {Tα Tβ : Set (X × PlanePair)} {deg : X × PlanePair → ℤ} {m : ℤ} {τ s₀ s₁ : ℝ}
  {P P' : Set (ℝ × ℝ)}

/-- **The limits of the discs over the bigon with one pole.** -/
theorem hasLimits_bigonSections (hf : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst))
    (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A) (he : Topology.IsInducing e)
    (hT : ∀ p ∈ Tα ∪ Tβ, ¬(p.1 ∈ O ∧ f p.1 = 0)) (hPP : P ⊆ P') (hP : IsClosed P')
    (hPs : ∀ p ∈ P', p.1 ∈ Icc s₀ s₁) (h0 : 0 < s₀) (h1 : s₁ < 1)
    (hc : ∀ x ∈ Tα ∩ Tβ, ∀ z ∈ Tα ∩ Tβ, HasChains Tα Tβ A e x z
      (bigonSections O f τ P ∩ {u | IsDiscBetween Tα Tβ A x z u}))
    (hdeg : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v → v ∈ bigonSections O f τ P' →
      deg y' + m ≤ deg y)
    (hrest : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v → (∃ b, ∀ z, (v z).2 = corners (true, b)) →
      (∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) → (∃ z z', v z ≠ v z') → deg y' < deg y) :
    HasLimits Tα Tβ A e deg m (bigonSections O f τ P) (bigonSections O f τ P')
      {v | (∃ b, ∀ z, (v z).2 = corners (true, b)) ∧ ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)} where
  hasChains := hc
  mem_of_tendsto {x z y y' v u} hu hv h := by
    have hθ : ∀ n, IsOverBigon 0 (u n) := fun n => (hu n).1.2
    have hv0 := IsOverBigon.of_tendstoOnParts hθ h he tendsto_const_nhds
    refine ⟨⟨IsOverBigon.mem_poleDiscs hθ h he hf hA (fun n => (hu n).2.isHolomorphicDisk) hv hT
      (fun n => ?_) tendsto_const_nhds hP hPs h0 h1, hv0.bigonTime_eq⟩, hv0⟩
    obtain ⟨a, s, r, hsr, h2⟩ := (hu n).1.1.1
    exact ⟨a, s, r, hPP hsr, h2⟩
  add_le {y y' v} hv h := hdeg y y' v hv h
  mem_of_tendsto_translate {x z y y' v u t} hu ht hv h := by
    have hθ : ∀ n, IsOverBigon (t n) (translate (t n) (u n)) := fun n => by
      simpa using (hu n).1.2.translate (t n)
    exact ⟨IsOverBigon.eq_corners hθ h he ht, IsOverBigon.notMem_zeros hθ h he hf hA (fun n =>
      ((hu n).2.translate hA _).isHolomorphicDisk) hv hT (fun n =>
        translate_mem_poleDiscs (hu n).1.1.1 (t n)) ht⟩
  lt {y y' v} hv h := hrest y y' v hv h.1 h.2

end SeidelSmith

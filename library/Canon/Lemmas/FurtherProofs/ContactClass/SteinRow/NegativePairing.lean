/-
Diagrams whose positive periodic domains pair negatively with the first Chern class.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg

/-!
# Positive periodic domains with negative pairings

Let the first Chern class of a structure be negative on each periodic domain that is not zero and
has no negative multiplicity.  Then the diagram is weakly admissible for the structure, and more:
there is no disc of the multiplicities that would be one too few for its index.

## Main definitions

* `FurtherProofs.ContactClass.HasNegativePairings`: the condition.

## Main results

* `FurtherProofs.ContactClass.HasNegativePairings.isWeaklyAdmissible`: weak admissibility.
* `FurtherProofs.ContactClass.HasNegativePairings.eq_zero`: the domains on the surface.
-/

open scoped Manifold ContDiff
open Set Function Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The first Chern class of the structure `s` is negative on each periodic domain that is not zero
and has no negative multiplicity. -/
def HasNegativePairings {g : ℕ} (o : Manifold.Orientation (𝓡 3) Y) (H₁ H₂ : Set Y)
    (α β : Fin g → Circle → Y) (z : Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  ∀ φ : Y → ℤ, IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) {z} φ →
    (∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), 0 ≤ φ y) →
    ∀ k : ℤ, 0 ≤ k → HasChernPairing o H₁ H₂ α β φ s k →
      ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), φ y = 0

variable {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- A diagram with negative pairings is weakly admissible. -/
theorem HasNegativePairings.isWeaklyAdmissible {g : ℕ} {H₁ H₂ : Set Y} {α β : Fin g → Circle → Y}
    {z : Y} (h : HasNegativePairings o H₁ H₂ α β z s) : IsWeaklyAdmissible o H₁ H₂ α β z s :=
  exists_pos_and_neg_of_forall fun φ hφ ⟨y, hy, hy0⟩ h0 => by
    by_contra! hpos
    exact hy0 (h φ hφ hpos 0 le_rfl h0 y hy)

/-- **A periodic domain on the surface is zero** if it has no negative multiplicity and its pairing
is not negative. -/
theorem HasNegativePairings.eq_zero {D : AnalyticDiagram o}
    (h : HasNegativePairings o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    {P : D.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} P)
    (hpos : ∀ p ∈ univ \ (circleSet D.lower ∪ circleSet D.upper), 0 ≤ P p) {k : ℤ} (hk : 0 ≤ k)
    (hc : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s k) :
    ∀ p ∈ univ \ (circleSet D.lower ∪ circleSet D.upper), P p = 0 := by
  have hι := D.isDiagram.complexStructure
  have hinj := hι.isEmbedding.injective
  have he : extend D.inclusion P 0 ∘ D.inclusion = P := funext fun x => hinj.extend_apply P 0 x
  have hset : (D.lowerBody ∩ D.upperBody) \ (circleSet (fun i => D.inclusion ∘ D.lower i)
      ∪ circleSet fun i => D.inclusion ∘ D.upper i) =
      D.inclusion '' (univ \ (circleSet D.lower ∪ circleSet D.upper)) := by
    rw [circleSet_comp, circleSet_comp, ← hι.range_eq, ← image_univ, image_sdiff_union hinj]
  have himg := FloerAnalysis.Diag.isPeriodicDomain_image hι.isEmbedding
    (φ := extend D.inclusion P 0) (by rwa [he])
  rw [image_univ, hι.range_eq, ← circleSet_comp, ← circleSet_comp, image_singleton] at himg
  intro p hp
  have := h _ himg (by
    rw [hset]
    rintro _ ⟨q, hq, rfl⟩
    rw [hinj.extend_apply]
    exact hpos q hq) k hk hc (D.inclusion p) (hset ▸ mem_image_of_mem _ hp)
  rwa [hinj.extend_apply] at this

end FurtherProofs.ContactClass

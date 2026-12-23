/-
The pairing with the first Chern class is odd in the domain.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.SeibergWitten.DegreeConj

/-!
# The opposite of a domain

The conjugate of a map to the circle dual to a domain is dual to the opposite domain, so the
pairing with the first Chern class changes sign with the domain.
-/

open scoped Manifold ContDiff Real
open Set Manifold

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- The pairing changes sign with the domain. -/
theorem HasChernPairing.neg {φ : M → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k) :
    HasChernPairing o H₁ H₂ α β (fun y => -φ y) s (-k) := by
  obtain ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, h₁, h₂, hj⟩,
    hk⟩ := h
  have hconj : ∀ a : ℝ, (starRingEnd ℂ) (Circle.exp (2 * π * a) : ℂ) =
      Circle.exp (2 * π * -a) := fun a => by
    rw [mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]
  refine ⟨e, he, u, hu, fun x => (starRingEnd ℂ) (θ x), ho, hs, hus,
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hθ,
    fun x => (Complex.norm_conj _).trans (hθ1 x),
    ⟨F₁, F₂, fun y => -f₁ y, fun y => -f₂ y, hF₁, hF₂, hc₁.neg, hc₂.neg,
      fun y hy => (congrArg (starRingEnd ℂ) (h₁ y hy)).trans (hconj _),
      fun y hy => (congrArg (starRingEnd ℂ) (h₂ y hy)).trans (hconj _),
      fun y hy => by push_cast; linarith [hj y hy]⟩, ?_⟩
  rw [SeibergWitten.degree_conj o he hθ]
  push_cast
  linarith

/-- If every periodic domain with pairing zero that is not zero has a multiplicity of one strict
sign, then each has multiplicities of both. -/
theorem exists_pos_and_neg_of_forall {z : M} {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : ∀ φ : M → ℤ,
      Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β) {z} φ →
      (∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y ≠ 0) →
      HasChernPairing o H₁ H₂ α β φ s 0 →
        ∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y < 0)
    (φ : M → ℤ)
    (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
      {z} φ)
    (hne : ∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y ≠ 0)
    (hk : HasChernPairing o H₁ H₂ α β φ s 0) :
    (∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), 0 < φ y) ∧
      ∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y < 0 := by
  refine ⟨?_, h φ hφ hne hk⟩
  obtain ⟨y, hy, hy'⟩ := hne
  obtain ⟨w, hw, hw'⟩ := h (fun y => -φ y) (isPeriodicDomain_neg hφ)
    ⟨y, hy, neg_ne_zero.2 hy'⟩ (by simpa using hk.neg)
  exact ⟨w, hw, by simpa using hw'⟩

end HeegaardFloer

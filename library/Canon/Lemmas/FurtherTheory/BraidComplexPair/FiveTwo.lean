import Canon.Lemmas.FurtherTheory.BraidComplexPair.Basic

/-!
# A braid of the knot `5₂` and its complex

## Main results

* `FurtherTheory.BraidComplexPair.exists_linkSet_fiveTwoWord`: the complex of the braid word is
  glued onto the sphere with any given knot, carried from the closed braid, as its link.
-/

noncomputable section

open TuraevViro QuantumHyperbolic.BraidComplex
open scoped Manifold

namespace FurtherTheory.BraidComplexPair

/-- The braid word `σ₀³ σ₁ σ₀⁻¹ σ₁` of the knot `5₂`. -/
abbrev fiveTwoWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (0, true), (0, true), (1, true), (0, false), (1, true)]

/-- **The model of the closed braid** of the knot `5₂`: if a homeomorphism of the sphere carries a
closed braid of the word to a set, then the complex of the word is glued onto the sphere with that
set as its link. -/
theorem exists_linkSet_fiveTwoWord {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Braid.IsClosedBraid fiveTwoWord L)
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hg : g '' L.toSphere.carrier = K) :
    ∃ φ : GluedSpace (side fiveTwoWord) (perm fiveTwoWord) (fun _ _ => False) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, linkSet fiveTwoWord φ = K := by
  refine exists_linkSet_eq (by norm_num) (fun k hk => ?_) ⟨0, 1, by decide, rfl, rfl⟩ hL g hg
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  exacts [⟨0, rfl⟩, ⟨3, rfl⟩]

end FurtherTheory.BraidComplexPair

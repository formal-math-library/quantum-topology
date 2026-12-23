import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Links2.Proofs.Braid.ClosedBraid
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Model

/-!
# The model of a closed braid for the Kontsevich integral

The link `Canon.Kontsevich.ClosedBraid.modelLink w` is a closure of the braid of the word `w`.

## Main results

* `Published2.Links.Kontsevich.isIsotopic_modelLink_iff`
-/

open scoped Manifold
open Braid (BraidGroup IsClosure)

namespace Published2.Links.Kontsevich

variable {n m : ℕ} {ε : ℝ}

/-- **The models of closed braids are the closures.** For every braid word `w` and every size
`ε > 0` of the model, a link `L` is isotopic to `Canon.Kontsevich.ClosedBraid.modelLink w` exactly
when `L` is a closure of the braid of `w` in the sense of `Braid.IsClosure`. -/
theorem isIsotopic_modelLink_iff (w : List (Fin (n - 1) × Bool)) (hε : 0 < ε)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    (Canon.Kontsevich.ClosedBraid.modelLink w hε.ne').IsIsotopic L.toPeriodOne ↔
      IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L := by
  have h : (Canon.BraidWord.closedSystem w).toLink.IsIsotopic
      (Canon.Kontsevich.ClosedBraid.modelLink w hε.ne') :=
    Canon.Kontsevich.ClosedBraid.isIsotopic_modelLink w hε
  constructor
  · intro h'
    obtain ⟨L₀, h₀, hL₀⟩ := Braid.isIsotopic_closedSystem_iff.1 (h.trans h')
    exact ⟨w, L₀, rfl, h₀, hL₀⟩
  · rintro ⟨w', L', hw', hL', hiso⟩
    obtain ⟨L₀, h₀, hL₀⟩ := hL'.exists_isotopic_of_mk_eq hw'
    exact h.symm.trans (Braid.isIsotopic_closedSystem_iff.2 ⟨L₀, h₀, hL₀.symm.trans hiso⟩)

end Published2.Links.Kontsevich

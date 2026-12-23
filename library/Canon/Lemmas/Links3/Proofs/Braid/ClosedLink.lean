import Canon.Bridge.Proofs.Braid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Closure

/-!
# The link of a closed-up braid word and the closed braid of the word

`Canon.BraidWord.closedLink w` is a link of `ℝ³` with components of period one, in which the
strands of the word `w` slide past each other. The official `Braid.IsClosedBraid w` says which
links, with components of period `2π`, are the closed braid of `w`. The oriented links isotopic to
the one are those isotopic to the other.

## Main results

* `Published3.Links.isClosedBraid_isotopic_iff`: a link is isotopic to a closed braid of `w` if and
  only if it is isotopic to `Canon.BraidWord.closedLink w`.
* `Published3.Links.isClosure_iff_isIsotopic_closedLink`: the same for the closures of the braid
  that `w` represents.
-/

open scoped Manifold

namespace Published3.Links

variable {n m : ℕ}

/-- A link is isotopic to a closed braid of the word `w` if and only if its form of period one is
isotopic to the link `Canon.BraidWord.closedLink w`. -/
theorem isClosedBraid_isotopic_iff (w : List (Fin (n - 1) × Bool))
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    (∃ L₀, Braid.IsClosedBraid w L₀ ∧ L₀.IsotopicB L) ↔
      L.toPeriodOne.IsIsotopic (Canon.BraidWord.closedLink w) := by
  constructor
  · rintro ⟨L₀, h, hL⟩
    exact (Knot.Link.isIsotopic_toPeriodOne hL).symm.trans h.isIsotopic_closedLink
  · intro h
    obtain ⟨L₁, h₁⟩ := Braid.ClosedBraid.exists_isClosedBraid w
    have h₂ := h₁.isIsotopic_closedLink.trans h.symm
    obtain rfl : Braid.ClosedBraid.numCycles (Braid.strandPerm w) = m :=
      Fin.equiv_iff_eq.1 ⟨h₂.choose⟩
    obtain ⟨σ, hσ⟩ := Knot.Link.equivalent_of_isIsotopic_toPeriodOne h₂
    exact ⟨_, h₁.reindex σ, hσ⟩

/-- A link is a closure of the braid represented by the word `w` if and only if its form of period
one is isotopic to the link `Canon.BraidWord.closedLink w`. -/
theorem isClosure_iff_isIsotopic_closedLink (w : List (Fin (n - 1) × Bool))
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L ↔
      L.toPeriodOne.IsIsotopic (Canon.BraidWord.closedLink w) := by
  refine ⟨fun h => h.isIsotopic_closedLink, fun h => ?_⟩
  obtain ⟨L₀, h₀, hL⟩ := (isClosedBraid_isotopic_iff w L).2 h
  exact ⟨w, L₀, rfl, h₀, hL⟩

end Published3.Links

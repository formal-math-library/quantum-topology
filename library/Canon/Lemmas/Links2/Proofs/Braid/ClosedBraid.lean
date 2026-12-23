import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Knot.Unoriented

/-!
# Closed braids drawn by a strand system

`Canon.BraidWord.closedSystem w` repeats the strands of a braid word `w` periodically, and the
strands sweep out a link around the vertical axis. This link is the closed braid of
`Braid.IsClosedBraid` up to isotopy, strand by strand.

## Main results

* `Published2.Links.Braid.perm_closedSystem`: the strands are permuted in the same way in a turn.
* `Published2.Links.Braid.isIsotopicMatching_closedSystem`: the closed braids are isotopic, and the
  component through every strand is kept.
* `Published2.Links.Braid.isIsotopic_closedSystem_iff`: the same links are isotopic to the two.
-/

open scoped Manifold

namespace Published2.Links.Braid

open _root_.Braid (IsClosedBraid IsClosedBraidFrom strandPerm)
open Canon.BraidWord (closedSystem)

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- After one turn around the axis the strands of a closed braid word take each other's places by
the same permutation in both versions. -/
theorem perm_closedSystem (w : List (Fin (n - 1) × Bool)) :
    (closedSystem w).perm = strandPerm w :=
  _root_.Braid.track_perm_eq_strandPerm w

/-- **The closed braids agree.** Let `L` be the closed braid of the word `w` whose components start
in the slots `f c`, and let `comp k` be the component of `L` through the slot `k`. An isotopy
carries `L`, run through in the time one, onto the link that is swept out by
`Canon.BraidWord.closedSystem w`, and the component of `L` through each slot `k` onto the component
through the strand `k`. -/
theorem isIsotopicMatching_closedSystem {f : Fin m → Fin n} (h : IsClosedBraidFrom w f L)
    (comp : Fin n → Fin m) (hcomp : ∀ k, (strandPerm w).SameCycle (f (comp k)) k) :
    L.toPeriodOne.IsIsotopicMatching (closedSystem w).toLink comp (closedSystem w).componentOf :=
  h.isIsotopicMatching_closedLink comp hcomp

/-- For every braid word `w` and every link `L`, the link that is swept out by
`Canon.BraidWord.closedSystem w` is isotopic to `L` exactly when a closed braid of `w` in the sense
of `Braid.IsClosedBraid` is. -/
theorem isIsotopic_closedSystem_iff :
    (closedSystem w).toLink.IsIsotopic L.toPeriodOne ↔
      ∃ L₀, IsClosedBraid w L₀ ∧ L₀.IsotopicB L := by
  constructor
  · intro h
    obtain ⟨k, L₀, hL₀⟩ : ∃ k, ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) k, IsClosedBraid w L₀ :=
      ⟨_, _root_.Braid.ClosedBraid.exists_isClosedBraid w⟩
    have hiso := hL₀.isIsotopic_closedLink.trans h
    obtain rfl : k = m := Fin.equiv_iff_eq.1 ⟨hiso.choose⟩
    obtain ⟨σ, hσ⟩ := Knot.Link.equivalent_of_isIsotopic_toPeriodOne hiso
    exact ⟨_, hL₀.reindex σ, hσ⟩
  · rintro ⟨L₀, hL₀, hiso⟩
    exact hL₀.isIsotopic_closedLink.symm.trans (Knot.Link.isIsotopic_toPeriodOne hiso)

end Published2.Links.Braid

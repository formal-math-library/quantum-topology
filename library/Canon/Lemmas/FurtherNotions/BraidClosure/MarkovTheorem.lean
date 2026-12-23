import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.FurtherNotions.BraidClosure.SphereClosure

/-!
# Markov's theorem for closures in the 3-sphere

The braids that close to a given link, with the components through their positions, are joined by
labelled Markov moves, and these moves keep the closures.

* `FurtherNotions.BraidClosure.isBraidClosureThrough_iff_lMarkovEquiv`.
-/

open Braid Export
open scoped Manifold
open Metric (sphere)

namespace FurtherNotions.BraidClosure

variable {n n' m : ℕ} {β : BraidGroup n} {β' : BraidGroup n'} {g : Fin n → Fin m}
  {g' : Fin n' → Fin m} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **Markov's theorem.** If a link closes the braid `β`, the braids that it closes are those joined
with `β` by Markov moves, with the components through the positions as labels. -/
theorem isBraidClosureThrough_iff_lMarkovEquiv (h : IsBraidClosureThrough β g L) :
    IsBraidClosureThrough β' g' L ↔
      LMarkovEquiv (⟨n, β, g⟩ : (n : ℕ) × BraidGroup n × (Fin n → Fin m)) ⟨n', β', g'⟩ := by
  refine ⟨fun h' => ?_, fun hM => (isBraidClosureThrough_iff_of_lMarkovEquiv hM).1 h⟩
  have hg := apply_eq_iff h
  have hg' := apply_eq_iff h'
  obtain ⟨w, f, K, rfl, hK, hi, hf⟩ := h
  obtain ⟨w', f', K', rfl, hK', hi', hf'⟩ := h'
  refine lMarkovEquiv_of_isotopic_closedBraids hK hK'
    (Knot.Link.isotopic_toSphere_iff.1 (hi.symm.trans hi')) (fun k => ?_) (fun c => ?_)
    (fun k => ?_) fun c => ?_
  · rw [hg, ← sameCycle_strandPerm_iff rfl]
    exact ⟨-1, by simp⟩
  · exact (hK.1 (f c)).unique ((sameCycle_strandPerm_iff rfl _ _).2 (hf (f c)))
      (Equiv.Perm.SameCycle.refl _ _)
  · rw [hg', ← sameCycle_strandPerm_iff rfl]
    exact ⟨-1, by simp⟩
  · exact (hK'.1 (f' c)).unique ((sameCycle_strandPerm_iff rfl _ _).2 (hf' (f' c)))
      (Equiv.Perm.SameCycle.refl _ _)

end FurtherNotions.BraidClosure

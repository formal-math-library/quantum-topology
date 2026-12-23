/-
Cromwell's theorem for grid diagrams of links with numbered components.
-/
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.MarkovMoves
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.PLMarkov.Assembly

/-!
# Cromwell's theorem with numbered components

Two planar grid diagrams that present one oriented link with numbered components, each with a
column marked on every component, are joined by a finite sequence of labelled grid moves, the
columns being labelled by the numbers of their components
(`Grid.Diagram.lMoveEquiv_of_presentsAt`).  The two links of `ℝ³` in grid position are isotopic;
each is isotopic to a closed braid of the braid word of its diagram whose components start in
slots with the labels of the components; Markov's theorem with numbered components makes the
labelled braids labelled Markov equivalent, and labelled Markov equivalent braids of grid
diagrams are joined by labelled grid moves.
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- **Cromwell's theorem with numbered components.**  Two grid diagrams presenting one link with
numbered components, the `O`s of the columns `start i`, respectively `start' i`, on the
component number `i`, are joined by a finite sequence of labelled grid moves, the columns being
labelled by the numbers of their components. -/
theorem lMoveEquiv_of_presentsAt {n n' l : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Diagram n) (G' : Diagram n') (start : Fin l → Fin n) (start' : Fin l → Fin n')
    (hG : G.PresentsAt start K) (hG' : G'.PresentsAt start' K)
    (lab : Fin n → Fin l) (lab' : Fin n' → Fin l)
    (hlab : ∀ c, lab (G.next c) = lab c) (hstart : ∀ i, lab (start i) = i)
    (hlab' : ∀ c, lab' (G'.next c) = lab' c) (hstart' : ∀ i, lab' (start' i) = i) :
    G.LMoveEquiv lab G' lab' := by
  -- the two links of `ℝ³` in grid position are isotopic, with their numberings
  obtain ⟨L, hL, hiso⟩ := hG
  obtain ⟨L', hL', hiso'⟩ := hG'
  have hLL' : L.IsotopicB L' := Knot.Link.isotopic_toSphere_iff.1 (hiso.trans hiso'.symm)
  -- each is isotopic to a closed braid of the braid word of its diagram
  obtain ⟨C, f, hC, hLC, hrow⟩ := G.exists_isClosedBraidFrom_isotopic L start hL
  obtain ⟨C', f', hC', hLC', hrow'⟩ := G'.exists_isClosedBraidFrom_isotopic L' start' hL'
  have hCC' : C.IsotopicB C' := hLC.symm.trans (hLL'.trans hLC')
  -- the base slot of every component carries the label of the component
  have hf : ∀ c, G.strandLabel lab (f c) = c := G.strandLabel_base hC.1 fun j hj => by
    obtain ⟨c, q, hjq, hcyc⟩ := hrow j hj
    refine ⟨c, ?_, hcyc⟩
    rw [hjq, Equiv.symm_apply_apply, G.lab_next_pow hlab, hstart]
  have hf' : ∀ c, G'.strandLabel lab' (f' c) = c := G'.strandLabel_base hC'.1 fun j hj => by
    obtain ⟨c, q, hjq, hcyc⟩ := hrow' j hj
    refine ⟨c, ?_, hcyc⟩
    rw [hjq, Equiv.symm_apply_apply, G'.lab_next_pow hlab', hstart']
  -- Markov's theorem with numbered components, and the labelled grid moves that realise it
  exact G.lMoveEquiv_of_lMarkovEquiv G' lab lab' hlab hlab'
    (Braid.lMarkovEquiv_of_isotopic_closedBraids hC hC' hCC' (G.strandLabel_strandPerm hlab) hf
      (G'.strandLabel_strandPerm hlab') hf')

end Diagram

end Grid

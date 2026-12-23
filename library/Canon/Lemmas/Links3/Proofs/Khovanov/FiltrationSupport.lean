import Canon.Lemmas.Khovanov.ColourCycle.Complex

/-!
# The generators of the quantum filtration

The proofs about Lee's complex in colour coordinates name the enhanced states of homological degree
`h` and `q`-grading at least `p` (`KhovanovB.ColourCycle.InFil`).  They are the generators of degree
`h` of the official filtration `KhovanovB.qFiltration`.
-/

namespace Published3.Links.FiltrationSupport

open Diagram KhovanovB KhovanovB.ColourCycle

/-- **The generators of the filtration.** The enhanced states of the proofs are those of homological
degree `h` whose basis vectors lie in the term `p` of the official filtration. -/
theorem inFil_iff_single_mem_qFiltration {D : PD} (o : D.Orientation) (h p : ℤ)
    (x : EnhancedState D) :
    InFil o h p x ↔
      x.homologicalDegree o = h ∧ (Pi.single x 1 : EnhancedState D → ℚ) ∈ qFiltration D o p := by
  have key : (Pi.single x 1 : EnhancedState D → ℚ) ∈ qFiltration D o p ↔
      p ≤ x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
    rw [mem_qFiltration_iff]
    refine ⟨fun h => h x (by simp), fun h y hy => ?_⟩
    obtain rfl : y = x := by
      by_contra hne
      exact hy (Pi.single_eq_of_ne hne _)
    exact h
  rw [key, InFil, EnhancedState.homologicalDegree, EnhancedState.height]
  omega

end Published3.Links.FiltrationSupport

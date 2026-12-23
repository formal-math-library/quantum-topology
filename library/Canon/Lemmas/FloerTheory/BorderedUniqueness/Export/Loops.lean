/-
The loops and the numbering of the circles of an analytic bordered diagram of the torus.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding
import Canon.Lemmas.BorderedFloer.TorusDiagrams

/-!
# The loops of an analytic diagram of the torus

The arcs of a diagram with boundary the torus circle are loops at the puncture.  Run so that
backwards the first leaves by the end `0` and the second by the end `3`, the first backwards and
the second forwards, they read from the basepoint as the oriented arcs of a bordered code.

## Main definitions

* `FloerTheory.BorderedUniqueness.upperCircles`: the β-circles numbered by `Fin (g + 1)`.
* `FloerTheory.BorderedUniqueness.backEnd`, `FloerTheory.BorderedUniqueness.frontEnd`: the ends of
  each loop.
* `FloerTheory.BorderedUniqueness.IsLoopPair`: oriented parametrisations of the two loops.
-/

open scoped Topology Real
open Set Filter BorderedFloer BorderedFloer.AnalyticDiagramTest BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The end by which the loop `s` leaves backwards. -/
def backEnd : Fin 2 → Fin (4 * 1) := ![0, 3]

/-- The end by which the loop `s` leaves forwards. -/
def frontEnd : Fin 2 → Fin (4 * 1) := ![2, 1]

theorem matching_backEnd (s : Fin 2) : torusCircle.matching (backEnd s) = s := by
  fin_cases s <;> rfl

theorem matching_frontEnd (s : Fin 2) : torusCircle.matching (frontEnd s) = s := by
  fin_cases s <;> rfl

/-- Every end leaves one way or the other. -/
theorem end_cases (q : Fin (4 * 1)) :
    ∃ s : Fin 2, torusCircle.matching q = s ∧ (q = backEnd s ∨ q = frontEnd s) := by
  fin_cases q
  exacts [⟨0, rfl, .inl rfl⟩, ⟨1, rfl, .inr rfl⟩, ⟨0, rfl, .inr rfl⟩, ⟨1, rfl, .inl rfl⟩]

variable (H : AnalyticBorderedDiagram torusCircle)

/-- The β-circles, numbered as in a bordered diagram. -/
def upperCircles (j : Fin (H.alphaCount + 1)) : Circle → H.Surface :=
  H.beta (j.cast (add_comm _ _))

/-- The maps `γ` parametrise the arcs as loops at the puncture which backwards leave by their back
ends. -/
def IsLoopPair (γ : Fin 2 → Circle → H.Surface) : Prop :=
  ∀ s, Topology.IsEmbedding (γ s) ∧ range (γ s) = range (H.arc s) ∧ γ s 1 = H.puncture ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      γ s (Circle.exp (2 * π * -t)) = chartPolar H r (H.angle (backEnd s))

/-- The union of the upper circles is that of the β-circles. -/
theorem iUnion_range_upperCircles : (⋃ j, range (upperCircles H j)) = H.betaSet :=
  (finCongr (add_comm H.alphaCount 1)).surjective.iUnion_comp fun j => range (H.beta j)

/-- The α-circles and the loops are the α-curves of the diagram. -/
theorem IsLoopPair.union_eq {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) :
    (⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s) = H.alphaSet := by
  have h : (⋃ s, range (γ s)) = ⋃ i, range (H.arc i) := iUnion_congr fun s => (hγ s).2.1
  have hp : H.puncture ∈ ⋃ i, range (H.arc i) :=
    mem_iUnion.2 ⟨0, 1, (H.arc_spec.1 0).2.1⟩
  rw [h, AnalyticBorderedDiagram.alphaSet, union_assoc {H.puncture}, singleton_union]
  exact (insert_eq_of_mem (mem_union_right _ hp)).symm

end FloerTheory.BorderedUniqueness

end

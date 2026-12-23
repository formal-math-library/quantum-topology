/-
Lemmas only: the top total grading of a word with its axis, in one direction of the axis.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisOrientation
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.SliceTheorem
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.TopSlice

/-!
# The top grading of a word with its axis

The extreme slice of a word with its axis gives a lower bound on the top total grading in either
direction of the axis, and the bound is reached when the tops of the two directions are at least
`n - 1` apart.  Here is the direction in which the slice has the greatest grading of the axis.

## Main results

* `FloerLinks.GrigsbyNi.le_top_axis`
* `FloerLinks.GrigsbyNi.top_axis_eq_of_gap`
-/

open Finset Grid Grid.BraidGrid FloerLinks.Detection

namespace FloerLinks.GrigsbyNi

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {hnm : n ≤ m} {s : ℤ}

/-- The two directions have equally many components. -/
theorem card_component_axisDiagram (w : List (Fin (m - 1) × Bool)) (hnm : n ≤ m)
    (r : Fin w.length → Bool) (e e' : Bool) :
    Fintype.card (axisDiagram w hnm r e').Component =
      Fintype.card (axisDiagram w hnm r e).Component :=
  (Fintype.card_congr (componentEquiv (next_axisDiagram w hnm r e e'))).symm

/-- **The top of the extreme slice bounds the top from below.** -/
theorem le_top_axis (hs : IsSliceTop w n hnm false s) {S : SignAssignment (size w + 2)} {g : ℤ}
    (hg : (axisDiagram w hnm (crossings w) false).IsTopTotalGrading ℚ S.sign Finset.univ g) :
    s + n ≤ g := by
  by_contra! hlt
  have hex := (hs.exact_iff S (s + n)).1 <| isExactOn_of_top_lt hg (fun x y e hx =>
    ⟨(alexander_axisComponent_eq_iff w hnm _ false y).1
      (by rw [← e]; exact (alexander_axisComponent_eq_iff w hnm _ false x).2 hx.1),
      by rw [Diagram.totalAlexander, ← e]; exact hx.2⟩) fun x hx => hlt.trans_eq hx.2.symm
  omega

/-- **Tops `n - 1` apart put the top into the extreme slice.** -/
theorem top_axis_eq_of_gap (hs : IsSliceTop w n hnm false s) {S : SignAssignment (size w + 2)}
    {g g' : ℤ}
    (hg : (axisDiagram w hnm (crossings w) false).IsTopTotalGrading ℚ S.sign Finset.univ g)
    (hg' : (axisDiagram w hnm (crossings w) true).IsTopTotalGrading ℚ S.sign Finset.univ g')
    (hgap : g' + ((n : ℤ) - 1) ≤ g) : g = s + n := by
  classical
  refine le_antisymm ?_ (le_top_axis hs hg)
  set G := axisDiagram w hnm (crossings w) false with hG
  set u := Function.update (Function.surjInv G.comp_surjective)
    (axisComponent w hnm (crossings w) false) (axisSideCol w hnm false) with hu'
  have hU : G.comp (axisSideCol w hnm true) = axisComponent w hnm (crossings w) false :=
    G.mem_columns.1 (by rw [columns_axisComponent]; simp)
  have hu : ∀ c, G.comp (u c) = c := fun c => by
    rcases eq_or_ne c (axisComponent w hnm (crossings w) false) with rfl | hc
    · rw [hu', Function.update_self]
      exact G.mem_columns.1 (by rw [columns_axisComponent]; simp)
    · rw [hu', Function.update_of_ne hc]
      exact Function.surjInv_eq _ _
  have hj : axisSideCol w hnm true ∉ Finset.univ.image u := fun h => by
    obtain ⟨c, -, hc⟩ := mem_image.1 h
    have h' : c = axisComponent w hnm (crossings w) false := by rw [← hu c, hc, hU]
    rw [h', hu', Function.update_self] at hc
    simp [axisSideCol, Fin.ext_iff] at hc
  have hne := not_isExactOn_topSlice (G := G) (markCells_axisDiagram w hnm _ false true) u hu hj
    (δ := fun x => n + 1 - axisCount w n x) (h := (n : ℚ) / 2) (fun x => ?_) (w := (n : ℤ) + 1)
    (fun x => ?_) hg hg' (by omega)
  · have hset : {x | n + 1 - axisCount w n x = 0 ∧ G.totalAlexander x = g} =
        {x | InAxisSlice w n x ∧ G.totalAlexander x = g} := Set.ext fun x => by
      have := axisCount_le w hnm x
      simp only [Set.mem_ofPred_eq, inAxisSlice_iff w hnm]
      omega
    rw [hset] at hne
    by_contra! hlt
    exact hne ((hs.exact_iff S g).2 (Or.inr hlt))
  · rw [hU, alexander_axisComponent, if_neg Bool.false_ne_true,
      Nat.cast_sub (axisCount_le w hnm x)]
    push_cast
    ring
  · have := axisCount_le w hnm x
    rw [hG, totalAlexander_axisDiagram_false, Nat.cast_sub this]
    push_cast
    ring

end FloerLinks.GrigsbyNi

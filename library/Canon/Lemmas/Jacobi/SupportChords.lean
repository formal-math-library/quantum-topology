import Canon.Lemmas.Jacobi.SupportSplit
import Canon.Lemmas.Jacobi.SupportDiagrams

/-!
# Chord diagrams with their univalent vertices on given components

Chord diagrams on any support, written down by a list of the univalent vertices of the dashed
graph and the component on which each of them lies. They serve as explicit values of maps
between spaces of chord diagrams; here the diagrams that arise when a component of the support of
one of them is doubled are identified.
-/

namespace Jacobi

namespace ListedDiagram

variable {Y : Type} [DecidableEq Y]

/-- The chord diagram with dashed graph `G` whose univalent vertices are listed in `order`, the
vertex `l` lying on the component `comp l`: along each component they are met in the order of the
list. -/
def ofOrder {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (order : List L) (hn : order.Nodup) (hc : ∀ l, l ∈ order) (comp : L → Y) :
    ListedDiagram Y :=
  .mk (V := V) (L := L) (graph := G) (legs := fun x => order.filter fun l => comp l = x)
    (legs_nodup := fun _ => hn.filter _)
    (legs_disjoint := fun x y hxy a ha hb => by
      have h1 : comp a = x := by simpa using (List.mem_filter.mp ha).2
      have h2 : comp a = y := by simpa using (List.mem_filter.mp hb).2
      exact hxy (h1.symm.trans h2))
    (legs_cover := fun l => ⟨comp l, List.mem_filter.mpr ⟨hc l, by simp⟩⟩)

variable {X : Type} [DecidableEq X]

/-- Doubling a component of a diagram of chords with given ends: the ends on the component `c`
that are not in the set `A` lie on the second copy, all other ends on the component they were
on, and the order of the ends is kept. -/
theorem split_ofOrder {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (order : List L) (hn : order.Nodup) (hc : ∀ l, l ∈ order) (comp : L → X)
    (c : X) (A : Finset L) {comp' : L → Option X}
    (h : ∀ l, comp' l = if comp l = c ∧ l ∉ A then none else some (comp l)) :
    (ofOrder G order hn hc comp).split c A = ofOrder G order hn hc comp' := by
  refine mk_congr_legs V L G (fun x => ?_) _ _ _ _ _ _
  rcases x with _ | x
  · change (order.filter fun l => comp l = c).filter (· ∉ A) = order.filter fun l => comp' l = none
    rw [List.filter_filter]
    refine List.filter_congr fun l _ => ?_
    rw [h l]
    by_cases h1 : comp l = c <;> by_cases h2 : l ∈ A <;> simp [h1, h2]
  · change (if x = c then (order.filter fun l => comp l = x).filter (· ∈ A)
      else order.filter fun l => comp l = x) = order.filter fun l => comp' l = some x
    split_ifs with hx
    · rw [List.filter_filter]
      refine List.filter_congr fun l _ => ?_
      rw [h l]
      by_cases h1 : comp l = c <;> by_cases h2 : l ∈ A <;> simp [h1, h2, hx]
    · refine List.filter_congr fun l _ => ?_
      rw [h l]
      by_cases h1 : comp l = c <;> by_cases h2 : l ∈ A <;> simp [h1, h2, Ne.symm hx]

end ListedDiagram

end Jacobi

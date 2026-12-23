import Canon.KhovanovRozansky.Marking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Abel

/-!
# Sums over the marks of a marked diagram

The marks next to the two ends of an oriented segment of a marked tangle diagram, and the
telescoping sum over the arcs and crossings of the diagram that computes the potential of the
Khovanov–Rozansky complex: every mark away from the end points of the diagram is the end of one
piece and the start of another, so only the end points contribute.
-/

namespace KhovanovRozansky

variable {a b : ℕ}

/-- The sum of `f y - f x` over the pairs `(x, y)` of consecutive elements of a nonempty list
telescopes to the difference of the values of `f` at the last and at the first element. -/
theorem sum_map_zip_tail_sub {α M : Type*} [AddCommGroup M] (f : α → M) :
    ∀ (l : List α) (h : l ≠ []),
      ((l.zip l.tail).map fun p => f p.2 - f p.1).sum = f (l.getLast h) - f (l.head h)
  | [x], _ => by simp
  | x :: y :: t, _ => by
    have ih := sum_map_zip_tail_sub f (y :: t) (List.cons_ne_nil y t)
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.head_cons,
      List.getLast_cons_cons] at ih ⊢
    rw [ih]
    abel

/-- The sum of a function over a concatenation of lists. -/
theorem sum_map_flatten {α M : Type*} [AddCommMonoid M] (f : α → M) (L : List (List α)) :
    (L.flatten.map f).sum = (L.map fun l => (l.map f).sum).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

/-- A sum over the list of all darts of a diagram is the sum over the type of darts. -/
theorem sum_map_allDarts {M : Type*} [AddCommMonoid M] (D : TangleB.PD a b) (f : D.Dart → M) :
    ((allDarts D).map f).sum = ∑ d, f d := by
  have h4 : ∀ g : ZMod 4 → M, ∑ k, g k = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  have hR : ∑ d : D.Dart, f d
      = ∑ c : Fin D.numCrossings, (f (Sum.inl (c, 0)) + f (Sum.inl (c, 1)) + f (Sum.inl (c, 2))
          + f (Sum.inl (c, 3)))
        + (∑ i : Fin a, f (Sum.inr (Sum.inl i)) + ∑ j : Fin b, f (Sum.inr (Sum.inr j))) := by
    rw [Fintype.sum_sum_type f, Fintype.sum_sum_type fun p => f (Sum.inr p),
      Fintype.sum_prod_type fun x => f (Sum.inl x)]
    simp only [h4]
  rw [hR]
  unfold allDarts
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_map_flatten,
    List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn, List.sum_ofFn,
    add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  abel

namespace Marking

variable {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)

/-- Different end points of the diagram are different marks. -/
theorem boundaryMark_injective : Function.Injective (m.boundaryMark o) :=
  Sum.inl_injective

/-- The first mark on an oriented segment that starts at an end point of the diagram is that end
point. -/
theorem firstMark_of_boundary (p : Fin a ⊕ Fin b) (h : o.out (Sum.inr p) = true) :
    m.firstMark o ⟨Sum.inr p, h⟩ = m.boundaryMark o p := by
  simp [firstMark, arcMarks]

/-- The marks on an oriented segment that ends at an end point of the diagram end with that end
point. -/
theorem arcMarks_of_edge (e : {d : D.Dart // o.out d = true}) (p : Fin a ⊕ Fin b)
    (h : D.edge e.1 = Sum.inr p) :
    m.arcMarks o e = ((match e.1 with
      | Sum.inr p => [m.boundaryMark o p]
      | Sum.inl _ => []) ++ List.ofFn (m.arcMark o e)) ++ [m.boundaryMark o p] := by
  unfold arcMarks
  simp only [h]
  rfl

/-- The last mark on an oriented segment that ends at an end point of the diagram is that end
point. -/
theorem lastMark_of_edge (e : {d : D.Dart // o.out d = true}) (p : Fin a ⊕ Fin b)
    (h : D.edge e.1 = Sum.inr p) : m.lastMark o e = m.boundaryMark o p := by
  simp [lastMark, m.arcMarks_of_edge o e p h]

/-- The mark next to an end point of the diagram is that end point. -/
theorem nearMark_boundary (p : Fin a ⊕ Fin b) :
    m.nearMark o (Sum.inr p) = m.boundaryMark o p := by
  unfold nearMark
  split_ifs with h
  · exact m.firstMark_of_boundary o p h
  · exact m.lastMark_of_edge o _ p (D.edge_edge _)

/-- The mark next to the end of an oriented segment is the last mark on the segment. -/
theorem nearMark_edge (e : {d : D.Dart // o.out d = true}) :
    m.nearMark o (D.edge e.1) = m.lastMark o e := by
  have h : ¬ o.out (D.edge e.1) = true := by
    rw [o.out_edge, e.2]
    simp
  unfold nearMark
  rw [dif_neg h]
  congr 1
  exact Subtype.ext (D.edge_edge e.1)

/-- The mark next to the start of an oriented segment is the first mark on the segment. -/
theorem nearMark_start (e : {d : D.Dart // o.out d = true}) :
    m.nearMark o e.1 = m.firstMark o e := by
  unfold nearMark
  rw [dif_pos e.2]

/-- The sum of `T i - T j` over the arcs `j → i` of the oriented segment that starts at the dart
`d` is the difference of the values of `T` at the marks next to the two ends of the segment. -/
theorem sum_map_arcsAt {M : Type*} [AddCommGroup M] (T : m.Mark o → M) (d : D.Dart) :
    ((m.arcsAt o d).map fun p => T p.2 - T p.1).sum
      = if o.out d = true then T (m.nearMark o (D.edge d)) - T (m.nearMark o d) else 0 := by
  unfold arcsAt
  split_ifs with h
  · rw [sum_map_zip_tail_sub T _ (m.arcMarks_ne_nil o ⟨d, h⟩)]
    rw [m.nearMark_edge o ⟨d, h⟩, m.nearMark_start o ⟨d, h⟩]
    rfl
  · simp

/-- The sum of `T i - T j` over the arcs `j → i` of a closed component without crossings
vanishes. -/
theorem sum_map_loopArcs {M : Type*} [AddCommGroup M] (T : m.Mark o → M) (l : Fin D.loops) :
    ((m.loopArcs o l).map fun p => T p.2 - T p.1).sum = 0 := by
  unfold loopArcs
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (finRotate (m.loopMarks l)) fun r => T (m.loopMark o l r)

/-- The sum of `T i - T j` over all arcs `j → i` of a marked oriented diagram: each dart `d`
contributes the value of `T` at the mark next to it, with the sign `+` if the strand is directed
towards `d` and `-` if it is directed away from `d`. -/
theorem sum_map_arcs {M : Type*} [AddCommGroup M] (T : m.Mark o → M) :
    ((m.arcs o).map fun p => T p.2 - T p.1).sum
      = ∑ d : D.Dart, if o.out d = true then -T (m.nearMark o d) else T (m.nearMark o d) := by
  have hloops : (((List.ofFn (m.loopArcs o)).flatten).map fun p => T p.2 - T p.1).sum = 0 := by
    rw [sum_map_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_eq_zero fun l _ => m.sum_map_loopArcs o T l
  have hdarts : (((allDarts D).flatMap (m.arcsAt o)).map fun p => T p.2 - T p.1).sum
      = ∑ d : D.Dart,
          if o.out d = true then T (m.nearMark o (D.edge d)) - T (m.nearMark o d) else 0 := by
    rw [List.flatMap_def, sum_map_flatten, List.map_map, sum_map_allDarts]
    exact Finset.sum_congr rfl fun d _ => m.sum_map_arcsAt o T d
  have hedge : ∑ d : D.Dart, (if o.out d = true then T (m.nearMark o (D.edge d)) else 0)
      = ∑ d : D.Dart, if o.out d = true then 0 else T (m.nearMark o d) := by
    have hinv : Function.Involutive D.edge := D.edge_edge
    rw [← Equiv.sum_comp (Function.Involutive.toPerm D.edge hinv)
      fun d => if o.out d = true then (0 : M) else T (m.nearMark o d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Function.Involutive.coe_toPerm, o.out_edge]
    cases o.out d <;> simp
  unfold arcs
  rw [List.map_append, List.sum_append, hloops, add_zero, hdarts]
  have hsplit : ∀ d : D.Dart,
      (if o.out d = true then T (m.nearMark o (D.edge d)) - T (m.nearMark o d) else 0)
        = (if o.out d = true then T (m.nearMark o (D.edge d)) else 0)
          - (if o.out d = true then T (m.nearMark o d) else 0) := by
    intro d
    split_ifs <;> simp
  simp only [hsplit]
  rw [Finset.sum_sub_distrib, hedge, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- At a crossing of an oriented diagram, the values of `T` at the marks next to the two outgoing
darts minus its values at the marks next to the two incoming darts is the signed sum of the
values of `T` over the four darts at the crossing. -/
theorem crossing_sum_eq {M : Type*} [AddCommGroup M] (T : m.Mark o → M) (c : D.Crossing) :
    T (m.nearMark o (Sum.inl (c, outIndex o c + 1))) + T (m.nearMark o (Sum.inl (c, outIndex o c)))
        - T (m.nearMark o (Sum.inl (c, outIndex o c + 3)))
        - T (m.nearMark o (Sum.inl (c, outIndex o c + 2)))
      = ∑ k : ZMod 4, if o.out (Sum.inl (c, k)) = true then T (m.nearMark o (Sum.inl (c, k)))
          else -T (m.nearMark o (Sum.inl (c, k))) := by
  have h4 : ∀ g : ZMod 4 → M, ∑ k, g k = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  have h2 : o.out (Sum.inl (c, 2)) = !o.out (Sum.inl (c, 0)) := o.out_opp (c, 0)
  have h3 : o.out (Sum.inl (c, 3)) = !o.out (Sum.inl (c, 1)) := o.out_opp (c, 1)
  rw [h4]
  unfold outIndex
  cases h0 : o.out (Sum.inl (c, 0)) <;> cases h1 : o.out (Sum.inl (c, 1)) <;>
    rw [h0] at h2 <;> rw [h1] at h3 <;> simp only [Bool.not_true, Bool.not_false] at h2 h3
  · have e1 : ((2 : ZMod 4) + 1) = 3 := by decide
    have e2 : ((2 : ZMod 4) + 2) = 0 := by decide
    have e3 : ((2 : ZMod 4) + 3) = 1 := by decide
    simp only [h2, h3, if_true, if_false, e1, e2, e3, Bool.false_eq_true]
    abel
  · have e1 : ((1 : ZMod 4) + 1) = 2 := by decide
    have e2 : ((1 : ZMod 4) + 2) = 3 := by decide
    have e3 : ((1 : ZMod 4) + 3) = 0 := by decide
    simp only [h2, h3, if_true, if_false, e1, e2, e3, Bool.false_eq_true]
    abel
  · have e1 : ((3 : ZMod 4) + 1) = 0 := by decide
    have e2 : ((3 : ZMod 4) + 2) = 1 := by decide
    have e3 : ((3 : ZMod 4) + 3) = 2 := by decide
    simp only [h2, h3, if_true, if_false, e1, e2, e3, Bool.false_eq_true]
    abel
  · have e1 : ((0 : ZMod 4) + 1) = 1 := by decide
    have e2 : ((0 : ZMod 4) + 2) = 2 := by decide
    have e3 : ((0 : ZMod 4) + 3) = 3 := by decide
    simp only [h2, h3, if_true, if_false, e1, e2, e3, Bool.false_eq_true]
    abel

/-- The signed sum over the crossings and the arcs of a marked oriented diagram: at every mark
away from the end points of the diagram the contributions cancel, and the end point `p` is left
with the sign `-` if the strand starts at `p` and `+` if it ends there. -/
theorem sum_crossings_add_sum_arcs {M : Type*} [AddCommGroup M] (T : m.Mark o → M) :
    ∑ c : D.Crossing,
        (T (m.nearMark o (Sum.inl (c, outIndex o c + 1)))
          + T (m.nearMark o (Sum.inl (c, outIndex o c)))
          - T (m.nearMark o (Sum.inl (c, outIndex o c + 3)))
          - T (m.nearMark o (Sum.inl (c, outIndex o c + 2))))
      + ((m.arcs o).map fun p => T p.2 - T p.1).sum
      = ∑ p : Fin a ⊕ Fin b,
          if o.out (Sum.inr p) = true then -T (m.boundaryMark o p) else T (m.boundaryMark o p) := by
  rw [m.sum_map_arcs o T, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [m.crossing_sum_eq o T, m.nearMark_boundary o]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  have : ∀ c : D.Crossing,
      (∑ k : ZMod 4, (if o.out (Sum.inl (c, k)) = true then T (m.nearMark o (Sum.inl (c, k)))
          else -T (m.nearMark o (Sum.inl (c, k)))))
        + ∑ k : ZMod 4, (if o.out (Sum.inl (c, k)) = true then -T (m.nearMark o (Sum.inl (c, k)))
          else T (m.nearMark o (Sum.inl (c, k)))) = 0 := by
    intro c
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_eq_zero fun c _ => this c, zero_add]

end Marking

end KhovanovRozansky

import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Published2.Graph.Tree

/-!
# Graphs in which every edge is crossed by a potential

Let the vertices `x` of a graph carry integers `P x f`, one for each oriented edge `f`, so that
along an oriented edge `e` only the numbers of `e` and of its reverse change: the first grows by one
and the second drops by one.  Then the graph has no circuits.
-/

namespace Published2.Graph

variable {V L : Type*} {Γ : LinkGraph V L} [DecidableEq L]

/-- Along an edge path the number of `f` grows by the number of times that the path runs through
`f`, minus the number of times that it runs through the reverse of `f`. -/
theorem potential_eq_add_count {P : V → L → ℤ}
    (hP : ∀ e f, P (Γ.target e) f = P (Γ.source e) f + (if e = f then 1 else 0) -
      (if e = Γ.reverse f then 1 else 0)) {x y : V} {p : List L} (h : IsEdgePath Γ x p y) (f : L) :
    P y f = P x f + p.count f - p.count (Γ.reverse f) := by
  induction p generalizing x with
  | nil =>
    obtain rfl : x = y := h
    simp
  | cons e p ih =>
    obtain ⟨rfl, h⟩ := h
    rw [ih h, hP]
    simp only [List.count_cons, beq_iff_eq]
    split_ifs <;> push_cast <;> ring

/-- A graph with such numbers has no circuits. -/
theorem eq_nil_of_potential {P : V → L → ℤ}
    (hP : ∀ e f, P (Γ.target e) f = P (Γ.source e) f + (if e = f then 1 else 0) -
      (if e = Γ.reverse f then 1 else 0)) {x : V} {p : List L} (h : IsEdgePath Γ x p x)
    (hr : IsReduced Γ p) : p = [] := by
  induction hn : p.length using Nat.strong_induction_on generalizing x p with
  | _ n ih =>
    cases p with
    | nil => rfl
    | cons e p =>
      have h1 := potential_eq_add_count hP h e
      have h2 : Γ.reverse e ∈ e :: p := by
        rw [← List.count_pos_iff]
        have : 0 < (e :: p).count e := List.count_pos_iff.2 List.mem_cons_self
        omega
      obtain ⟨q, q', rfl⟩ := List.append_of_mem ((List.mem_cons.1 h2).resolve_left (Γ.reverse_ne e))
      obtain ⟨-, h3⟩ := h
      obtain ⟨y, h3, h4, -⟩ := (isEdgePath_append Γ).1 h3
      rw [source_reverse] at h4
      subst h4
      have h5 := ih q.length (by simp at hn; omega) h3
        (List.IsChain.left_of_append (List.IsChain.tail hr)) rfl
      subst h5
      exact absurd rfl (List.isChain_cons_cons.1 hr).1

end Published2.Graph

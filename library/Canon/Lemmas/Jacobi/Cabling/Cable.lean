import Canon.Lemmas.Jacobi.SetLegs
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin

/-!
# The cable of a diagram on the circle

A map from the legs of a Jacobi diagram on the circle to `Fin n` lifts every leg to one of the `n`
sheets of the connected `n`-fold cover of the circle. Read along the cover, the legs come sheet by
sheet, and inside one sheet in their former order: this is the cable of the diagram along the
lift. The sum of the cables over all lifts is the operation `ψ^(n)` of Bar-Natan, Le and Thurston
on diagrams.
-/

namespace Jacobi

/-- The list `l` sorted by the lap `f`: the entries of lap `0` in their order, then those of lap
`1`, and so on. -/
def lapSort {α : Type*} {n : ℕ} (f : α → Fin n) (l : List α) : List α :=
  (List.finRange n).flatMap fun j => l.filter fun a => f a = j

/-- Sorting by laps reorders the list. -/
theorem lapSort_perm {α : Type*} {n : ℕ} (f : α → Fin n) (l : List α) :
    (lapSort f l).Perm l := by
  classical
  rw [List.perm_iff_count]
  intro a
  have h : ∀ j : Fin n, List.count a (l.filter fun b => f b = j) =
      if j = f a then List.count a l else 0 := by
    intro j
    by_cases hj : j = f a
    · rw [if_pos hj, List.count_filter]
      simp [hj]
    · rw [if_neg hj, List.count_eq_zero]
      intro ha
      have hfa : f a = j := by simpa using (List.mem_filter.mp ha).2
      exact hj hfa.symm
  rw [lapSort, List.count_flatMap]
  have h' : (List.count a ∘ fun j : Fin n => l.filter fun b => f b = j) =
      fun j => if j = f a then List.count a l else 0 := funext h
  rw [h', ← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_ite_eq' Finset.univ (f a)]
  simp

namespace TangleDiagram

/-- The cable of a diagram on the circle along a lift `f` of its legs to the `n` sheets of the
connected `n`-fold cover of the circle: the same graph, with the legs listed sheet by sheet, and
inside one sheet in their former order. -/
def cable (D : TangleDiagram Unit) {n : ℕ} (f : D.L → Fin n) : TangleDiagram Unit :=
  D.setLegs () (lapSort f (D.legs ()))

/-- The legs of a cable: the legs of the diagram sorted by their sheets. -/
theorem cable_legs (D : TangleDiagram Unit) {n : ℕ} (f : D.L → Fin n) :
    (D.cable f).legs () = lapSort f (D.legs ()) :=
  setLegs_legs_self D (lapSort_perm f _)

end TangleDiagram

end Jacobi

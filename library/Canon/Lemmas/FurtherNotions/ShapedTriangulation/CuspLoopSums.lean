/-
Sums over the corners cut off by normal loops on cusps.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.SpineCalculus.EdgeWedges

/-!
# Sums along cusp loops

The corners cut off by a cusp loop, each with the weight of the parameter it carries, add up to zero
when the weight is the difference of the values of a function at the two sides that meet there.  The
circle around an end of an edge is a loop, so the equations of the edges are among those of loops.

## Main results

* `FurtherNotions.sum_cornerCount_eq_zero`, `FurtherNotions.sum_passage_eq_zero`: a sum along cusp loops and
  along all closed paths vanishes when it is a difference.
* `FurtherNotions.exists_edgeLoop`: the circle around an end of an edge.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

namespace FurtherNotions

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}

/-- A weighted sum over the corners cut off by a cusp loop is a sum over its steps. -/
theorem sum_cornerCount {R : Type*} [CommRing R] (L : T.CuspLoop) (w : T.Tet → Fin 3 → R) :
    ∑ t, ∑ j, (L.cornerCount t j : R) * w t j =
      ∑ i, -((Equiv.Perm.sign (L.step i).2 : ℤ) : R) *
        w (L.step i).1 (leadingEdge (L.step i).2).parameterIndex := by
  classical
  simp only [CuspLoop.cornerCount, Int.cast_sum, Finset.sum_mul]
  calc ∑ t, ∑ j, ∑ i, ((if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
        then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0 : ℤ) : R) * w t j
      = ∑ i, ∑ t, ∑ j, ((if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
          then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0 : ℤ) : R) * w t j := by
        rw [Finset.sum_comm (s := (univ : Finset (Fin (L.n + 1))))]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => by
        simp [ite_and, Finset.sum_ite_eq, ite_mul]

/-- The side of a truncation triangle where the step after `s` enters: the tetrahedron, the vertex
and the number of the side. -/
def nextSide (T : GluedTetrahedra N) (s : T.Tet × Equiv.Perm (Fin 4)) : T.Tet × Fin 4 × Fin 4 :=
  ((T.neighbourSide s.1 (s.2 3)).1, T.gluingPerm s.1 (s.2 3) (s.2 0),
    (T.neighbourSide s.1 (s.2 3)).2)

/-- A weighted sum over the corners cut off by cusp loops vanishes when the weight of each corner
is the difference of the values of a function at the two sides that meet there. -/
theorem sum_cornerCount_eq_zero {R : Type*} [CommRing R] {w : T.Tet → Fin 3 → R}
    {φ : T.Tet × Fin 4 × Fin 4 → R}
    (h : ∀ s : T.Tet × Equiv.Perm (Fin 4), φ (nextSide T s) = φ (s.1, s.2 0, s.2 2) -
      ((Equiv.Perm.sign s.2 : ℤ) : R) * w s.1 (leadingEdge s.2).parameterIndex) (L : T.CuspLoop) :
    ∑ t, ∑ j, (L.cornerCount t j : R) * w t j = 0 := by
  have hs : ∀ i, -((Equiv.Perm.sign (L.step i).2 : ℤ) : R) *
      w (L.step i).1 (leadingEdge (L.step i).2).parameterIndex =
        φ ((L.step (i + 1)).1, (L.step (i + 1)).2 0, (L.step (i + 1)).2 2) -
          φ ((L.step i).1, (L.step i).2 0, (L.step i).2 2) := fun i => by
    have e : nextSide T (L.step i) =
        ((L.step (i + 1)).1, (L.step (i + 1)).2 0, (L.step (i + 1)).2 2) := by
      rw [nextSide, ← L.vertex_step_succ i, ← L.tet_step_succ i]
    rw [← e, h]
    ring
  rw [sum_cornerCount, Finset.sum_congr rfl fun i _ => hs i, Finset.sum_sub_distrib,
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (L.n + 1)))
      (fun i => φ ((L.step (i + 1)).1, (L.step (i + 1)).2 0, (L.step (i + 1)).2 2))
      (fun i => φ ((L.step i).1, (L.step i).2 0, (L.step i).2 2)) fun _ => rfl, sub_self]

/-- The same for integer multiples of one number. -/
theorem sum_cornerCount_mul_eq_zero {w : T.Tet → Fin 3 → ℂ} {c : T.Tet → Fin 3 → ℤ} {u : ℂ}
    (hw : ∀ t j, w t j = c t j * u) {φ : T.Tet × Fin 4 × Fin 4 → ℤ}
    (h : ∀ s : T.Tet × Equiv.Perm (Fin 4), φ (nextSide T s) = φ (s.1, s.2 0, s.2 2) -
      (Equiv.Perm.sign s.2 : ℤ) * c s.1 (leadingEdge s.2).parameterIndex) (L : T.CuspLoop) :
    ∑ t, ∑ j, (L.cornerCount t j : ℂ) * w t j = 0 := by
  have h1 := sum_cornerCount_eq_zero (R := ℤ) (w := c) (φ := φ) (by simpa using h) L
  simp only [hw, ← mul_assoc, ← Finset.sum_mul]
  exact mul_eq_zero_of_left (by exact_mod_cast h1) u

/-- A sum over the passages of a closed path through the faces vanishes when each term is the
difference of the values of a function at the two sides of the passage. -/
theorem sum_passage_eq_zero {R : Type*} [AddCommGroup R] {p : T.Tet × Equiv.Perm (Fin 4) → R}
    {ψ : T.Tet × Fin 4 → R}
    (h : ∀ s : T.Tet × Equiv.Perm (Fin 4),
      ψ (T.neighbourSide s.1 (s.2 3)) = ψ (s.1, s.2 2) + p s)
    {m : ℕ} {γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)}
    (hγ : ∀ k, ((γ (k + 1)).1, (γ (k + 1)).2 2) = T.neighbourSide (γ k).1 ((γ k).2 3)) :
    ∑ k, p (γ k) = 0 := by
  have hs : ∀ k, p (γ k) = ψ ((γ (k + 1)).1, (γ (k + 1)).2 2) - ψ ((γ k).1, (γ k).2 2) :=
    fun k => by rw [hγ k, h, add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun k _ => hs k, Finset.sum_sub_distrib,
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (m + 1)))
      (fun k => ψ ((γ (k + 1)).1, (γ (k + 1)).2 2)) (fun k => ψ ((γ k).1, (γ k).2 2))
      fun _ => rfl, sub_self]

/-- **The circle around an end of an edge** is a cusp loop whose corner counts are the incidence
numbers of the edge. -/
theorem exists_edgeLoop (hT : T.IsOrientedIdeal) (e : T.Edge) :
    ∃ L : T.CuspLoop, ∀ t j, L.cornerCount t j = T.edgeCount e t j := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w : T.Wedge, edgeAtWedge w = e := by
    obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
    have h : ∀ s : TetEdge, ∃ π : Equiv.Perm (Fin 4),
        Equiv.Perm.sign π = 1 ∧ leadingEdge π = s := by decide +kernel
    obtain ⟨π, hπ, rfl⟩ := h s
    exact ⟨⟨t, π, hπ⟩, rfl⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (wedgePeriod_pos hT w).ne'
  let u : ℕ → T.Wedge := fun i => (nextWedgePerm hT ^ i) w
  have hu : ∀ i : Fin (n + 1), u (i + 1 : Fin (n + 1)) = nextWedge hT (u i) := fun i => by
    have h1 : u (i.val + 1) = nextWedge hT (u i) := by
      simp only [u, pow_succ', Equiv.Perm.mul_apply]
      rfl
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · rw [← h1, Fin.last_add_one]
      simpa [u, hn] using (pow_wedgePeriod hT w).symm
    · rw [← h1, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)]
  let L : T.CuspLoop :=
    { n := n
      step := fun i => ((u i).1, (u i).2.1 * Equiv.swap 2 3)
      ideal_step := fun i => hT.1 _ _
      tet_step_succ := fun i => by
        have h := nextWedge_three hT (u i)
        rw [← hu] at h
        simpa [Equiv.Perm.mul_apply] using h
      vertex_step_succ := fun i => by
        rw [hu]
        simp [nextWedge, Equiv.Perm.mul_apply, show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide] }
  refine ⟨L, fun t j => ?_⟩
  have h := sum_cycle_eq hT (fun t' j' => if t' = t ∧ j' = j then (1 : ℤ) else 0) w
  rw [sum_wedgeCycle, hn, Finset.sum_range] at h
  rw [Fintype.sum_eq_single t fun t' ht => by simp [ht],
    Fintype.sum_eq_single j fun j' hj => by simp [hj]] at h
  simp only [true_and, if_true, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : ∀ π : Equiv.Perm (Fin 4), leadingEdge (π * Equiv.swap 2 3) = leadingEdge π := by
    decide +kernel
  have hs : Equiv.Perm.sign ((u i).2.1 * Equiv.swap 2 3) = -1 := by
    rw [Equiv.Perm.sign_mul, (u i).2.2, Equiv.Perm.sign_swap (by decide), one_mul]
  simp only [L, hl, hs]
  rfl

end FurtherNotions

end

/-
Edge paths of the square lattice on the torus and their lifts to the plane.
-/
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Cycle
import Canon.Published2.TorusLattice.ElementaryHomotopy
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Edge paths and their lifts

An edge path of the square lattice on the torus is read on a lift to the plane, where its steps are
differences of lattice points.  Elementary homotopies between paths with the same number of steps
exchange the two steps at a corner.

## Main definitions and results

* `Published2.Links.TorusLattice.vertex`: the vertex of the lattice on the torus below a point.
* `Published2.Links.TorusLattice.squares`: the squares that contain a hole.
* `Published2.Links.TorusLattice.path`: the steps of a path in the plane.
* `Published2.Links.TorusLattice.elementaryHomotopy_iff`
-/

open Canon.Skein.Torus.Lattice Published2.TorusLattice

namespace Published2.Links.TorusLattice

/-! ### Steps -/

/-- The unit steps of the plane. -/
def planeStep : Fin 4 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- The number of a unit step. -/
def stepNumber (d : ℤ × ℤ) : Fin 4 :=
  if d = (1, 0) then 0 else if d = (0, 1) then 1 else if d = (-1, 0) then 2 else 3

theorem stepNumber_planeStep (k : Fin 4) : stepNumber (planeStep k) = k := by
  fin_cases k <;> decide

theorem planeStep_stepNumber {d : ℤ × ℤ} (h : IsStep d) : planeStep (stepNumber d) = d := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem planeStep_injective : Function.Injective planeStep :=
  Function.LeftInverse.injective stepNumber_planeStep

theorem planeStep_add_two (k : Fin 4) : planeStep (k + 2) = -planeStep k := by
  fin_cases k <;> decide

/-- Two steps that are neither equal nor opposite are a quarter turn apart. -/
theorem eq_add_one_or : ∀ k l : Fin 4, k ≠ l → l ≠ k + 2 → l = k + 1 ∨ k = l + 1 := by
  decide

/-! ### Vertices and squares -/

variable {N : ℤ × ℤ}

/-- The vertex of the lattice on the torus below a lattice point of the plane. -/
def vertex (N p : ℤ × ℤ) : ZMod N.1.natAbs × ZMod N.2.natAbs := (p.1, p.2)

theorem vertex_eq_iff {p q : ℤ × ℤ} : vertex N p = vertex N q ↔ Cong N p q := by
  simp only [vertex, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natAbs_dvd, Cong]
  rw [← dvd_neg, neg_sub, ← dvd_neg (a := N.2), neg_sub]

theorem vertex_add_planeStep (p : ℤ × ℤ) (k : Fin 4) :
    vertex N (p + planeStep k) = vertex N p + step k := by
  fin_cases k <;> simp [vertex, planeStep, step]

/-- The squares of the lattice on the torus that contain a hole, for holes given by points of the
doubled lattice. -/
def squares (N : ℤ × ℤ) (H : Set (ℤ × ℤ)) : Set (ZMod N.1.natAbs × ZMod N.2.natAbs) :=
  {v | ∃ p, vertex N p = v ∧ Blocked N H (p + p + (1, 1))}

theorem vertex_mem_squares {H : Set (ℤ × ℤ)} {p : ℤ × ℤ} :
    vertex N p ∈ squares N H ↔ Blocked N H (p + p + (1, 1)) := by
  refine ⟨fun ⟨q, hq, h, hh, hc⟩ => ⟨h, hh, hc.trans ?_⟩, fun h => ⟨p, rfl, h⟩⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := vertex_eq_iff.1 hq
  refine ⟨⟨a, ?_⟩, b, ?_⟩
  · simp only [Prod.fst_add]
    linear_combination 2 * ha
  · simp only [Prod.snd_add]
    linear_combination 2 * hb

/-- The square at a left turn. -/
theorem vertex_add_mem_squares {H : Set (ℤ × ℤ)} (p : ℤ × ℤ) (k : Fin 4) :
    vertex N p + ![0, (-1, 0), (-1, -1), (0, -1)] k ∈ squares N H ↔
      Blocked N H (p + p + planeStep k + planeStep (k + 1)) := by
  have e : vertex N p + ![0, (-1, 0), (-1, -1), (0, -1)] k =
      vertex N (p + ![0, (-1, 0), (-1, -1), (0, -1)] k) := by
    fin_cases k <;> simp [vertex]
  rw [e, vertex_mem_squares]
  refine iff_of_eq (congrArg _ ?_)
  fin_cases k <;> ext <;> simp [planeStep] <;> ring

/-! ### Elementary homotopies at a corner -/

variable {H : Set (ℤ × ℤ)}

/-- The two steps at a corner are exchanged across a square without a hole. -/
theorem elementaryHomotopy_corner {u : ℤ × ℤ} {k l : Fin 4} (hkl : l = k + 1 ∨ k = l + 1)
    (h : ¬Blocked N H (u + u + planeStep k + planeStep l)) (w : List (Fin 4)) :
    ElementaryHomotopy (squares N H) (vertex N u) (k :: l :: w) (l :: k :: w) := by
  rcases hkl with rfl | rfl
  · exact .corner _ _ _ (mt (vertex_add_mem_squares u k).1 h)
  · refine .symm (.corner _ _ _ (mt (vertex_add_mem_squares u l).1 ?_))
    rwa [add_right_comm]

/-- **Elementary homotopies between paths with the same number of steps** exchange two steps at a
corner across a square without a hole. -/
theorem elementaryHomotopy_iff {u : ℤ × ℤ} {w w' : List (Fin 4)} (hw : w.length = w'.length) :
    ElementaryHomotopy (squares N H) (vertex N u) w w' ↔
      ∃ (a b : List (Fin 4)) (k l : Fin 4), w = a ++ k :: l :: b ∧ w' = a ++ l :: k :: b ∧
        (l = k + 1 ∨ k = l + 1) ∧ ¬Blocked N H ((u + (a.map planeStep).sum) +
          (u + (a.map planeStep).sum) + planeStep k + planeStep l) := by
  constructor
  · intro h
    generalize hv : vertex N u = v at h
    induction h generalizing u with
    | backtrack =>
      simp only [List.length_cons] at hw
      omega
    | corner v k w h =>
      subst hv
      exact ⟨[], w, k, k + 1, rfl, rfl, .inl rfl, by
        simpa using mt (vertex_add_mem_squares u k).2 h⟩
    | symm _ ih =>
      obtain ⟨a, b, k, l, h₁, h₂, hkl, h⟩ := ih hw.symm hv
      exact ⟨a, b, l, k, h₂, h₁, hkl.symm, by rwa [add_right_comm]⟩
    | cons k _ ih =>
      obtain ⟨a, b, k', l, rfl, rfl, hkl, h⟩ := ih (u := u + planeStep k) (by simpa using hw)
        (by rw [vertex_add_planeStep, hv])
      exact ⟨k :: a, b, k', l, rfl, rfl, hkl, by simpa [add_assoc] using h⟩
  · rintro ⟨a, b, k, l, rfl, rfl, hkl, h⟩
    induction a generalizing u with
    | nil => exact elementaryHomotopy_corner hkl (by simpa using h) b
    | cons k' a ih =>
      refine .cons k' ?_
      rw [← vertex_add_planeStep]
      exact ih (by simp) (by simpa [add_assoc] using h)

/-! ### The steps of a path -/

/-- The steps of a path in the plane, of given length, from a given time on. -/
def path (p : ℤ → ℤ × ℤ) : ℤ → ℕ → List (Fin 4)
  | _, 0 => []
  | i, n + 1 => stepNumber (p (i + 1) - p i) :: path p (i + 1) n

variable {p q : ℤ → ℤ × ℤ}

@[simp]
theorem length_path (i : ℤ) (n : ℕ) : (path p i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [path, ih]

/-- Paths with the same points from a time on have the same steps. -/
theorem path_congr {i j : ℤ} {n : ℕ} (h : ∀ s : ℕ, s ≤ n → p (i + s) = q (j + s)) :
    path p i n = path q j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    push_cast at h0 h1
    rw [add_zero, add_zero] at h0
    rw [path, path, h0, h1, ih fun s hs => ?_]
    have := h (s + 1) (by omega)
    push_cast at this
    rwa [add_right_comm, add_assoc, add_right_comm, add_assoc]

/-- The points of a path are reached by its steps. -/
theorem add_sum_take_path (hp : ∀ i, IsStep (p (i + 1) - p i)) (i : ℤ) {n s : ℕ} (hs : s ≤ n) :
    p i + (((path p i n).take s).map planeStep).sum = p (i + s) := by
  induction s generalizing i n with
  | zero => simp
  | succ s ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := ih (i + 1) (n := n) (by omega)
    simp only [path, List.take_succ_cons, List.map_cons, List.sum_cons, planeStep_stepNumber (hp i)]
    rw [← add_assoc, add_sub_cancel, this]
    push_cast
    congr 1
    ring

end Published2.Links.TorusLattice

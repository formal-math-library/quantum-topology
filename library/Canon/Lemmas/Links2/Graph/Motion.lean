import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Lemmas.Links2.Graph.Realization

/-!
# Motion along an edge path

The motion along an edge path of a graph, in the geometric realization of the graph, that takes a
unit of time for every edge. -/

namespace Published2.Graph

open Realization unitInterval

variable {V L : Type*} (Γ : LinkGraph V L)

/-- The motion along the list `p` of oriented edges that begins at the vertex `x` at the time `0`,
runs along one edge in each unit of time and rests at the end. -/
noncomputable def motion (x : V) : List L → ℝ → Realization Γ
  | [], _ => vertex Γ x
  | e :: p, t => if t ≤ 1 then edgePoint Γ e (Set.projIcc 0 1 zero_le_one t)
      else motion (Γ.target e) p (t - 1)

variable {Γ} {x y : V} {p : List L}

/-- The motion along an edge path begins at its start. -/
theorem motion_zero (h : IsEdgePath Γ x p y) : motion Γ x p 0 = vertex Γ x := by
  cases p with
  | nil => rfl
  | cons e p => simp [motion, edgePoint_zero, h.1]

/-- After the first edge the motion is that along the rest of the path. -/
theorem motion_cons {e : L} (h : IsEdgePath Γ x (e :: p) y) {t : ℝ} (ht : 1 ≤ t) :
    motion Γ x (e :: p) t = motion Γ (Γ.target e) p (t - 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [motion, edgePoint_one, motion_zero h.2]
  · simp [motion, ht.not_ge]

/-- The motion along an edge path arrives at its end after all edges. -/
theorem motion_length (h : IsEdgePath Γ x p y) : motion Γ x p p.length = vertex Γ y := by
  induction p generalizing x with
  | nil => rw [show x = y from h]; rfl
  | cons e p ih =>
    rw [motion_cons h (by simp), List.length_cons, Nat.cast_succ, add_sub_cancel_right, ih h.2]

/-- The motion along an edge path is continuous. -/
theorem continuous_motion (h : IsEdgePath Γ x p y) : Continuous (motion Γ x p) := by
  induction p generalizing x with
  | nil => exact continuous_const
  | cons e p ih =>
    refine Continuous.if_le ((continuous_edgePoint e).comp continuous_projIcc)
      ((ih h.2).comp (continuous_id.sub continuous_const)) continuous_id continuous_const ?_
    rintro t rfl
    simp [edgePoint_one, motion_zero h.2]

/-- In the time from `i` to `i + 1` the motion runs along the edge number `i`. -/
theorem motion_add (h : IsEdgePath Γ x p y) {i : ℕ} (hi : i < p.length) (s : I) :
    motion Γ x p (i + s) = edgePoint Γ p[i] s := by
  induction p generalizing x i with
  | nil => simp at hi
  | cons e p ih =>
    cases i with
    | zero => simp [motion, s.2.2]
    | succ i =>
      rw [motion_cons h (by push_cast; linarith [s.2.1, i.cast_nonneg (α := ℝ)]), Nat.cast_succ,
        add_right_comm, add_sub_cancel_right, ih h.2 (Nat.lt_of_succ_lt_succ hi)]
      rfl

/-- The motion along two edge paths runs along the first one until its end. -/
theorem motion_append_left {z : V} {q : List L} (h : IsEdgePath Γ x p y) (h' : IsEdgePath Γ y q z)
    {t : ℝ} (ht : t ≤ p.length) : motion Γ x (p ++ q) t = motion Γ x p t := by
  induction p generalizing x t with
  | nil =>
    obtain rfl : x = y := h
    cases q with
    | nil => rfl
    | cons e q =>
      have ht' : t ≤ 0 := by simpa using ht
      simp [motion, ht'.trans zero_le_one, Set.projIcc_of_le_left _ ht', edgePoint_zero, h'.1]
  | cons e p ih =>
    rw [List.cons_append, motion, motion, ih h.2 (by simpa [sub_le_iff_le_add] using ht)]

/-- Then it runs along the second one. -/
theorem motion_append_right {z : V} {q : List L} (h : IsEdgePath Γ x p y) (h' : IsEdgePath Γ y q z)
    {t : ℝ} (ht : p.length ≤ t) : motion Γ x (p ++ q) t = motion Γ y q (t - p.length) := by
  induction p generalizing x t with
  | nil => rw [show x = y from h]; simp
  | cons e p ih =>
    have ht' : (p.length : ℝ) + 1 ≤ t := by simpa using ht
    rw [List.cons_append, motion_cons (y := z)
      ⟨h.1, (isEdgePath_append Γ).2 ⟨y, h.2, h'⟩⟩ (by linarith [p.length.cast_nonneg (α := ℝ)]),
      ih h.2 (by linarith)]
    congr 1
    push_cast [List.length_cons]
    ring

end Published2.Graph

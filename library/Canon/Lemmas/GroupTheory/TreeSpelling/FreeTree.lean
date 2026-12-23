/-
Trees with an action that is free on the edges.
-/
import Canon.Lemmas.NormalSurfaces.Haken.EdgeForest
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic.Group

/-!
# Trees with an action that is free on the edges

A tree is a connected forest.  A group acts on it respecting the orientation of the edges, so
without inversions, and freely on the edges.  Between two vertices there is one reduced walk,
`FreeTree.path`, and an edge lies on it if and only if the colouring of the edge separates the two
vertices.

## Main results

* `TreeSpelling.FreeTree.eq_path`: a reduced walk is the path between its ends.
* `TreeSpelling.FreeTree.mem_path_iff`: the edges of a path.
* `TreeSpelling.FreeTree.path_smul`: paths are equivariant.
* `TreeSpelling.FreeTree.exists_potential`: values on the edges give functions of the vertices.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken

/-- The translate of a directed edge. -/
def moveDart {G E : Type*} [SMul G E] (g : G) (s : E × Bool) : E × Bool := (g • s.1, s.2)

/-- The opposite directed edge. -/
def flipDart {E : Type*} (s : E × Bool) : E × Bool := (s.1, !s.2)

section Dart

variable {G E : Type*} [Group G] [MulAction G E]

@[simp] theorem moveDart_fst (g : G) (s : E × Bool) : (moveDart g s).1 = g • s.1 := rfl

@[simp] theorem moveDart_snd (g : G) (s : E × Bool) : (moveDart g s).2 = s.2 := rfl

@[simp] theorem moveDart_one (s : E × Bool) : moveDart (1 : G) s = s := by simp [moveDart]

theorem moveDart_mul (g h : G) (s : E × Bool) :
    moveDart (g * h) s = moveDart g (moveDart h s) := by simp [moveDart, mul_smul]

theorem moveDart_flipDart (g : G) (s : E × Bool) :
    moveDart g (flipDart s) = flipDart (moveDart g s) := rfl

theorem moveDart_injective (g : G) : Function.Injective (moveDart g : E × Bool → E × Bool) :=
  fun s t h => Prod.ext (MulAction.injective g (congrArg Prod.fst h))
    ((congrArg Prod.snd h :) : s.2 = t.2)

end Dart

@[simp] theorem flipDart_fst {E : Type*} (s : E × Bool) : (flipDart s).1 = s.1 := rfl

@[simp] theorem flipDart_snd {E : Type*} (s : E × Bool) : (flipDart s).2 = !s.2 := rfl

@[simp] theorem flipDart_flipDart {E : Type*} (s : E × Bool) : flipDart (flipDart s) = s := by
  simp [flipDart]

/-- A tree with edges `E` and vertices `V`, with an action of `G` that respects the orientation
and is free on the edges. -/
structure FreeTree (G E V : Type*) [Group G] [MulAction G E] [MulAction G V] extends
    EdgeForest E V where
  ends_smul : ∀ (g : G) (e : E) (b : Bool), ends (g • e) b = g • ends e b
  connected : ∀ x y, ∃ l, IsEdgeWalk ends x l y
  free : ∀ (g : G) (e : E), g • e = e → g = 1

namespace FreeTree

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V] (T : FreeTree G E V)

/-- The vertex from which a directed edge starts. -/
abbrev tail (s : E × Bool) : V := T.ends s.1 (!s.2)

/-- The vertex at which a directed edge arrives. -/
abbrev head (s : E × Bool) : V := T.ends s.1 s.2

theorem head_moveDart (g : G) (s : E × Bool) : T.head (moveDart g s) = g • T.head s :=
  T.ends_smul g s.1 s.2

theorem tail_moveDart (g : G) (s : E × Bool) : T.tail (moveDart g s) = g • T.tail s :=
  T.ends_smul g s.1 (!s.2)

include T in
/-- An element is determined by the image of one edge. -/
theorem smul_left_cancel {g h : G} {e : E} (H : g • e = h • e) : g = h :=
  (inv_mul_eq_one.1 (T.free (h⁻¹ * g) e (by rw [mul_smul, H, inv_smul_smul]))).symm

variable {T}

theorem isEdgeWalk_moveDart (g : G) {x y : V} {l : List (E × Bool)}
    (hl : IsEdgeWalk T.ends x l y) :
    IsEdgeWalk T.ends (g • x) (l.map (moveDart g)) (g • y) := by
  induction l generalizing x with
  | nil => exact congrArg (g • ·) hl
  | cons s l ih =>
    exact ⟨by rw [moveDart_fst, moveDart_snd, T.ends_smul, hl.1],
      by rw [moveDart_fst, moveDart_snd, T.ends_smul]; exact ih hl.2⟩

theorem isEdgeWalk_reverse {x y : V} {l : List (E × Bool)} (hl : IsEdgeWalk T.ends x l y) :
    IsEdgeWalk T.ends y (l.map flipDart).reverse x := by
  induction l generalizing x with
  | nil => exact Eq.symm hl
  | cons s l ih =>
    rw [List.map_cons, List.reverse_cons]
    exact (ih hl.2).append ⟨by simp, hl.1⟩

theorem isReducedWalk_moveDart (g : G) {l : List (E × Bool)} (hl : IsReducedWalk l) :
    IsReducedWalk (l.map (moveDart g)) := by
  show List.IsChain _ _
  rw [List.map_map, show Prod.fst ∘ moveDart g = (g • ·) ∘ (Prod.fst : E × Bool → E) from rfl,
    ← List.map_map, List.isChain_map]
  exact hl.imp fun a b hab h => hab (MulAction.injective g h)

theorem isReducedWalk_reverse {l : List (E × Bool)} (hl : IsReducedWalk l) :
    IsReducedWalk (l.map flipDart).reverse := by
  show List.IsChain _ _
  rw [List.map_reverse, List.map_map, List.isChain_reverse]
  exact hl.imp fun a b hab => Ne.symm hab

variable (T)

theorem exists_path (x y : V) : ∃ l, IsEdgeWalk T.ends x l y ∧ (l.map Prod.fst).Nodup :=
  T.exists_nodup (T.connected x y).choose_spec

/-- The reduced walk from one vertex to another. -/
noncomputable def path (x y : V) : List (E × Bool) := (T.exists_path x y).choose

theorem path_walk (x y : V) : IsEdgeWalk T.ends x (T.path x y) y :=
  (T.exists_path x y).choose_spec.1

theorem path_nodup (x y : V) : ((T.path x y).map Prod.fst).Nodup :=
  (T.exists_path x y).choose_spec.2

theorem path_reduced (x y : V) : IsReducedWalk (T.path x y) := (T.path_nodup x y).isChain

variable {T}

/-- **A reduced walk is the path between its ends.** -/
theorem eq_path {x y : V} {l : List (E × Bool)} (hl : IsEdgeWalk T.ends x l y)
    (hr : IsReducedWalk l) : l = T.path x y :=
  T.eq_of_nodup hl (T.nodup_of_isReducedWalk hl hr) (T.path_walk x y) (T.path_nodup x y)

theorem path_self (x : V) : T.path x x = [] :=
  T.eq_nil_of_nodup_closed (T.path_walk x x) (T.path_nodup x x)

theorem path_ne_nil {x y : V} (h : x ≠ y) : T.path x y ≠ [] := fun hnil =>
  h (by simpa [hnil] using T.path_walk x y)

/-- Paths are equivariant. -/
theorem path_smul (g : G) (x y : V) :
    T.path (g • x) (g • y) = (T.path x y).map (moveDart g) :=
  (eq_path (isEdgeWalk_moveDart g (T.path_walk x y))
    (isReducedWalk_moveDart g (T.path_reduced x y))).symm

/-- An edge lies on a path if and only if it separates the ends. -/
theorem mem_path_iff {x y : V} {e : E} :
    e ∈ (T.path x y).map Prod.fst ↔ T.colour e x ≠ T.colour e y :=
  ⟨T.colour_ne_of_mem (T.path_walk x y) (T.path_nodup x y), fun h =>
    by_contra fun he => h (T.colour_eq_of_notMem (T.path_walk x y) he)⟩

/-- Every walk uses the edges of the path between its ends. -/
theorem mem_of_mem_path {x y : V} {l : List (E × Bool)} (hl : IsEdgeWalk T.ends x l y) {e : E}
    (he : e ∈ (T.path x y).map Prod.fst) : e ∈ l.map Prod.fst :=
  by_contra fun h => mem_path_iff.1 he (T.colour_eq_of_notMem hl h)

/-- The path through a third vertex covers the direct path. -/
theorem mem_path_or {x y z : V} {e : E} (h : e ∈ (T.path x z).map Prod.fst) :
    e ∈ (T.path x y).map Prod.fst ∨ e ∈ (T.path y z).map Prod.fst := by
  simp only [mem_path_iff] at *
  by_contra! hc
  exact h (hc.1.trans hc.2)

theorem mem_path_comm {x y : V} {e : E} :
    e ∈ (T.path x y).map Prod.fst ↔ e ∈ (T.path y x).map Prod.fst := by
  simp only [mem_path_iff, ne_comm]

theorem mem_path_smul {g : G} {x y : V} {e : E} :
    g • e ∈ (T.path (g • x) (g • y)).map Prod.fst ↔ e ∈ (T.path x y).map Prod.fst := by
  rw [path_smul, List.map_map, show Prod.fst ∘ moveDart g = (g • ·) ∘ (Prod.fst : E × Bool → E)
    from rfl, ← List.map_map, List.mem_map_of_injective (MulAction.injective g)]

/-- The path between the ends of an edge is that edge. -/
theorem path_ends (e : E) (b : Bool) : T.path (T.ends e (!b)) (T.ends e b) = [(e, b)] :=
  (eq_path (l := [(e, b)]) ⟨rfl, rfl⟩ (List.isChain_singleton _)).symm

variable (T)

/-- **Potentials.**  Values on the edges are differences of a function on the vertices, and
along a walk this function changes by the value of the walk. -/
theorem exists_potential {M : Type*} [Group M] (k : E → M) :
    ∃ C : V → M, (∀ e, C (T.ends e true) = C (T.ends e false) * k e) ∧
      ∀ x y l, IsEdgeWalk T.ends x l y → C y = C x * EdgeForest.walkValue k l := by
  obtain ⟨C, hC⟩ := T.toEdgeForest.exists_potential k
  refine ⟨C, hC, fun x y l hl => ?_⟩
  induction l generalizing x with
  | nil => obtain rfl : x = y := hl; simp [EdgeForest.walkValue]
  | cons s l ih =>
    obtain ⟨e, b⟩ := s
    rw [ih _ hl.2, ← hl.1]
    cases b <;> simp [EdgeForest.walkValue, hC e, mul_assoc]

end FreeTree

end TreeSpelling

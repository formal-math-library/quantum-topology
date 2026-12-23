/-
Graphs along which curves with nodes are put together.
-/
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Logic.Relation

/-!
# Graphs of curves

A curve with nodes is put together along a graph.  At a vertex there is a stable curve or a mere
point, and an edge is a sphere, whose points `0` and `∞` lie at vertices.

## Main definitions

* `GromovWitten.CurveGraph`: the graphs.
* `GromovWitten.CurveGraph.slots`: the ends of edges and the marked points at a vertex.
* `GromovWitten.CurveGraph.place`: the place of one of them among those at its vertex.
* `GromovWitten.CurveGraph.IsPoint`: the vertices without a stable curve.
* `GromovWitten.CurveGraph.numPoints`: the number of marked points of the curve at a vertex.
* `GromovWitten.CurveGraph.IsConnected`: any two vertices are joined by edges.
-/

open Function

namespace GromovWitten

/-- A **curve graph**: vertices with genera, edges with two ends at vertices, and marked points at
vertices.  The end `false` of an edge is the point `0` of its sphere, the end `true` is `∞`.  The
ends of edges and the marked points have an order, in which the curves at the vertices number
them. -/
structure CurveGraph (V E : Type) (n : ℕ) where
  /-- The genus of the curve at a vertex. -/
  genus : V → ℕ
  /-- The vertex at an end of an edge. -/
  ends : E → Bool → V
  /-- The vertex of a marked point. -/
  mark : Fin n → V
  /-- The ends of edges and the marked points in their order. -/
  order : List (E × Bool ⊕ Fin n)
  nodup_order : order.Nodup
  mem_order : ∀ x, x ∈ order

namespace CurveGraph

/-- The ends of numbered edges, and then the marked points. -/
def endsFirst (e n : ℕ) : List (Fin e × Bool ⊕ Fin n) :=
  ((List.finRange e).flatMap fun k => [(k, false), (k, true)]).map Sum.inl ++
    (List.finRange n).map Sum.inr

theorem mem_flatMap_ends {e : ℕ} (s : Fin e × Bool) :
    s ∈ (List.finRange e).flatMap fun k => [(k, false), (k, true)] := by
  obtain ⟨k, s⟩ := s
  cases s <;> simp

theorem nodup_flatMap_ends (e : ℕ) :
    ((List.finRange e).flatMap fun k => [(k, false), (k, true)]).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun k _ => by simp, ?_⟩
  refine (List.nodup_finRange e).imp fun {k l} hkl x hx hx' => hkl ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  rcases hx with rfl | rfl <;> simpa using hx'

/-- A curve graph with numbered edges, whose ends come first in the order. -/
@[simps]
def ofEnds {V : Type} {e n : ℕ} (genus : V → ℕ) (ends : Fin e → Bool → V) (mark : Fin n → V) :
    CurveGraph V (Fin e) n where
  genus := genus
  ends := ends
  mark := mark
  order := endsFirst e n
  nodup_order := by
    refine List.nodup_append'.2 ⟨(nodup_flatMap_ends e).map Sum.inl_injective,
      (List.nodup_finRange n).map Sum.inr_injective, fun x hx hx' => ?_⟩
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, -, h⟩ := List.mem_map.1 hx'
    cases h
  mem_order x := by
    rcases x with s | y
    · exact List.mem_append_left _ (List.mem_map_of_mem (mem_flatMap_ends s))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange y))

variable {V E : Type} {n : ℕ} (Γ : CurveGraph V E n)

/-- The vertex at which an end of an edge or a marked point lies. -/
def slotVertex : E × Bool ⊕ Fin n → V :=
  Sum.elim (fun s => Γ.ends s.1 s.2) Γ.mark

@[simp]
theorem slotVertex_inl (s : E × Bool) : Γ.slotVertex (.inl s) = Γ.ends s.1 s.2 :=
  rfl

@[simp]
theorem slotVertex_inr (y : Fin n) : Γ.slotVertex (.inr y) = Γ.mark y :=
  rfl

/-- Any two vertices are joined by a path of edges. -/
def IsConnected : Prop :=
  ∀ v w, Relation.EqvGen (fun a b => ∃ k, Γ.ends k false = a ∧ Γ.ends k true = b) v w

/-- If there is an edge, then an edge ends at every vertex of a connected graph. -/
theorem IsConnected.exists_ends_eq {Γ : CurveGraph V E n} (h : Γ.IsConnected) (k : E) (v : V) :
    ∃ s : E × Bool, Γ.ends s.1 s.2 = v := by
  by_contra! hv
  have key {a b : V} (hab : Relation.EqvGen
      (fun a b => ∃ k, Γ.ends k false = a ∧ Γ.ends k true = b) a b) : a = v ↔ b = v := by
    induction hab with
    | rel a b hab =>
      obtain ⟨l, rfl, rfl⟩ := hab
      exact iff_of_false (hv (l, false)) (hv (l, true))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact hv (k, false) ((key (h (Γ.ends k false) v)).2 rfl)

variable [DecidableEq V]

/-- The ends of edges and the marked points at a vertex, in their order. -/
def slots (v : V) : List (E × Bool ⊕ Fin n) :=
  Γ.order.filter fun x => Γ.slotVertex x = v

/-- A vertex is a **point** if no stable curve has its genus and its special points. -/
def IsPoint (v : V) : Prop :=
  2 * Γ.genus v + (Γ.slots v).length ≤ 2

instance : DecidablePred Γ.IsPoint := fun _ => Nat.decLe _ _

/-- The number of marked points of the curve at a vertex.  For a vertex that is a point a sphere
with three marked points is taken, which has no moduli. -/
def numPoints (v : V) : ℕ :=
  if Γ.IsPoint v then 3 else (Γ.slots v).length

variable {Γ} {v : V}

@[simp]
theorem mem_slots {x : E × Bool ⊕ Fin n} : x ∈ Γ.slots v ↔ Γ.slotVertex x = v := by
  rw [slots, List.mem_filter, decide_eq_true_iff, and_iff_right (Γ.mem_order x)]

theorem nodup_slots : (Γ.slots v).Nodup :=
  Γ.nodup_order.filter _

/-- The place of an end of an edge or a marked point at its vertex. -/
theorem exists_getElem?_slots (x : E × Bool ⊕ Fin n) :
    ∃ y < (Γ.slots (Γ.slotVertex x)).length, (Γ.slots (Γ.slotVertex x))[y]? = some x := by
  obtain ⟨y, hy, h⟩ := List.mem_iff_getElem.1 (mem_slots.2 (rfl : Γ.slotVertex x = _))
  exact ⟨y, hy, List.getElem?_eq_some_iff.2 ⟨hy, h⟩⟩

/-- What is listed at a vertex lies there. -/
theorem slotVertex_of_getElem? {x : E × Bool ⊕ Fin n} {y : ℕ} (hy : (Γ.slots v)[y]? = some x) :
    Γ.slotVertex x = v :=
  mem_slots.1 (List.mem_of_getElem? hy)

theorem numPoints_of_not_isPoint (hv : ¬ Γ.IsPoint v) : Γ.numPoints v = (Γ.slots v).length :=
  if_neg hv

variable (Γ) in
/-- The **place** of an end of an edge or a marked point among those at its vertex. -/
noncomputable def place (x : E × Bool ⊕ Fin n) : ℕ :=
  (exists_getElem?_slots (Γ := Γ) x).choose

variable (Γ) in
theorem getElem?_place (x : E × Bool ⊕ Fin n) :
    (Γ.slots (Γ.slotVertex x))[Γ.place x]? = some x :=
  (exists_getElem?_slots (Γ := Γ) x).choose_spec.2

theorem place_lt {x : E × Bool ⊕ Fin n} (hx : ¬ Γ.IsPoint (Γ.slotVertex x)) :
    Γ.place x < Γ.numPoints (Γ.slotVertex x) :=
  (exists_getElem?_slots x).choose_spec.1.trans_eq (numPoints_of_not_isPoint hx).symm

theorem place_eq {x : E × Bool ⊕ Fin n} {j : ℕ} (hj : (Γ.slots v)[j]? = some x) :
    Γ.place x = j := by
  obtain rfl := slotVertex_of_getElem? hj
  obtain ⟨hj, h1⟩ := List.getElem?_eq_some_iff.1 hj
  obtain ⟨hk, h2⟩ := List.getElem?_eq_some_iff.1 (Γ.getElem?_place x)
  exact nodup_slots.getElem_inj_iff.1 (h2.trans h1.symm)

/-- The curves at the vertices are stable. -/
theorem two_lt_numPoints (v : V) : 2 < 2 * Γ.genus v + Γ.numPoints v := by
  unfold numPoints
  split_ifs with hv
  · omega
  · exact not_le.1 hv

/-- At a vertex that is a point there are at most two ends of edges and marked points. -/
theorem eq_or_eq_of_isPoint (hv : Γ.IsPoint v) {x y z : E × Bool ⊕ Fin n}
    (hx : Γ.slotVertex x = v) (hy : Γ.slotVertex y = v) (hz : Γ.slotVertex z = v) (hxy : x ≠ y) :
    z = x ∨ z = y := by
  classical
  by_contra! hne
  have hcard : ({x, y, z} : Finset _).card ≤ (Γ.slots v).toFinset.card :=
    Finset.card_le_card fun w hw => by
      rw [List.mem_toFinset, mem_slots]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
  rw [Finset.card_eq_three.2 ⟨x, y, z, hxy, hne.1.symm, hne.2.symm, rfl⟩] at hcard
  have := hcard.trans (List.toFinset_card_le _)
  have := hv
  unfold IsPoint at this
  omega

end CurveGraph

end GromovWitten

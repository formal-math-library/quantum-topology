/-
Functions on the faces of a combinatorial map and their jumps at the edges.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Edges
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic

/-!
# Jumps of functions on faces

A function on the faces of a combinatorial map has a jump at every edge: the difference of its
values on the two sides.  Values are taken modulo two.  The jumps at the edges of a vertex add up to
zero, and a function on the faces of a connected map is known from its jumps up to a constant.

A family of functions with two jumps each is a graph on the edges of the map.  If it joins all edges
between two vertices, then functions that jump at these edges only do not tell more faces apart than
the family.  The converse holds for families without crossings.

## Main definitions

* `FurtherNotions.SpanningDiscs.jump`: the jumps of a function on the faces.
* `FurtherNotions.SpanningDiscs.JumpsAt`: functions with two jumps.
* `FurtherNotions.SpanningDiscs.parallelEdges`: the edges between two vertices.

## Main results

* `FurtherNotions.SpanningDiscs.apply_eq_of_reachable`: families that join the edges between two
  vertices.
* `FurtherNotions.SpanningDiscs.iff_of_laminar`: families without crossings.
-/

open Equiv Equiv.Perm FurtherTheory FurtherTheory.MapSurface Finset Function

namespace FurtherNotions.SpanningDiscs

variable {D V E F : Type*} [Finite D] (Q : CombinatorialMapB D V E F)

/-- The **jump** of a function on the faces at an edge: the sum of its values on both sides. -/
noncomputable def jump (v : E) : (F → ZMod 2) →+ ZMod 2 :=
  Pi.evalAddMonoidHom (fun _ => ZMod 2) (Q.face (surjInv Q.edge_surjective v)) +
    Pi.evalAddMonoidHom _ (Q.face (Q.flip (surjInv Q.edge_surjective v)))

open Classical in
/-- The function `s` **jumps at** the edges `u` and `v`, and at no other edge. -/
def JumpsAt (s : F → ZMod 2) (u v : E) : Prop :=
  ∀ w, jump Q w s = (Pi.single u 1 + Pi.single v 1 : E → ZMod 2) w

/-- The edges between two vertices. -/
def parallelEdges (x y : V) : Set E :=
  {v | ∃ d, Q.edge d = v ∧ Q.vert d = x ∧ Q.vert (Q.flip d) = y}

variable {Q}

/-- The jump at the edge of a dart. -/
theorem jump_edge (f : F → ZMod 2) (d : D) :
    jump Q (Q.edge d) f = f (Q.face d) + f (Q.face (Q.flip d)) := by
  have h := surjInv_eq Q.edge_surjective (Q.edge d)
  show f (Q.face (surjInv _ _)) + f (Q.face (Q.flip (surjInv _ _))) = _
  generalize surjInv _ _ = d' at h ⊢
  rcases (Q.edge_eq_iff _ _).1 h with rfl | rfl
  · rfl
  · rw [Q.flip_flip, add_comm]

/-- The face to the left of a dart lies on the right of the next dart of the vertex. -/
theorem face_flip_rot (d : D) : Q.face (Q.flip (Q.rot d)) = Q.face d :=
  (Q.face_eq_iff _ _).2 ⟨1, by simp [Q.flip_flip]⟩

/-- **The jumps at the edges of a vertex add up to zero.** -/
theorem sum_jump_eq_zero [Fintype E] (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d)) (x : V)
    [DecidablePred fun v => ∃ d, Q.edge d = v ∧ Q.vert d = x] (f : F → ZMod 2) :
    ∑ v with ∃ d, Q.edge d = v ∧ Q.vert d = x, jump Q v f = 0 := by
  classical
  have := Fintype.ofFinite D
  have hset : ({v | ∃ d, Q.edge d = v ∧ Q.vert d = x} : Finset E) =
      ({d | Q.vert d = x} : Finset D).image Q.edge := by
    ext v
    simp [and_comm]
  have hrot (d : D) : Q.vert (Q.rot d) = Q.vert d := (Q.vert_eq_iff _ _).2 ⟨-1, by simp⟩
  rw [hset, sum_image fun d hd d' hd' h => ?_]
  · simp only [jump_edge, sum_add_distrib]
    rw [sum_equiv (s := {d | Q.vert d = x}) (t := {d | Q.vert d = x}) Q.rot
      (f := fun d => f (Q.face d)) (g := fun d => f (Q.face (Q.flip d))) (by simp [hrot])
        fun d _ => by rw [face_flip_rot], CharTwo.add_self_eq_zero]
  · rcases (Q.edge_eq_iff _ _).1 h with h | rfl
    · exact h.symm
    · exact (hne d ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm)).elim

/-- The values at two faces of a connected map differ by jumps. -/
theorem exists_forall_add_eq_sum [Fintype E] [PreconnectedSpace (Surface (medialMap Q))] (a b : F) :
    ∃ N : E → ZMod 2, ∀ f, f a + f b = ∑ v, N v * jump Q v f := by
  classical
  obtain ⟨d, rfl⟩ := Q.face_surjective a
  obtain ⟨d', rfl⟩ := Q.face_surjective b
  -- faces beside an edge
  have key (x y : D) (v : E) (h : ∀ f, jump Q v f = f (Q.face x) + f (Q.face y))
      (hx : ∃ N : E → ZMod 2, ∀ f, f (Q.face d) + f (Q.face x) = ∑ v, N v * jump Q v f) :
      ∃ N : E → ZMod 2, ∀ f, f (Q.face d) + f (Q.face y) = ∑ v, N v * jump Q v f := by
    obtain ⟨N, hN⟩ := hx
    refine ⟨N + Pi.single v 1, fun f => ?_⟩
    simp only [Pi.add_apply, add_mul, sum_add_distrib, ← hN, Pi.single_apply, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, if_true, h]
    rw [add_assoc, ← add_assoc (f (Q.face x)), CharTwo.add_self_eq_zero, zero_add]
  have hrot (x : D) (f : F → ZMod 2) :
      jump Q (Q.edge (Q.rot x)) f = f (Q.face x) + f (Q.face (Q.rot x)) := by
    rw [jump_edge, face_flip_rot, add_comm]
  refine (apply_eq_apply (P := medialMap Q) (f := fun x => ∃ N : E → ZMod 2, ∀ f : F → ZMod 2,
    f (Q.face d) + f (Q.face x.1) = ∑ v, N v * jump Q v f) (fun _ => rfl) (fun x => ?_)
      (d, true) (d', true)).mp ⟨0, fun f => by simp [CharTwo.add_self_eq_zero]⟩
  obtain ⟨x, _ | _⟩ := x
  · exact propext ⟨key _ _ _ fun f => (hrot x f).trans (add_comm _ _), key _ _ _ (hrot x)⟩
  · have h : Q.face ((Q.rot⁻¹ * Q.flip) x) = Q.face x := (Q.face_eq_iff _ _).2 ⟨-1, by simp⟩
    simp only [← h]
    rfl

/-- **Functions that join the edges between two vertices** tell two faces apart if some function
does that jumps at these edges only. -/
theorem apply_eq_of_reachable [Finite E] [PreconnectedSpace (Surface (medialMap Q))]
    (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d)) {x y : V} {G : SimpleGraph E} {a b : F}
    (hG : ∀ u ∈ parallelEdges Q x y, ∀ v ∈ parallelEdges Q x y, G.Reachable u v)
    (hs : ∀ u ∈ parallelEdges Q x y, ∀ v, G.Adj u v → v ∈ parallelEdges Q x y ∧
      ∃ s : F → ZMod 2, s a = s b ∧ JumpsAt Q s u v)
    {f : F → ZMod 2} (hf : ∀ v ∉ parallelEdges Q x y, jump Q v f = 0) : f a = f b := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨N, hN⟩ := exists_forall_add_eq_sum a b (Q := Q)
  -- the edges between `x` and `y` have the same weight
  have hNeq : ∀ u ∈ parallelEdges Q x y, ∀ v ∈ parallelEdges Q x y, N u = N v := by
    intro u hu v hv
    have h := hG u hu v hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    refine And.right (a := v ∈ parallelEdges Q x y)
      (h.rec ⟨hu, rfl⟩ fun {v w} _ hvw ⟨hv, ih⟩ => ?_)
    obtain ⟨hw, s, hab, hj⟩ := hs v hv w hvw
    refine ⟨hw, ih.trans ?_⟩
    have := hN s
    simp only [hj _, Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq', mem_univ, if_true, hab, CharTwo.add_self_eq_zero] at this
    exact CharTwo.add_eq_zero.1 this.symm
  rw [← CharTwo.add_eq_zero, hN]
  by_cases h : ∃ u, u ∈ parallelEdges Q x y
  · obtain ⟨u, hu⟩ := h
    rw [← mul_zero (N u), ← sum_jump_eq_zero hne x f, mul_sum, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ parallelEdges Q x y
    · rw [if_pos (hv.imp fun d h => ⟨h.1, h.2.1⟩), hNeq u hu v hv]
    · rw [hf v hv, mul_zero, mul_zero, ite_self]
  · exact sum_eq_zero fun v _ => by rw [hf v fun hv => h ⟨v, hv⟩, mul_zero]

/-- **Functions that depend on a family without crossings** are sums of functions of the family and
constants.  Two functions cross when they take all four pairs of values. -/
theorem laminar_induction {ι : Type*} {s : ι → F → ZMod 2} {T : Finset ι}
    (hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ p q, ∀ w, s i w = p → s j w ≠ q)
    {motive : (F → ZMod 2) → Prop} (const : ∀ c, motive fun _ => c)
    (add : ∀ i ∈ T, ∀ f, motive f → motive (f + s i)) {f : F → ZMod 2}
    (hf : ∀ a b, (∀ i ∈ T, s i a = s i b) → f a = f b) : motive f := by
  classical
  induction T using Finset.induction_on generalizing f with
  | empty =>
    cases isEmpty_or_nonempty F with
    | inl h => exact (funext fun a => (h.false a).elim : (fun _ => 0) = f) ▸ const 0
    | inr h =>
      obtain ⟨a⟩ := h
      exact (funext fun b => hf a b (by simp) : (fun _ => f a) = f) ▸ const (f a)
  | insert i T hi ih =>
    have ih := @ih (fun i hi j hj => hT i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      fun i hi => add i (mem_insert_of_mem hi)
    have hf {a b : F} (h : s i a = s i b) (h' : ∀ j ∈ T, s j a = s j b) : f a = f b :=
      hf a b ((forall_mem_insert _ _ _).2 ⟨h, h'⟩)
    by_cases h : ∃ a b, (∀ j ∈ T, s j a = s j b) ∧ f a ≠ f b
    swap
    · push Not at h
      exact ih h
    -- then `f + s i` depends on the family `T`
    obtain ⟨a, b, hab, hfab⟩ := h
    have hiab : s i a ≠ s i b := fun h => hfab (hf h hab)
    have hadd : f + s i + s i = f := funext fun a => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine hadd ▸ add i (mem_insert_self _ _) _ (ih fun c d hcd => ?_)
    rw [Pi.add_apply, Pi.add_apply]
    by_cases hicd : s i c = s i d
    · rw [hf hicd hcd, hicd]
    have hval : ∀ p q r : ZMod 2, p ≠ q → r = p ∨ r = q := by decide
    have hac : ∀ j ∈ T, s j a = s j c := by
      intro j hj
      by_contra h
      obtain ⟨p, q, hpq⟩ := hT i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        fun h => hi (h ▸ hj)
      rcases hval _ _ q h with rfl | rfl
      · exact (hval _ _ p hiab).elim (fun h => hpq a h.symm rfl)
          fun h => hpq b h.symm (hab j hj).symm
      · exact (hval _ _ p hicd).elim (fun h => hpq c h.symm rfl)
          fun h => hpq d h.symm (hcd j hj).symm
    have hsum : ∀ p q r t : ZMod 2, p ≠ q → r ≠ t → p + r = q + t := by decide
    refine hsum _ _ _ _ (fun h => hfab ?_) hicd
    have key {x : F} (hx : ∀ j ∈ T, s j x = s j c) : f x = f c :=
      (hval _ _ _ hicd).elim (fun h' => hf h' hx)
        fun h' => (hf h' fun j hj => (hx j hj).trans (hcd j hj)).trans h.symm
    exact (key hac).trans (key fun j hj => (hab j hj).symm.trans (hac j hj)).symm

/-- The jumps of a function at two edges add up to zero over a set of edges that contains both of
them or none. -/
theorem JumpsAt.sum_eq_zero_iff [Fintype E] {s : F → ZMod 2} {u v : E} (h : JumpsAt Q s u v)
    (p : E → Prop) [DecidablePred p] : ∑ w with p w, jump Q w s = 0 ↔ (p u ↔ p v) := by
  classical
  simp only [h _, Pi.add_apply, sum_add_distrib, sum_pi_single', mem_filter, mem_univ, true_and]
  by_cases hu : p u <;> by_cases hv : p v <;> simp [hu, hv, CharTwo.add_self_eq_zero]

/-- **A function that depends on a family without crossings** jumps at two edges that the family
joins. -/
theorem iff_of_laminar [Finite E] {ι : Type*} {s : ι → F → ZMod 2} {T : Finset ι}
    (hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ p q, ∀ w, s i w = p → s j w ≠ q) {p : E → Prop}
    (hs : ∀ i ∈ T, ∃ u v, JumpsAt Q (s i) u v ∧ (p u ↔ p v)) {f : F → ZMod 2} {u v : E}
    (hf : ∀ a b, (∀ i ∈ T, s i a = s i b) → f a = f b) (h : JumpsAt Q f u v) : p u ↔ p v := by
  classical
  have := Fintype.ofFinite E
  refine (h.sum_eq_zero_iff p).1 (laminar_induction
    (motive := fun f => ∑ w with p w, jump Q w f = 0) hT (fun c => ?_) (fun i hi f hf => ?_) hf)
  · refine sum_eq_zero fun w _ => ?_
    obtain ⟨d, rfl⟩ := Q.edge_surjective w
    rw [jump_edge, CharTwo.add_self_eq_zero]
  · obtain ⟨u, v, h, hp⟩ := hs i hi
    simp only [map_add, sum_add_distrib]
    rw [hf, (h.sum_eq_zero_iff p).2 hp, add_zero]

end FurtherNotions.SpanningDiscs

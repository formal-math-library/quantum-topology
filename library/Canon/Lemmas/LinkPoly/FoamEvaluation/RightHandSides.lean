/-
Triangulations in space whose cyclic orders are those of the right-hand rule.
-/
import Canon.LinkPoly.FoamEvaluation.MembraneData
import Canon.LinkPoly.FoamEvaluation.Embedded
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edges of a labelled triangulation in space

A triangulation in space with a label on every triangle is locally a foam at an edge when the edge
is a boundary edge in one of the two planes, a regular edge with two opposite sides of one label,
or a binding with one thick side against two thin ones whose labels add up to its own.  If this
holds at every edge, the cyclic orders of the right-hand rule satisfy the laws of a foam.

* `GlFoam.RightHandThree`: a binding with its sides in the right-hand order.
* `GlFoam.EdgeShape`: the three kinds of edges.
* `GlFoam.rightHandNext_spec`: the cyclic order at a binding.
-/

namespace GlFoam

open Triangulation

/-- Exchanging two vectors changes the sign. -/
theorem det3_swap (d u v : (ℝ × ℝ) × ℝ) : det3 d v u = -det3 d u v := by
  simp only [det3]
  ring

/-- The right-hand order fixes the cyclic order. -/
theorem not_rightHandOrder_swap {d u v w : (ℝ × ℝ) × ℝ} (h : RightHandOrder d u v w) :
    ¬ RightHandOrder d u w v := by
  intro h'
  simp only [RightHandOrder, det3_swap d v w, det3_swap d u v, det3_swap d w u] at h'
  rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> linarith [h.1, h.2, h'.1, h'.2]

/-- Moving the base point along the axis does not change the order. -/
theorem rightHandOrder_sub_axis (d u v w : (ℝ × ℝ) × ℝ) :
    RightHandOrder d (u - d) (v - d) (w - d) ↔ RightHandOrder d u v w := by
  have key : ∀ a b, det3 d (a - d) (b - d) = det3 d a b := fun a b => by
    simp only [det3, Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [RightHandOrder, key]

variable {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (label : Fin T → ℕ)

/-- The side `a` is the thick one of a binding with the thin sides `b` and `c`, met in this order
by the right-hand rule about the direction of the thin ones. -/
structure RightHandThree (a b c : Fin T × Fin 3) : Prop where
  /-- These are all the sides of the edge. -/
  sides : sidesAlong vertex a = {a, b, c}
  /-- The first two differ. -/
  ne_ab : a ≠ b
  /-- The thin ones differ. -/
  ne_bc : b ≠ c
  /-- The first and the last differ. -/
  ne_ac : a ≠ c
  /-- The first thin side runs against the thick one. -/
  tail_b : tail vertex b = head vertex a
  /-- The first thin side ends where the thick one starts. -/
  head_b : head vertex b = tail vertex a
  /-- The second thin side runs against the thick one. -/
  tail_c : tail vertex c = head vertex a
  /-- The second thin side ends where the thick one starts. -/
  head_c : head vertex c = tail vertex a
  /-- The labels add up. -/
  flow : label a.1 = label b.1 + label c.1
  /-- The sides follow each other by the right-hand rule. -/
  order : RightHandOrder (tail vertex a - head vertex a) (vertex a.1 (a.2 + 2) - head vertex a)
    (vertex b.1 (b.2 + 2) - head vertex a) (vertex c.1 (c.2 + 2) - head vertex a)

/-- The edge of a side is of one of three kinds: in one of the bounding planes with no other side,
with one opposite side of the same label, or a binding. -/
def EdgeShape (s : Fin T × Fin 3) : Prop :=
  ((sidesAlong vertex s).card = 1 ∧
      (((tail vertex s).2 = 0 ∧ (head vertex s).2 = 0) ∨
        ((tail vertex s).2 = 1 ∧ (head vertex s).2 = 1))) ∨
    (∃ s', sidesAlong vertex s = {s, s'} ∧ s ≠ s' ∧ tail vertex s' = head vertex s ∧
      label s'.1 = label s.1) ∨
    ∃ a b c, RightHandThree vertex label a b c ∧ (s = a ∨ s = b ∨ s = c)

variable {vertex label}

/-- Sides of one edge see the same sides. -/
theorem sidesAlong_eq_of_mem {s x : Fin T × Fin 3} (h : x ∈ sidesAlong vertex s) :
    sidesAlong vertex x = sidesAlong vertex s := by
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at h
  simp [sidesAlong, h]

/-- A side lies along its own edge. -/
theorem self_mem_sidesAlong (s : Fin T × Fin 3) : s ∈ sidesAlong vertex s := by
  simp [sidesAlong]

/-- The cyclic order is trivial away from bindings. -/
theorem rightHandNext_of_not_binding {s : Fin T × Fin 3} (h : ¬ IsBinding vertex s) :
    rightHandNext vertex s = s :=
  dif_neg fun h' => h h'.1

/-- A side with an order along its edge is followed by the next one. -/
theorem rightHandNext_eq {s s' s'' : Fin T × Fin 3} (hs : sidesAlong vertex s = {s, s', s''})
    (hne : s ≠ s' ∧ s' ≠ s'' ∧ s ≠ s'')
    (h : RightHandOrder (∑ x ∈ sidesAlong vertex s, (head vertex x - tail vertex x))
      (vertex s.1 (s.2 + 2) - head vertex s) (vertex s'.1 (s'.2 + 2) - head vertex s)
      (vertex s''.1 (s''.2 + 2) - head vertex s)) :
    rightHandNext vertex s = s' := by
  obtain ⟨h₁, h₂, h₃⟩ := hne
  have hcard : ({s, s', s''} : Finset (Fin T × Fin 3)).card = 3 :=
    Finset.card_eq_three.2 ⟨s, s', s'', h₁, h₃, h₂, rfl⟩
  have hb : IsBinding vertex s := by rw [IsBinding, hs, hcard]
  have hex : IsBinding vertex s ∧ ∃ y z, sidesAlong vertex s = {s, y, z} ∧
      RightHandOrder (∑ x ∈ sidesAlong vertex s, (head vertex x - tail vertex x))
        (vertex s.1 (s.2 + 2) - head vertex s) (vertex y.1 (y.2 + 2) - head vertex s)
        (vertex z.1 (z.2 + 2) - head vertex s) := ⟨hb, s', s'', hs, h⟩
  unfold rightHandNext
  rw [dif_pos hex]
  obtain ⟨z, hyz, horder⟩ := hex.2.choose_spec
  generalize hex.2.choose = y at hyz horder ⊢
  have hcard' : ({s, y, z} : Finset (Fin T × Fin 3)).card = 3 := by rw [← hyz, hs, hcard]
  have hsy : s ≠ y := fun e => by
    subst e
    have := Finset.card_le_two (a := s) (b := z)
    simp only [Finset.insert_idem] at hcard'
    omega
  have hyz' : y ≠ z := fun e => by
    subst e
    have := Finset.card_le_two (a := s) (b := y)
    simp only [Finset.pair_eq_singleton] at hcard'
    omega
  have hsz : s ≠ z := fun e => by
    subst e
    have := Finset.card_le_two (a := s) (b := y)
    rw [Finset.pair_comm y s, Finset.insert_idem] at hcard'
    omega
  have hy : y = s' ∨ y = s'' := by
    have : y ∈ ({s, s', s''} : Finset (Fin T × Fin 3)) := by rw [← hs, hyz]; simp
    simpa [hsy.symm] using this
  have hz : z = s' ∨ z = s'' := by
    have : z ∈ ({s, s', s''} : Finset (Fin T × Fin 3)) := by rw [← hs, hyz]; simp
    simpa [hsz.symm] using this
  refine hy.resolve_right fun e => ?_
  subst e
  obtain rfl := hz.resolve_right hyz'.symm
  exact not_rightHandOrder_swap h horder

/-- The right-hand rule at a binding: the order of the three sides, and which of them is thick. -/
theorem rightHandNext_spec (hinj : ∀ t, Function.Injective (vertex t)) {a b c : Fin T × Fin 3}
    (h : RightHandThree vertex label a b c) :
    rightHandNext vertex a = b ∧ rightHandNext vertex b = c ∧ rightHandNext vertex c = a ∧
      IsThick vertex (rightHandNext vertex) a ∧ ¬ IsThick vertex (rightHandNext vertex) b ∧
      ¬ IsThick vertex (rightHandNext vertex) c := by
  have hb : sidesAlong vertex b = {b, c, a} := by
    rw [sidesAlong_eq_of_mem (s := a) (by rw [h.sides]; simp), h.sides]
    ext x; simp; tauto
  have hc : sidesAlong vertex c = {c, a, b} := by
    rw [sidesAlong_eq_of_mem (s := a) (by rw [h.sides]; simp), h.sides]
    ext x; simp; tauto
  have hsum : ∀ s : Fin T × Fin 3, sidesAlong vertex s = sidesAlong vertex a →
      ∑ x ∈ sidesAlong vertex s, (head vertex x - tail vertex x) =
        tail vertex a - head vertex a := fun s hs => by
    rw [hs, h.sides, Finset.sum_insert (by simp [h.ne_ab, h.ne_ac]),
      Finset.sum_pair h.ne_bc, h.tail_b, h.head_b, h.tail_c, h.head_c]
    abel
  have hbase : ∀ s : Fin T × Fin 3, head vertex s = tail vertex a → ∀ x,
      x - head vertex s = x - head vertex a - (tail vertex a - head vertex a) := fun s hs x => by
    rw [hs]; abel
  have e₁ : rightHandNext vertex a = b :=
    rightHandNext_eq h.sides ⟨h.ne_ab, h.ne_bc, h.ne_ac⟩ (by rw [hsum a rfl]; exact h.order)
  have e₂ : rightHandNext vertex b = c := by
    refine rightHandNext_eq hb ⟨h.ne_bc, h.ne_ac.symm, h.ne_ab.symm⟩ ?_
    rw [hsum b (sidesAlong_eq_of_mem (by rw [h.sides]; simp)), hbase b h.head_b,
      hbase b h.head_b, hbase b h.head_b, rightHandOrder_sub_axis]
    have := h.order
    unfold RightHandOrder at this ⊢
    tauto
  have e₃ : rightHandNext vertex c = a := by
    refine rightHandNext_eq hc ⟨h.ne_ac.symm, h.ne_ab, h.ne_bc.symm⟩ ?_
    rw [hsum c (sidesAlong_eq_of_mem (by rw [h.sides]; simp)), hbase c h.head_c,
      hbase c h.head_c, hbase c h.head_c, rightHandOrder_sub_axis]
    have := h.order
    unfold RightHandOrder at this ⊢
    tauto
  have hne : head vertex a ≠ tail vertex a := fun e => by
    have := hinj a.1 e
    omega
  refine ⟨e₁, e₂, e₃, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [IsBinding, h.sides]
    exact Finset.card_eq_three.2 ⟨a, b, c, h.ne_ab, h.ne_ac, h.ne_bc, rfl⟩
  · rw [e₁, h.tail_b]; exact hne
  · rw [e₁, e₂, h.tail_c]; exact hne
  · rintro ⟨-, h', -⟩
    rw [e₂, h.tail_c, h.tail_b] at h'
    exact h' rfl
  · rintro ⟨-, -, h'⟩
    rw [e₃, e₁, h.tail_b, h.tail_c] at h'
    exact h' rfl

variable (hinj : ∀ t, Function.Injective (vertex t)) (hshape : ∀ s, EdgeShape vertex label s)

include hshape in
/-- At most three sides share an edge. -/
theorem sides_le_of_edgeShape (s : Fin T × Fin 3) : (sidesAlong vertex s).card ≤ 3 := by
  rcases hshape s with ⟨h, -⟩ | ⟨s', h, -⟩ | ⟨a, b, c, h, hm⟩
  · omega
  · rw [h]; exact Finset.card_le_two.trans (by omega)
  · rw [sidesAlong_eq_of_mem (s := a) (by rw [h.sides]; simpa using hm), h.sides]
    exact Finset.card_le_three

include hshape in
/-- Regular edges have two opposite sides of the same label. -/
theorem regular_of_edgeShape {s : Fin T × Fin 3} (hr : Triangulation.IsRegular vertex s) :
    ∃ s', sidesAlong vertex s = {s, s'} ∧ s ≠ s' ∧ tail vertex s' = head vertex s ∧
      label s'.1 = label s.1 := by
  rcases hshape s with ⟨h, -⟩ | h | ⟨a, b, c, h, hm⟩
  · unfold Triangulation.IsRegular at hr; omega
  · exact h
  · unfold Triangulation.IsRegular at hr
    rw [sidesAlong_eq_of_mem (s := a) (by rw [h.sides]; simpa using hm), h.sides,
      Finset.card_eq_three.2 ⟨a, b, c, h.ne_ab, h.ne_ac, h.ne_bc, rfl⟩] at hr
    omega

include hshape in
/-- The two sides along a regular edge are opposite. -/
theorem regular_opposite_of_edgeShape (s s' : Fin T × Fin 3) (hne : s ≠ s')
    (he : edge vertex s' = edge vertex s) (hr : Triangulation.IsRegular vertex s) :
    tail vertex s' = head vertex s := by
  obtain ⟨x, hx, -, ht, -⟩ := regular_of_edgeShape hshape hr
  have : s' ∈ sidesAlong vertex s := by simp [sidesAlong, he]
  rw [hx] at this
  obtain rfl : s' = x := by simpa [hne.symm] using this
  exact ht

include hshape in
/-- Triangles that share a regular edge have the same label. -/
theorem label_eq_of_edgeShape (t t' : Fin T) (h : RegularAdj vertex t t') :
    label t = label t' := by
  obtain ⟨hne, k, k', he, hr⟩ := h
  obtain ⟨x, hx, -, -, hl⟩ := regular_of_edgeShape hshape hr
  have : (t', k') ∈ sidesAlong vertex (t, k) := by simp [sidesAlong, he]
  rw [hx] at this
  obtain rfl : (t', k') = x := by simpa [hne.symm] using this
  exact hl.symm

include hshape in
/-- A binding is one of right-hand type. -/
theorem binding_of_edgeShape {s : Fin T × Fin 3} (hb : IsBinding vertex s) :
    ∃ a b c, RightHandThree vertex label a b c ∧ (s = a ∨ s = b ∨ s = c) := by
  unfold IsBinding at hb
  rcases hshape s with ⟨h, -⟩ | ⟨s', h, -⟩ | h
  · omega
  · have := Finset.card_le_two (a := s) (b := s')
    rw [h] at hb
    omega
  · exact h

include hinj hshape in
/-- The cyclic order runs through the three sides of a binding. -/
theorem next_of_binding_of_edgeShape (s : Fin T × Fin 3) (hb : IsBinding vertex s) :
    edge vertex (rightHandNext vertex s) = edge vertex s ∧ rightHandNext vertex s ≠ s ∧
      rightHandNext vertex (rightHandNext vertex (rightHandNext vertex s)) = s := by
  obtain ⟨a, b, c, h, hm⟩ := binding_of_edgeShape hshape hb
  obtain ⟨e₁, e₂, e₃, -⟩ := rightHandNext_spec hinj h
  have hmem : ∀ x, x = a ∨ x = b ∨ x = c → edge vertex x = edge vertex a := fun x hx => by
    have : x ∈ sidesAlong vertex a := by rw [h.sides]; simpa using hx
    simpa [sidesAlong] using this
  rcases hm with rfl | rfl | rfl
  · exact ⟨by rw [e₁, hmem b (by tauto)], by rw [e₁]; exact h.ne_ab.symm, by rw [e₁, e₂, e₃]⟩
  · exact ⟨by rw [e₂, hmem c (by tauto), hmem s (by tauto)], by rw [e₂]; exact h.ne_bc.symm,
      by rw [e₂, e₃, e₁]⟩
  · exact ⟨by rw [e₃, hmem s (by tauto)], by rw [e₃]; exact h.ne_ac, by rw [e₃, e₁, e₂]⟩

include hinj hshape in
/-- Along a binding one side is thick. -/
theorem exists_thick_of_edgeShape (s : Fin T × Fin 3) (hb : IsBinding vertex s) :
    IsThick vertex (rightHandNext vertex) s ∨
      IsThick vertex (rightHandNext vertex) (rightHandNext vertex s) ∨
      IsThick vertex (rightHandNext vertex) (rightHandNext vertex (rightHandNext vertex s)) := by
  obtain ⟨a, b, c, h, hm⟩ := binding_of_edgeShape hshape hb
  obtain ⟨e₁, e₂, e₃, ha, -⟩ := rightHandNext_spec hinj h
  rcases hm with rfl | rfl | rfl
  · exact Or.inl ha
  · exact Or.inr (Or.inr (by rw [e₂, e₃]; exact ha))
  · exact Or.inr (Or.inl (by rw [e₃]; exact ha))

include hinj hshape in
/-- At a thick side the labels add up and the sides follow by the right-hand rule. -/
theorem thick_of_edgeShape (s : Fin T × Fin 3) (hs : IsThick vertex (rightHandNext vertex) s) :
    label s.1 = label (rightHandNext vertex s).1 +
        label (rightHandNext vertex (rightHandNext vertex s)).1 ∧
      RightHandOrder (tail vertex s - head vertex s) (vertex s.1 (s.2 + 2) - head vertex s)
        (vertex (rightHandNext vertex s).1 ((rightHandNext vertex s).2 + 2) - head vertex s)
        (vertex (rightHandNext vertex (rightHandNext vertex s)).1
          ((rightHandNext vertex (rightHandNext vertex s)).2 + 2) - head vertex s) := by
  obtain ⟨a, b, c, h, hm⟩ := binding_of_edgeShape hshape hs.1
  obtain ⟨e₁, e₂, -, -, hb, hc⟩ := rightHandNext_spec hinj h
  rcases hm with rfl | rfl | rfl
  · rw [e₁, e₂]
    exact ⟨h.flow, h.order⟩
  · exact absurd hs hb
  · exact absurd hs hc

include hshape in
/-- The boundary lies in the two planes. -/
theorem boundary_of_edgeShape (s : Fin T × Fin 3) (hs : IsBoundary vertex s) :
    ((tail vertex s).2 = 0 ∧ (head vertex s).2 = 0) ∨
      ((tail vertex s).2 = 1 ∧ (head vertex s).2 = 1) := by
  unfold IsBoundary at hs
  rcases hshape s with ⟨-, h⟩ | ⟨s', h, hne, -⟩ | ⟨a, b, c, h, hm⟩
  · exact h
  · rw [h, Finset.card_pair hne] at hs
    omega
  · rw [sidesAlong_eq_of_mem (s := a) (by rw [h.sides]; simpa using hm), h.sides,
      Finset.card_eq_three.2 ⟨a, b, c, h.ne_ab, h.ne_ac, h.ne_bc, rfl⟩] at hs
    omega

end GlFoam

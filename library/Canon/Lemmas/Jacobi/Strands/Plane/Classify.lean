/-
The collapses that occur at the ends of a line of configurations.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Collapse

/-!
# The collapses at the ends

For almost all slopes a jump on the line happens where exactly one set of vertices is at one point.
This set is not rigid and has one outer half-edge more than the coordinates of a point.  So it is a
pair, or it has a trivalent vertex with one outer edge and inner edges to two distinct vertices.

## Main definitions

* `Jacobi.Strands.IsBlock`: the coincidences are those of one set.
* `Jacobi.Strands.IsBlockShape`: the conditions on such a set and on its diagram.
* `Jacobi.Strands.HasReflection`

## Main results

* `Jacobi.Strands.ae_exists_block`
* `Jacobi.Strands.isBlockShape_cases`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
  {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- Two vertices coincide at a configuration exactly if they are equal or both in the set. -/
def IsBlock (S : Finset (Fin t ⊕ Fin s)) (x : PlaneCoord t s) : Prop :=
  ∀ a b, (∀ i, planePoint p v w col a i x = planePoint p v w col b i x) ↔ a = b ∨ a ∈ S ∧ b ∈ S

/-- What is known about a set `S` that is collapsed at a jump with a term that is not zero
(`ae_exists_block`).  The first three conditions are on `S`.  The last one is on the whole diagram and
does not depend on `S`: no set of vertices at all is rigid.  A rigid set anywhere makes the terms of
all jumps zero (`endTerm_eq_zero_of_isRigid`), so in such a diagram no set has a block shape. -/
structure IsBlockShape (S : Finset (Fin t ⊕ Fin s)) : Prop where
  /-- The set has two vertices or more. -/
  two_le : 2 ≤ S.card
  /-- Its legs lie on one strand. -/
  col_eq : ∀ l l', Sum.inr l ∈ S → Sum.inr l' ∈ S → col l = col l'
  /-- It has one outer half-edge more than the coordinates of a point. -/
  card_outer : (outerSlots D S).card = pointCost S + 1
  /-- No set of vertices of the diagram is rigid, whether or not it lies in `S`. -/
  not_rigid : ∀ S', ¬IsRigid col D S'

/-- A vertex with one outer edge and inner edges to two other distinct vertices. -/
def HasReflection (S : Finset (Fin t ⊕ Fin s)) : Prop :=
  ∃ (a : Fin t) (i : Fin 3), Sum.inl a ∈ S ∧ vertexOf (D.pair (Sum.inl (a, i))) ∉ S ∧
    vertexOf (D.pair (Sum.inl (a, i + 1))) ∈ S ∧ vertexOf (D.pair (Sum.inl (a, i + 2))) ∈ S ∧
    vertexOf (D.pair (Sum.inl (a, i + 1))) ≠ vertexOf (D.pair (Sum.inl (a, i + 2))) ∧
    vertexOf (D.pair (Sum.inl (a, i + 1))) ≠ Sum.inl a ∧
    vertexOf (D.pair (Sum.inl (a, i + 2))) ≠ Sum.inl a

variable {col D}

theorem mem_innerSlots {S : Finset (Fin t ⊕ Fin s)} {h : HalfEdge (Fin t) (Fin s)} :
    h ∈ innerSlots D S ↔ vertexOf h ∈ S ∧ vertexOf (D.pair h) ∈ S := by
  rw [innerSlots, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

theorem mem_outerSlots {S : Finset (Fin t ⊕ Fin s)} {h : HalfEdge (Fin t) (Fin s)} :
    h ∈ outerSlots D S ↔ vertexOf h ∈ S ∧ vertexOf (D.pair h) ∉ S := by
  rw [outerSlots, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Without rigid sets no edge is a small loop. -/
theorem pair_vertex_ne (hR : ∀ S', ¬IsRigid col D S') (h : HalfEdge (Fin t) (Fin s)) :
    vertexOf (D.pair h) ≠ vertexOf h := by
  intro e
  rcases h with ⟨a, i⟩ | l
  · refine hR {Sum.inl a} ⟨by simp, ⟨Sum.inl (a, i), mem_innerSlots.2
      ⟨Finset.mem_singleton_self _, Finset.mem_singleton.2 e⟩⟩, ?_⟩
    have hcost : pointCost ({Sum.inl a} : Finset (Fin t ⊕ Fin s)) = 3 := if_neg (by simp)
    rw [hcost]
    refine le_trans (Finset.card_le_card (t := Finset.univ.image fun j : Fin 3 => Sum.inl (a, j))
      fun h hh => ?_) (le_trans Finset.card_image_le (by simp))
    have := Finset.mem_singleton.1 (mem_outerSlots.1 hh).1
    rcases h with ⟨b, j⟩ | l
    · obtain rfl : b = a := Sum.inl_injective this
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · exact absurd this Sum.inr_ne_inl
  · rcases hp : D.pair (Sum.inr l) with ⟨b, j⟩ | l'
    · rw [hp] at e
      exact Sum.inl_ne_inr e
    · rw [hp] at e
      obtain rfl : l' = l := Sum.inr_injective e
      exact D.pair_ne _ hp

/-- The outer half-edges left by removing a vertex. -/
theorem card_outerSlots_erase {S : Finset (Fin t ⊕ Fin s)} {a : Fin t ⊕ Fin s} (ha : a ∈ S)
    (hloop : ∀ h, vertexOf (D.pair h) ≠ vertexOf h) :
    (outerSlots D (S.erase a)).card +
        ((outerSlots D S).filter fun h => vertexOf h = a).card =
      (outerSlots D S).card + ((innerSlots D S).filter fun h => vertexOf h = a).card := by
  have e : ((innerSlots D S).filter fun h => vertexOf h = a).card =
      ((innerSlots D S).filter fun h => vertexOf (D.pair h) = a).card := by
    refine Finset.card_bij' (fun h _ => D.pair h) (fun h _ => D.pair h) ?_ ?_
      (fun h _ => D.pair_pair h) (fun h _ => D.pair_pair h)
    · intro h hh
      rw [Finset.mem_filter, mem_innerSlots] at hh ⊢
      rw [D.pair_pair]
      exact ⟨⟨hh.1.2, hh.1.1⟩, hh.2⟩
    · intro h hh
      rw [Finset.mem_filter, mem_innerSlots] at hh ⊢
      rw [D.pair_pair]
      exact ⟨⟨hh.1.2, hh.1.1⟩, hh.2⟩
  rw [e, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · congr 1
    ext h
    simp only [Finset.mem_union, Finset.mem_filter, mem_outerSlots, mem_innerSlots, Finset.mem_erase]
    have := hloop h
    by_cases h1 : vertexOf h = a
    · have h2 : vertexOf (D.pair h) ≠ a := fun e => this (e.trans h1.symm)
      simp [h1, h2, ha]
    · by_cases h2 : vertexOf (D.pair h) = a
      · simp [h1, h2, ha]
      · simp [h1, h2]
  · rw [Finset.disjoint_left]
    intro h h1 h2
    rw [Finset.mem_filter, mem_innerSlots] at h2
    exact (mem_outerSlots.1 h1).2 h2.1.2
  · rw [Finset.disjoint_left]
    intro h h1 h2
    rw [Finset.mem_filter] at h2
    exact Finset.notMem_erase a S (h2.2 ▸ (mem_outerSlots.1 h1).1)

/-- The half-edges at the vertices of a set are inner or outer. -/
theorem card_slots (S : Finset (Fin t ⊕ Fin s)) :
    (Finset.univ.filter fun h => vertexOf h ∈ S).card =
      (innerSlots D S).card + (outerSlots D S).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext h
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_innerSlots,
      mem_outerSlots]
    tauto
  · rw [Finset.disjoint_left]
    exact fun h h1 h2 => (mem_outerSlots.1 h2).2 (mem_innerSlots.1 h1).2

/-- A set has at least one half-edge for each vertex and three for each trivalent one. -/
theorem card_slots_ge (S : Finset (Fin t ⊕ Fin s)) :
    ∑ b ∈ S, (if b.isLeft then 3 else 1) ≤ (Finset.univ.filter fun h => vertexOf h ∈ S).card := by
  refine le_of_le_of_eq ?_ (Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) => vertexOf h ∈ S) (t := S)
    (f := vertexOf) fun h hh => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hh)).2).symm
  refine Finset.sum_le_sum fun b hb => ?_
  rcases b with a | l
  · refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := Finset.univ.image fun j : Fin 3 =>
      (Sum.inl (a, j) : HalfEdge (Fin t) (Fin s))) ?_)
    · rw [Finset.card_image_of_injective _ fun i j h => by simpa using h]
      simp
    · intro h hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := {Sum.inr l}) ?_)
    · simp
    · intro h hh
      rw [Finset.mem_singleton.1 hh]
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, rfl⟩

variable (col D)

/-- **The shapes of the collapsed sets.** -/
theorem isBlockShape_cases {S : Finset (Fin t ⊕ Fin s)} (hS : IsBlockShape col D S) :
    (∃ l l', l ≠ l' ∧ S = {Sum.inr l, Sum.inr l'} ∧ D.pair (Sum.inr l) ≠ Sum.inr l') ∨
    (∃ a l i, S = {Sum.inl a, Sum.inr l} ∧ D.pair (Sum.inr l) = Sum.inl (a, i)) ∨
    (∃ a b, a ≠ b ∧ S = {Sum.inl a, Sum.inl b} ∧
      ∃! i, vertexOf (D.pair (Sum.inl (a, i))) = Sum.inl b) ∨
    HasReflection D S := by
  obtain ⟨h2, hcol, hk, hR⟩ := hS
  have hloop := pair_vertex_ne hR
  obtain ⟨h, hh⟩ := Finset.card_pos.1 (show 0 < (outerSlots D S).card by omega)
  obtain ⟨hS', hout⟩ := mem_outerSlots.1 hh
  have hS'' := card_slots (D := D) S
  have hge := card_slots_ge S
  have hmono : ∀ a, pointCost S ≤ pointCost (S.erase a) := fun a => by
    unfold pointCost
    split_ifs with h1 h3
    · exact le_rfl
    · omega
    · rename_i h4
      obtain ⟨l, hl⟩ := h4
      exact absurd ⟨l, Finset.mem_of_mem_erase hl⟩ h1
    · exact le_rfl
  have hrigid : ∀ a, (innerSlots D (S.erase a)).Nonempty →
      pointCost (S.erase a) < (outerSlots D (S.erase a)).card := fun a hne => by
    by_contra hle
    exact hR _ ⟨fun l l' h1 h2 => hcol l l' (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2),
      hne, not_lt.1 hle⟩
  rcases h with ⟨a, i⟩ | l
  · -- a trivalent vertex
    have hS' : Sum.inl a ∈ S := hS'
    have hcard := card_outerSlots_erase (D := D) hS' hloop
    by_cases h1 : vertexOf (D.pair (Sum.inl (a, i + 1))) ∈ S ∧
        vertexOf (D.pair (Sum.inl (a, i + 2))) ∈ S
    · obtain ⟨hy, hw⟩ := h1
      by_cases hyw : vertexOf (D.pair (Sum.inl (a, i + 1))) = vertexOf (D.pair (Sum.inl (a, i + 2)))
      · exfalso
        rcases hb : vertexOf (D.pair (Sum.inl (a, i + 1))) with b | l
        · have hab : b ≠ a := fun e => hloop _ (by rw [hb, e]; rfl)
          set P : Finset (Fin t ⊕ Fin s) := {Sum.inl a, Sum.inl b} with hP
          refine hR P ⟨by simp [hP], ⟨Sum.inl (a, i + 1), mem_innerSlots.2
            ⟨by simp [hP, vertexOf], by simp [hP, hb]⟩⟩, ?_⟩
          have hc : pointCost P = 3 := if_neg (by simp [hP])
          have h6 : (Finset.univ.filter fun h => vertexOf h ∈ P).card ≤ 6 := by
            refine le_trans (Finset.card_le_card (t := Finset.univ.image fun j : Bool × Fin 3 =>
              (Sum.inl (if j.1 then a else b, j.2) : HalfEdge (Fin t) (Fin s))) fun h hh => ?_)
              (le_trans Finset.card_image_le (by simp))
            have := (Finset.mem_filter.1 hh).2
            rcases h with ⟨c, j⟩ | l
            · rcases (by simpa [hP, vertexOf] using this : c = a ∨ c = b) with rfl | rfl
              · exact Finset.mem_image.2 ⟨(true, j), Finset.mem_univ _, rfl⟩
              · exact Finset.mem_image.2 ⟨(false, j), Finset.mem_univ _, rfl⟩
            · simp [hP, vertexOf] at this
          have hin : 4 ≤ (innerSlots D P).card := by
            have hne : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide
            refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := ({Sum.inl (a, i + 1),
              Sum.inl (a, i + 2), D.pair (Sum.inl (a, i + 1)), D.pair (Sum.inl (a, i + 2))} :
                Finset (HalfEdge (Fin t) (Fin s)))) ?_)
            · have e1 : ∀ j k, D.pair (Sum.inl (a, j)) = Sum.inl (a, k) → False := fun j k e =>
                hloop (Sum.inl (a, j)) (by rw [e]; rfl)
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [D.pair.injective.eq_iff, hne i]
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun e => e1 _ _ e.symm, fun e => e1 _ _ e.symm⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨by simp [hne i], fun e => e1 _ _ e.symm, fun e => e1 _ _ e.symm⟩
            · intro h hh
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh
              rw [mem_innerSlots]
              rcases hh with rfl | rfl | rfl | rfl
              · exact ⟨by simp [hP, vertexOf], by simp [hP, hb]⟩
              · exact ⟨by simp [hP, vertexOf], by simp [hP, ← hyw, hb]⟩
              · exact ⟨by simp [hP, hb], by simp [hP, D.pair_pair, vertexOf]⟩
              · exact ⟨by simp [hP, ← hyw, hb], by simp [hP, D.pair_pair, vertexOf]⟩
          have := card_slots (D := D) P
          omega
        · rcases h1 : D.pair (Sum.inl (a, i + 1)) with ⟨c, j⟩ | l1
          · rw [h1] at hb; exact Sum.inl_ne_inr hb
          rcases h2 : D.pair (Sum.inl (a, i + 2)) with ⟨c, j⟩ | l2
          · rw [h2, hb] at hyw; exact Sum.inr_ne_inl hyw
          rw [h1] at hb hyw
          rw [h2] at hyw
          obtain rfl : l1 = l2 := Sum.inr_injective hyw
          have e := D.pair.injective (h1.trans h2.symm)
          simp at e
      · exact Or.inr (Or.inr (Or.inr ⟨a, i, hS', hout, hy, hw, hyw, hloop _, hloop _⟩))
    -- at most one inner slot at the vertex
    set I := (innerSlots D S).filter fun h => vertexOf h = Sum.inl a
    set O := (outerSlots D S).filter fun h => vertexOf h = Sum.inl a
    have hsum : I.card + O.card = 3 := by
      rw [← Finset.card_union_of_disjoint]
      · have e : I ∪ O = Finset.univ.image fun j : Fin 3 =>
            (Sum.inl (a, j) : HalfEdge (Fin t) (Fin s)) := by
          ext h
          simp only [I, O, Finset.mem_union, Finset.mem_filter, mem_innerSlots, mem_outerSlots,
            Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, e⟩ | ⟨_, e⟩) <;> rcases h with ⟨b, j⟩ | l
            exacts [⟨j, by rw [Sum.inl_injective e]⟩, absurd e Sum.inr_ne_inl,
              ⟨j, by rw [Sum.inl_injective e]⟩, absurd e Sum.inr_ne_inl]
          · rintro ⟨j, rfl⟩
            have hm : vertexOf (Sum.inl (a, j) : HalfEdge (Fin t) (Fin s)) ∈ S := hS'
            by_cases hp : vertexOf (D.pair (Sum.inl (a, j))) ∈ S
            · exact Or.inl ⟨⟨hm, hp⟩, rfl⟩
            · exact Or.inr ⟨⟨hm, hp⟩, rfl⟩
        rw [e, Finset.card_image_of_injective _ fun x y h => by simpa using h, Finset.card_fin]
      · rw [Finset.disjoint_left]
        intro h hh1 hh2
        exact (mem_outerSlots.1 (Finset.mem_filter.1 hh2).1).2
          (mem_innerSlots.1 (Finset.mem_filter.1 hh1).1).2
    have hO : 2 ≤ O.card := by
      obtain ⟨j, hj, hji⟩ : ∃ j, vertexOf (D.pair (Sum.inl (a, j))) ∉ S ∧ j ≠ i := by
        have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j := by decide
        rcases not_and_or.1 h1 with h | h
        · exact ⟨_, h, (hne i).1⟩
        · exact ⟨_, h, (hne i).2⟩
      refine le_trans (le_of_eq ?_) (Finset.card_le_card
        (s := ({Sum.inl (a, i), Sum.inl (a, j)} : Finset (HalfEdge (Fin t) (Fin s)))) ?_)
      · rw [Finset.card_pair (by simp [hji.symm])]
      · intro h hh
        rcases Finset.mem_insert.1 hh with rfl | hh
        · exact Finset.mem_filter.2 ⟨mem_outerSlots.2 ⟨hS', hout⟩, rfl⟩
        · rw [Finset.mem_singleton.1 hh]
          exact Finset.mem_filter.2 ⟨mem_outerSlots.2 ⟨hS', hj⟩, rfl⟩
    have hsmall : innerSlots D (S.erase (Sum.inl a)) = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      intro hne
      have := hrigid _ hne
      have := hmono (Sum.inl a)
      omega
    -- every inner half-edge meets the vertex
    have hI : (innerSlots D S).card ≤ 2 * I.card := by
      have hsub : innerSlots D S ⊆ I ∪ I.image D.pair := fun h hh => by
        obtain ⟨e1, e2⟩ := mem_innerSlots.1 hh
        by_cases h3 : vertexOf h = Sum.inl a
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, h3⟩)
        by_cases h4 : vertexOf (D.pair h) = Sum.inl a
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨D.pair h,
            Finset.mem_filter.2 ⟨mem_innerSlots.2 ⟨e2, by rw [D.pair_pair]; exact e1⟩, h4⟩,
            D.pair_pair h⟩)
        have hm : h ∈ innerSlots D (S.erase (Sum.inl a)) :=
          mem_innerSlots.2 ⟨Finset.mem_erase.2 ⟨h3, e1⟩, Finset.mem_erase.2 ⟨h4, e2⟩⟩
        rw [hsmall] at hm
        exact absurd hm (Finset.notMem_empty _)
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      have := Finset.card_image_le (s := I) (f := D.pair)
      omega
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ Sum.inl a :=
      Finset.exists_mem_ne (by omega) _
    have hgeS : ∀ c ∈ S, c ≠ Sum.inl a → c ≠ b →
        3 + (if b.isLeft then 3 else 1) + 1 ≤ (Finset.univ.filter fun h => vertexOf h ∈ S).card :=
      fun c hc h1 h2 => le_trans (by
        rw [← Finset.add_sum_erase _ _ hS', ← Finset.add_sum_erase _ _
          (Finset.mem_erase.2 ⟨hba, hb⟩), ← Finset.add_sum_erase _ _
          (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hc⟩⟩)]
        cases c <;> simp) hge
    have hb2 : 3 + (if b.isLeft then 3 else 1) ≤ (Finset.univ.filter fun h => vertexOf h ∈ S).card :=
      le_trans (by
        rw [← Finset.add_sum_erase _ _ hS', ← Finset.add_sum_erase _ _
          (Finset.mem_erase.2 ⟨hba, hb⟩)]
        simp) hge
    rcases b with b | l
    · -- two trivalent vertices
      have hc : pointCost S ≤ 3 := by unfold pointCost; split_ifs <;> omega
      simp only [Sum.isLeft_inl, if_true] at hb2 hgeS
      have hS2 : S = {Sum.inl a, Sum.inl b} := by
        refine (Finset.eq_of_subset_of_card_le (s := {Sum.inl a, Sum.inl b}) ?_ ?_).symm
        · simp [Finset.insert_subset_iff, hS', hb]
        · rw [Finset.card_pair (Ne.symm hba)]
          by_contra hlt
          obtain ⟨c, hc1, hc2⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s))) (t := S)
            (by rw [Finset.card_pair (Ne.symm hba)]; omega)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc2
          have := hgeS c hc1 hc2.1 hc2.2
          omega
      refine Or.inr (Or.inr (Or.inl ⟨a, b, fun e => hba (by rw [e]), hS2, ?_⟩))
      have hI1 : I.card = 1 := by omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hI1
      have hzI : z ∈ I := by simp [hz]
      obtain ⟨hzin, hza⟩ := Finset.mem_filter.1 hzI
      rcases z with ⟨a', j⟩ | l
      · obtain rfl : a' = a := Sum.inl_injective hza
        refine ⟨j, ?_, fun k hk => ?_⟩
        · have := (mem_innerSlots.1 hzin).2
          rw [hS2] at this
          rcases Finset.mem_insert.1 this with e | e
          · exact absurd e (hloop _)
          · exact Finset.mem_singleton.1 e
        · have : (Sum.inl (a', k) : HalfEdge (Fin t) (Fin s)) ∈ I :=
            Finset.mem_filter.2 ⟨mem_innerSlots.2 ⟨hS', by rw [hk]; exact hb⟩, rfl⟩
          rw [hz, Finset.mem_singleton] at this
          exact (Prod.ext_iff.1 (Sum.inl_injective this)).2
      · exact absurd hza Sum.inr_ne_inl
    · -- a vertex and a leg
      have hc : pointCost S = 1 := if_pos ⟨l, hb⟩
      simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false] at hb2 hgeS
      have hS2 : S = {Sum.inl a, Sum.inr l} := by
        refine (Finset.eq_of_subset_of_card_le (s := {Sum.inl a, Sum.inr l}) ?_ ?_).symm
        · simp [Finset.insert_subset_iff, hS', hb]
        · rw [Finset.card_pair (Ne.symm hba)]
          by_contra hlt
          obtain ⟨c, hc1, hc2⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := ({Sum.inl a, Sum.inr l} : Finset (Fin t ⊕ Fin s))) (t := S)
            (by rw [Finset.card_pair (Ne.symm hba)]; omega)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc2
          have := hgeS c hc1 hc2.1 hc2.2
          omega
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < I.card by omega)
      obtain ⟨hzin, hza⟩ := Finset.mem_filter.1 hz
      rcases z with ⟨a', j⟩ | l'
      · obtain rfl : a' = a := Sum.inl_injective hza
        refine Or.inr (Or.inl ⟨a', l, j, hS2, ?_⟩)
        have := (mem_innerSlots.1 hzin).2
        rw [hS2] at this
        rcases Finset.mem_insert.1 this with e | e
        · exact absurd e (hloop _)
        · have e := Finset.mem_singleton.1 e
          rcases hp : D.pair (Sum.inl (a', j)) with ⟨c, k⟩ | l1
          · rw [hp] at e; exact absurd e Sum.inl_ne_inr
          · rw [hp] at e
            obtain rfl : l1 = l := Sum.inr_injective e
            rw [← hp, D.pair_pair]
      · exact absurd hza Sum.inr_ne_inl
  · -- a leg
    have hlS : Sum.inr l ∈ S := hS'
    have hc : pointCost S = 1 := if_pos ⟨l, hlS⟩
    have hcard := card_outerSlots_erase (D := D) hlS hloop
    have hI : ((innerSlots D S).filter fun h => vertexOf h = Sum.inr l).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz e
      rcases z with ⟨c, j⟩ | l'
      · exact Sum.inl_ne_inr e
      · obtain rfl : l' = l := Sum.inr_injective e
        exact hout (mem_innerSlots.1 hz).2
    have hO : ((outerSlots D S).filter fun h => vertexOf h = Sum.inr l).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Sum.inr l, Finset.ext fun z => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_outerSlots]
      constructor
      · rintro ⟨-, e⟩
        rcases z with ⟨c, j⟩ | l'
        · exact absurd e Sum.inl_ne_inr
        · rw [Sum.inr_injective e]
      · rintro rfl
        exact ⟨⟨hlS, hout⟩, rfl⟩
    have hne : ∀ z ∈ innerSlots D S, z ∈ innerSlots D (S.erase (Sum.inr l)) := fun z hz => by
      obtain ⟨e1, e2⟩ := mem_innerSlots.1 hz
      refine mem_innerSlots.2 ⟨Finset.mem_erase.2 ⟨fun e => ?_, e1⟩,
        Finset.mem_erase.2 ⟨fun e => ?_, e2⟩⟩
      · rcases z with ⟨c, j⟩ | l'
        · exact Sum.inl_ne_inr e
        · obtain rfl : l' = l := Sum.inr_injective e
          exact hout e2
      · rcases hp : D.pair z with ⟨c, j⟩ | l'
        · rw [hp] at e; exact Sum.inl_ne_inr e
        · rw [hp] at e
          obtain rfl : l' = l := Sum.inr_injective e
          rw [← hp, D.pair_pair] at hout
          exact hout e1
    have hempty : innerSlots D S = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨z, hz⟩
      have := hrigid _ ⟨z, hne z hz⟩
      have := hmono (Sum.inr l)
      omega
    have hE : (innerSlots D S).card = 0 := by rw [hempty, Finset.card_empty]
    obtain ⟨b, hb, hbl⟩ : ∃ b ∈ S, b ≠ Sum.inr l := Finset.exists_mem_ne (by omega) _
    have hb2 : 1 + (if b.isLeft then 3 else 1) ≤
        (Finset.univ.filter fun h => vertexOf h ∈ S).card := le_trans (by
      rw [← Finset.add_sum_erase _ _ hlS, ← Finset.add_sum_erase _ _
        (Finset.mem_erase.2 ⟨hbl, hb⟩)]
      simp) hge
    rcases b with b | l'
    · simp at hb2
      omega
    · refine Or.inl ⟨l, l', fun e => hbl (by rw [e]), ?_, fun e => hout (by rw [e]; exact hb)⟩
      refine (Finset.eq_of_subset_of_card_le (s := {Sum.inr l, Sum.inr l'}) ?_ ?_).symm
      · simp [Finset.insert_subset_iff, hlS, hb]
      · have h2' : S.card ≤ 2 := by
          refine le_trans ?_ (show (Finset.univ.filter fun h => vertexOf h ∈ S).card ≤ 2 by omega)
          refine le_trans ?_ hge
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun c _ => by split_ifs <;> omega
        rw [Finset.card_pair (Ne.symm hbl)]
        exact h2'

variable {p v w}

/-- The vertices at the point of a vertex. -/
def pointSet (p v w : Feet n) (col : Fin s → Fin n) (x : PlaneCoord t s) (a : Fin t ⊕ Fin s) :
    Finset (Fin t ⊕ Fin s) :=
  Finset.univ.filter fun b => ∀ i, planePoint p v w col b i x = planePoint p v w col a i x

theorem mem_pointSet {x : PlaneCoord t s} {a b : Fin t ⊕ Fin s} :
    b ∈ pointSet p v w col x a ↔ ∀ i, planePoint p v w col b i x = planePoint p v w col a i x := by
  rw [pointSet, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

theorem pointSet_eq {x : PlaneCoord t s} {a b : Fin t ⊕ Fin s}
    (h : b ∈ pointSet p v w col x a) : pointSet p v w col x b = pointSet p v w col x a := by
  ext c
  rw [mem_pointSet] at h
  simp only [mem_pointSet]
  exact ⟨fun e i => (e i).trans (h i), fun e i => (e i).trans (h i).symm⟩

variable (p v w) (Φ : (LegPair col → SignType) → ℝ) (ψ : PlaneCoord t s → ℝ)

/-- **For almost all slopes a crossing of a constraint is one block**, where the feet are distinct
and no set is rigid. -/
theorem ae_block_of_crossing (hT : D.IsEdgeDirection T) :
    ∀ᵐ u : HalfEdge (Fin t) (Fin s) → ℝ, ∀ c,
      ((planeSystem p v w col D T).borderedMatrix (planeConstraint p v w col D c) u).det ≠ 0 →
      FeetDistinct p v w (planeParameter
        ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u)) →
      (∀ S', ¬IsRigid col D S') →
      ∃ S, IsBlockShape col D S ∧ IsBlock p v w col S
        ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u) := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    refine ae_of_all _ fun u c hdet => absurd ?_ hdet
    refine Matrix.det_eq_zero_of_row_eq_zero (Sum.inr 0) fun j => ?_
    rw [LineSystem.borderedMatrix_inr_zero]
    simp [planeSystem]
  set Z : (Fin t ⊕ Fin s → Fin t ⊕ Fin s) → Finset (HalfEdge (Fin t) (Fin s)) := fun r =>
    Finset.univ.filter fun h => r (vertexOf h) = r (vertexOf (D.pair h))
  have hgood : ∀ᵐ u : HalfEdge (Fin t) (Fin s) → ℝ, ∀ r, IsRepresentative col r →
      (Z r).card + 2 ≤ (movedSlots r).card →
      ¬∃ x, (planeSystem p v w col D T).OnLine u x ∧ offset p v w col r x = 0 ∧
        ∀ h ∉ Z r, (planeSystem p v w col D T).den h x ≠ 0 := by
    refine ae_all_iff.2 fun r => ?_
    by_cases hr : IsRepresentative col r ∧ (Z r).card + 2 ≤ (movedSlots r).card
    · rw [ae_iff]
      refine measure_mono_null (fun u hu => ?_) (volume_coincident p v w col D (T := T) hs hr.1 _ hr.2)
      simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hu
      exact hu.2.2
    · exact ae_of_all _ fun u h1 h2 => absurd ⟨h1, h2⟩ hr
  filter_upwards [hgood] with u hu c hdet hfeet hR
  set x := (planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u with hx
  obtain ⟨hline, hcx⟩ := LineSystem.onLine_crossing hdet
  rw [← hx] at hline hcx
  -- one representative for each point
  have hself : ∀ a, a ∈ pointSet p v w col x a := fun a => (mem_pointSet col).2 fun _ => rfl
  have hlegs : ∀ {a l l'}, Sum.inr l ∈ pointSet p v w col x a →
      Sum.inr l' ∈ pointSet p v w col x a → col l = col l' := fun hl hl' =>
    col_eq_of_planePoint_eq p v w col hfeet fun i =>
      ((mem_pointSet col).1 hl i).trans ((mem_pointSet col).1 hl' i).symm
  have hex : ∀ P : Finset (Fin t ⊕ Fin s), ∃ g, P.Nonempty →
      g ∈ P ∧ ∀ l, Sum.inr l ∈ P → ∃ l', g = Sum.inr l' := fun P => by
    by_cases hl : ∃ l, Sum.inr l ∈ P
    · obtain ⟨l, hl⟩ := hl
      exact ⟨_, fun _ => ⟨hl, fun _ _ => ⟨l, rfl⟩⟩⟩
    · rcases P.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨Sum.inr ⟨0, hs⟩, fun h => absurd h (by simp)⟩
      · exact ⟨a, fun _ => ⟨ha, fun l h => absurd ⟨l, h⟩ hl⟩⟩
  choose g hg using hex
  set r : Fin t ⊕ Fin s → Fin t ⊕ Fin s := fun a => g (pointSet p v w col x a) with hrdef
  have hgr : ∀ a, r a ∈ pointSet p v w col x a := fun a => (hg _ ⟨a, hself a⟩).1
  have hrep : IsRepresentative col r := by
    refine ⟨fun a => ?_, fun l => ?_⟩
    · exact congrArg g (pointSet_eq col (hgr a))
    · obtain ⟨l', hl'⟩ := (hg _ ⟨_, hself (Sum.inr l)⟩).2 l (hself _)
      exact ⟨l', hl', hlegs (hself _) (by rw [← hl']; exact hgr (Sum.inr l))⟩
  have hiff : ∀ {a b}, r a = r b ↔ b ∈ pointSet p v w col x a := fun {a b} =>
    ⟨fun e => by
      rw [mem_pointSet]
      intro i
      have h1 := (mem_pointSet col).1 (hgr a) i
      have h2 := (mem_pointSet col).1 (hgr b) i
      rw [← h1, e, h2],
    fun h => congrArg g (pointSet_eq col h).symm⟩
  have hoff : offset p v w col r x = 0 := by
    funext h
    rw [offset_apply, Pi.zero_apply, sub_eq_zero]
    exact ((mem_pointSet col).1 (hgr _) _).symm
  have hout : ∀ h ∉ Z r, (planeSystem p v w col D T).den h x ≠ 0 := fun h hh h0 => by
    refine hh (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have key : ∀ h, planeDiff p v w col D h 2 x = 0 →
        r (vertexOf h) = r (vertexOf (D.pair h)) := fun h h0 => by
      rw [hiff, mem_pointSet]
      intro i
      have := planeDiff_eq_zero p v w col D hT hline h0 i
      simp only [planeDiff, AffineMap.coe_sub, Pi.sub_apply, sub_eq_zero] at this
      exact this
    rw [planeSystem_den, tailIn] at h0
    split_ifs at h0
    · exact key h h0
    · exact (by simpa [D.pair_pair] using (key _ h0).symm)
  have htotal : (movedSlots r).card ≤ (Z r).card + 1 := by
    by_contra hlt
    exact hu r hrep (by omega) ⟨x, hline, hoff, hout⟩
  -- the excess of each point
  set P : Fin t ⊕ Fin s → Finset (Fin t ⊕ Fin s) := pointSet p v w col x
  set R := Finset.univ.filter fun a => r a = a
  have hmemR : ∀ b, r b ∈ R := fun b => Finset.mem_filter.2 ⟨Finset.mem_univ _, hrep.idem b⟩
  have hfib : ∀ a ∈ R, ∀ b, r b = a ↔ b ∈ P a := fun a ha b => by
    rw [← (Finset.mem_filter.1 ha).2, eq_comm, hiff, (Finset.mem_filter.1 ha).2]
  have hmoved : (movedSlots r).card = ∑ a ∈ R, (movedSlots (setRepresentative (P a) a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun h => r (vertexOf h)) fun h _ => hmemR _]
    refine Finset.sum_congr rfl fun a ha => congrArg _ (Finset.ext fun h => ?_)
    simp only [Finset.mem_filter, mem_movedSlots, setRepresentative]
    by_cases hm : vertexOf h ∈ P a
    · simp [hm, (hfib a ha _).2 hm]
    · simp [hm, mt (hfib a ha _).1 hm]
  have hZ : (Z r).card = ∑ a ∈ R, (innerSlots D (P a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun h => r (vertexOf h)) fun h _ => hmemR _]
    refine Finset.sum_congr rfl fun a ha => congrArg _ (Finset.ext fun h => ?_)
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, mem_innerSlots, ← hfib a ha]
    exact ⟨fun ⟨e1, e2⟩ => ⟨e2, by rw [← e1, e2]⟩, fun ⟨e1, e2⟩ => ⟨by rw [e1, e2], e1⟩⟩
  have hcost : ∀ a ∈ R, (Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) =>
      vertexOf h = a).card = pointCost (P a) := fun a ha => by
    have hleg : ∀ l, Sum.inr l ∈ P a → ∃ l', a = Sum.inr l' := fun l hl => by
      obtain ⟨l', hl'⟩ := (hg _ ⟨a, hself a⟩).2 l hl
      exact ⟨l', hl' ▸ ((Finset.mem_filter.1 ha).2).symm⟩
    rcases a with a | l
    · have e : (Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) => vertexOf h = Sum.inl a) =
          Finset.univ.image fun i : Fin 3 => Sum.inl (a, i) := by
        ext h
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_image]
        rcases h with ⟨b, i⟩ | l
        · exact ⟨fun e => ⟨i, Finset.mem_univ _, by rw [Sum.inl_injective e]⟩,
            fun ⟨j, _, e⟩ => congrArg Sum.inl (Prod.ext_iff.1 (Sum.inl_injective e)).1.symm⟩
        · exact ⟨fun e => absurd e Sum.inr_ne_inl, fun ⟨j, _, e⟩ => absurd e Sum.inl_ne_inr⟩
      rw [e, Finset.card_image_of_injective _ fun i j h => by simpa using h, Finset.card_fin,
        pointCost, if_neg]
      rintro ⟨l, hl⟩
      obtain ⟨l', e⟩ := hleg l hl
      exact Sum.inl_ne_inr e
    · rw [pointCost, if_pos ⟨l, hself _⟩, Finset.card_eq_one]
      refine ⟨Sum.inr l, Finset.ext fun h => ?_⟩
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_singleton]
      rcases h with ⟨b, i⟩ | l'
      · exact ⟨fun e => absurd e Sum.inl_ne_inr, fun e => absurd e Sum.inl_ne_inr⟩
      · exact ⟨fun e => congrArg Sum.inr (Sum.inr_injective e),
          fun e => congrArg Sum.inr (Sum.inr_injective e)⟩
  have hexcess : ∀ a ∈ R, (innerSlots D (P a)).card + (if 2 ≤ (P a).card then 1 else 0) ≤
      (movedSlots (setRepresentative (P a) a)).card := fun a ha => by
    have e := card_movedSlots_setRepresentative D (hself a)
    change (movedSlots (setRepresentative (P a) a)).card + _ =
      (innerSlots D (P a)).card + (outerSlots D (P a)).card at e
    rw [hcost a ha] at e
    rcases (innerSlots D (P a)).eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, zero_add]
      split_ifs with h2
      · obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (show 1 < (P a).card by omega) a
        obtain ⟨h, rfl⟩ : ∃ h : HalfEdge (Fin t) (Fin s), vertexOf h = b := by
          rcases b with b | l
          · exact ⟨Sum.inl (b, 0), rfl⟩
          · exact ⟨Sum.inr l, rfl⟩
        exact Finset.card_pos.2 ⟨h, mem_movedSlots.2 (by
          rw [setRepresentative, if_pos hb]; exact Ne.symm hba)⟩
      · exact Nat.zero_le _
    · have : pointCost (P a) < (outerSlots D (P a)).card := by
        by_contra hle
        exact hR _ ⟨fun l l' => hlegs, h0, not_lt.1 hle⟩
      split_ifs <;> omega
  have hbig : (R.filter fun a => 2 ≤ (P a).card).card ≤ 1 := by
    have := Finset.sum_le_sum hexcess
    rw [Finset.sum_add_distrib, ← hmoved, ← hZ, Finset.sum_boole] at this
    simp only [Nat.cast_id] at this
    omega
  -- the point of the constraint
  obtain ⟨a, b, hab, hba⟩ : ∃ a b, a ≠ b ∧ b ∈ P a := by
    rcases c with h | q
    · refine ⟨vertexOf h, vertexOf (D.pair h), (pair_vertex_ne hR h).symm, ?_⟩
      rw [show P = pointSet p v w col x from rfl, mem_pointSet]
      intro i
      have := planeDiff_eq_zero p v w col D hT hline hcx i
      simpa [planeDiff, sub_eq_zero] using this
    · refine ⟨Sum.inr q.1.1, Sum.inr q.1.2, fun e => q.2.1 (Sum.inr_injective e), ?_⟩
      rw [show P = pointSet p v w col x from rfl, mem_pointSet]
      intro i
      have hz : x (Sum.inl (Sum.inr q.1.2)) = x (Sum.inl (Sum.inr q.1.1)) := by
        simpa [planeConstraint, sub_eq_zero] using hcx
      fin_cases i
      · simp [planePoint, footMap, q.2.2]
      · simp [planePoint, footMap, q.2.2]
      · exact hz
  set a₀ := r a
  have ha₀ : a₀ ∈ R := hmemR a
  have hPa : P a₀ = P a := pointSet_eq col (hgr a)
  have h2 : 2 ≤ (P a₀).card := by
    rw [hPa]
    exact (Finset.one_lt_card.2 ⟨a, hself a, b, hba, hab⟩)
  have honly : ∀ a' ∈ R, 2 ≤ (P a').card → a' = a₀ := fun a' ha' h' =>
    Finset.card_le_one.1 hbig a' (Finset.mem_filter.2 ⟨ha', h'⟩) a₀
      (Finset.mem_filter.2 ⟨ha₀, h2⟩)
  refine ⟨P a₀, ⟨h2, fun l l' => hlegs, ?_, hR⟩, fun a' b' => ?_⟩
  · have e := card_movedSlots_setRepresentative D (hself a₀)
    change (movedSlots (setRepresentative (P a₀) a₀)).card + _ =
      (innerSlots D (P a₀)).card + (outerSlots D (P a₀)).card at e
    rw [hcost a₀ ha₀] at e
    have h3 : (movedSlots (setRepresentative (P a₀) a₀)).card ≤
        (innerSlots D (P a₀)).card + 1 := by
      have := Finset.sum_le_sum (s := R.erase a₀) fun i hi => hexcess i (Finset.mem_of_mem_erase hi)
      rw [Finset.sum_add_distrib] at this
      have e1 := Finset.add_sum_erase R (fun i => (movedSlots (setRepresentative (P i) i)).card) ha₀
      have e2 := Finset.add_sum_erase R (fun i => (innerSlots D (P i)).card) ha₀
      beta_reduce at e1 e2
      rw [← hmoved] at e1
      rw [← hZ] at e2
      omega
    have := hexcess a₀ ha₀
    rw [if_pos h2] at this
    omega
  · constructor
    · intro he
      by_cases heq : a' = b'
      · exact Or.inl heq
      have hb' : b' ∈ P a' := (mem_pointSet col).2 fun i => (he i).symm
      have e : r a' = a₀ := honly _ (hmemR a') (by
        rw [show P (r a') = P a' from pointSet_eq col (hgr a')]
        exact Finset.one_lt_card.2 ⟨a', hself a', b', hb', heq⟩)
      exact Or.inr ⟨(hfib a₀ ha₀ a').1 e, (hfib a₀ ha₀ b').1 ((hiff.2 hb').symm.trans e)⟩
    · rintro (rfl | ⟨h1, h2'⟩) i
      · rfl
      · exact ((mem_pointSet col).1 h1 i).trans ((mem_pointSet col).1 h2' i).symm

/-- **For almost all slopes a jump happens at one block.** -/
theorem ae_exists_block (hT : D.IsEdgeDirection T)
    (hψ : ∀ x, ψ x ≠ 0 → FeetDistinct p v w (planeParameter x)) :
    ∀ᵐ u : HalfEdge (Fin t) (Fin s) → ℝ, ∀ c, endTerm p v w col D T Φ ψ c u ≠ 0 →
      ∃ S, IsBlockShape col D S ∧ IsBlock p v w col S
        ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u) := by
  filter_upwards [ae_block_of_crossing p v w col D hT] with u hu c hne
  have hR : ∀ S', ¬IsRigid col D S' := fun S' hS' =>
    hne (endTerm_eq_zero_of_isRigid p v w col D Φ ψ hS' c u)
  rw [endTerm] at hne
  split_ifs at hne with hc
  · exact absurd rfl hne
  refine hu c ?_ (hψ _ (right_ne_zero_of_mul hne)) hR
  rwa [← LineSystem.linear_direction]

end Jacobi.Strands

end

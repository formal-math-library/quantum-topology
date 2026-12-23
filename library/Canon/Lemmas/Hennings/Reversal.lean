/-
Reversing the direction of a component of a sliced link diagram.
-/
import Canon.Lemmas.Diagram.SlicedOrbit
import Canon.Lemmas.Hennings.BasePointMove

/-!
# Reversing the direction of a component

In a sliced link diagram the walk around a component may be made in either direction: the walk
from an end `y` of a piece seen from the neighbouring row runs through the pieces of the walk
from `y` in the reversed order, entering each piece where the other walk leaves it.  The bends
change their signs and every crossing is passed on the same strand.  Hence, when the walk from a
lower end `g` passes a lower end `g'` downwards, the passages of the walk from `g'` are those of
the walk from `g`, cut in two parts, each in the reversed order, with an odd number of
half-turns added, and the Whitney degree is the opposite.  Under the laws `S² x = G x G⁻¹`,
`λ (x y) = λ (S² y x)` and `λ (S x) = λ (G² x)` the value of `λ` at the product of the beads of
the component is the same in both directions.

## Main results

* `Diagram.Sliced.IsEnd.orbit_cross`: the walk around a component backwards.
* `Diagram.Sliced.IsEnd.sum_bend_orbit`: the bends around a component add up to twice its
  Whitney degree.
* `Diagram.Sliced.IsEnd.exists_passages_of_cross_mem_orbit`: the passages and the Whitney degree
  in the reversed direction.
* `Hennings.closureBracket.IsBasePoints.reverse`: base points stay base points when the direction of
  one of the components is reversed.
* `Hennings.closureBracket.IsBasePoints.exists_code_of_cross_mem_orbit`: the lists of passages read
  in the two directions, through any filter that commutes with raising the half-turns.
* `Hennings.apply_reverse`: the antipode law for a product of beads read backwards.
-/

namespace Diagram

/-- An end of a row lies in one of its pieces: the row splits around that piece, and the end is
one of the ends of the piece on its side. -/
theorem exists_eq_append_cons_of_lt_simpleEnds {s : List Elementary} {x : Bool × ℕ}
    (hx : x.2 < simpleEnds s x.1) :
    ∃ (s₁ s₂ : List Elementary) (e : Elementary) (loc : ℕ),
      s = s₁ ++ e :: s₂ ∧ x.2 = simpleEnds s₁ x.1 + loc ∧ loc < e.ends x.1 := by
  induction s generalizing x with
  | nil => simp [simpleEnds] at hx
  | cons e s ih =>
    rw [simpleEnds_cons] at hx
    by_cases h : x.2 < e.ends x.1
    · exact ⟨[], s, e, x.2, rfl, by simp [simpleEnds], h⟩
    · obtain ⟨s₁, s₂, e', loc, rfl, h1, h2⟩ :=
        ih (x := (x.1, x.2 - e.ends x.1)) (by simp only; omega)
      refine ⟨e :: s₁, s₂, e', loc, rfl, ?_, h2⟩
      rw [simpleEnds_cons]
      simp only at h1
      omega

namespace Sliced

/-! ### A strand followed backwards -/

/-- An end of a piece of a word, by the place of the piece in its row. -/
theorem IsEnd.exists_row {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    ∃ (s₁ s₂ : List Elementary) (e : Elementary) (loc : ℕ),
      w[z.1]? = some (s₁ ++ e :: s₂) ∧ z.2.2 = simpleEnds s₁ z.2.1 + loc ∧
        loc < e.ends z.2.1 := by
  have hlen := lt_length_of_lt_simpleEnds hz
  obtain ⟨s₁, s₂, e, loc, h1, h2, h3⟩ := exists_eq_append_cons_of_lt_simpleEnds hz
  refine ⟨s₁, s₂, e, loc, ?_, h2, h3⟩
  rw [← h1]
  unfold layer
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  rfl

/-- The strand of a piece run through backwards bends the other way. -/
theorem IsEnd.bend_exit {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    bend w (Sliced.exit w z) = -bend w z := by
  obtain ⟨s₁, s₂, e, loc, hrow, hzeq, hloc⟩ := hz.exists_row
  obtain ⟨i, side, a⟩ := z
  simp only at hrow hzeq hloc
  subst hzeq
  have hloc' : (e.through (side, loc)).2 < e.ends (e.through (side, loc)).1 := by
    cases e <;> cases side <;> simp [Elementary.through, Elementary.ends] at hloc ⊢
  rw [exit_eq w i s₁ s₂ e hrow side loc hloc]
  unfold bend
  rw [pieceAt_eq w i s₁ s₂ e hrow side loc hloc, pieceAt_eq w i s₁ s₂ e hrow _ _ hloc']
  cases e <;> cases side <;> simp [Elementary.through, Elementary.ends] at hloc ⊢ <;>
    (obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega) <;> simp

/-- The passage through a crossing is the same from both ends of its strand: the same
crossing, over or under. -/
theorem IsEnd.passagesAux_exit {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z)
    (r : ℤ) : passagesAux w [Sliced.exit w z] r = passagesAux w [z] r := by
  obtain ⟨s₁, s₂, e, loc, hrow, hzeq, hloc⟩ := hz.exists_row
  obtain ⟨i, side, a⟩ := z
  simp only at hrow hzeq hloc
  subst hzeq
  have hloc' : (e.through (side, loc)).2 < e.ends (e.through (side, loc)).1 := by
    cases e <;> cases side <;> simp [Elementary.through, Elementary.ends] at hloc ⊢
  rw [exit_eq w i s₁ s₂ e hrow side loc hloc]
  unfold passagesAux
  rw [pieceAt_eq w i s₁ s₂ e hrow side loc hloc, pieceAt_eq w i s₁ s₂ e hrow _ _ hloc']
  cases e
  · simp [passagesAux]
  · have h1 := idxOf_dartEnds_div_four w i s₁ s₂ Elementary.crossPos hrow rfl side loc
      (by simpa [Elementary.ends] using hloc)
    have h2 := idxOf_dartEnds_div_four w i s₁ s₂ Elementary.crossPos hrow rfl
      (Elementary.crossPos.through (side, loc)).1 (Elementary.crossPos.through (side, loc)).2
      (by simpa [Elementary.ends] using hloc')
    simp only [h1, h2, passagesAux]
    cases side <;> simp [Elementary.through, Elementary.ends] at hloc ⊢ <;>
      (obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega) <;> simp [Elementary.over]
  · have h1 := idxOf_dartEnds_div_four w i s₁ s₂ Elementary.crossNeg hrow rfl side loc
      (by simpa [Elementary.ends] using hloc)
    have h2 := idxOf_dartEnds_div_four w i s₁ s₂ Elementary.crossNeg hrow rfl
      (Elementary.crossNeg.through (side, loc)).1 (Elementary.crossNeg.through (side, loc)).2
      (by simpa [Elementary.ends] using hloc')
    simp only [h1, h2, passagesAux]
    cases side <;> simp [Elementary.through, Elementary.ends] at hloc ⊢ <;>
      (obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega) <;> simp [Elementary.over]
  · simp [passagesAux]
  · simp [passagesAux]

/-- The passages along a list with one entrance do not depend on the bend of its piece. -/
theorem passagesAux_singleton_add_bend (w : List (List Elementary)) (z : ℕ × Bool × ℕ) (r : ℤ) :
    passagesAux w [z] (r + bend w z) = passagesAux w [z] r := by
  rcases h : pieceAt w z with _ | ⟨p, e, a⟩
  · simp [passagesAux, h]
  · cases e <;> simp [passagesAux, h, bend]

/-- The passages along a list with one entrance, read backwards. -/
theorem reverse_passagesAux_singleton (w : List (List Elementary)) (z : ℕ × Bool × ℕ) (r : ℤ) :
    (passagesAux w [z] r).reverse = passagesAux w [z] r := by
  rcases h : pieceAt w z with _ | ⟨p, e, a⟩
  · simp [passagesAux, h]
  · cases e <;> simp [passagesAux, h]

/-- The bends along a stretch of a strand run through backwards add up to the opposite. -/
theorem sum_bend_map_exit_reverse {w : List (List Elementary)} (l : List (ℕ × Bool × ℕ))
    (hl : ∀ z ∈ l, IsEnd w z) :
    (((l.map (exit w)).reverse).map (bend w)).sum = -(l.map (bend w)).sum := by
  rw [List.map_reverse, List.sum_reverse]
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      (hl z List.mem_cons_self).bend_exit, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
    ring

/-- **A stretch of a strand run through backwards.**  The passages along the entrances of the
pieces of a stretch taken from their other ends and in the reversed order, the half-turns
counted down from the count at the end of the stretch, are the passages along the stretch in
the reversed order, with the same half-turns. -/
theorem passagesAux_map_exit_reverse {w : List (List Elementary)} (l : List (ℕ × Bool × ℕ))
    (hl : ∀ z ∈ l, IsEnd w z) (r : ℤ) :
    passagesAux w ((l.map (exit w)).reverse) (r + (l.map (bend w)).sum) =
      (passagesAux w l r).reverse := by
  induction l generalizing r with
  | nil => simp [passagesAux]
  | cons z l ih =>
    have hl' : ∀ x ∈ l, IsEnd w x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hz := hl z List.mem_cons_self
    have e1 : passagesAux w (z :: l) r = passagesAux w [z] r ++ passagesAux w l (r + bend w z) := by
      have := passagesAux_append w [z] l r
      simpa using this
    rw [List.map_cons, List.reverse_cons, passagesAux_append, sum_bend_map_exit_reverse l hl',
      List.map_cons, List.sum_cons, e1, List.reverse_append, reverse_passagesAux_singleton,
      hz.passagesAux_exit, ← add_assoc, ih hl' (r + bend w z)]
    congr 1
    rw [show r + bend w z + (l.map (bend w)).sum + -(l.map (bend w)).sum = r + bend w z by ring]
    exact passagesAux_singleton_add_bend w z r

/-- Along an orbit every entrance but the first is the next of the one before. -/
theorem isChain_orbit (w : List (List Elementary)) (g : ℕ × Bool × ℕ) :
    List.IsChain (fun x y => next w x = y) (orbit w g) := by
  obtain ⟨m, -, -, heq, -, -⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  have horb : orbit w g = List.iterate (next w) g m := heq
  rw [horb, List.isChain_iff_getElem]
  intro i hi
  rw [List.getElem_iterate, List.getElem_iterate, Function.iterate_succ_apply']

/-- An orbit is not longer than the number of ends of the pieces. -/
theorem length_orbit_le (w : List (List Elementary)) (g : ℕ × Bool × ℕ) :
    (orbit w g).length ≤ numEnds w := by
  obtain ⟨m, hm, -, heq, -, -⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  have horb : orbit w g = List.iterate (next w) g m := heq
  rw [horb, List.length_iterate]
  exact hm

/-- **A component followed backwards.**  In a sliced link diagram the walk from an end of a
piece seen from the neighbouring row runs through the pieces of the walk from that end in the
reversed order, entering each of them at the end where the other walk leaves it. -/
theorem IsEnd.orbit_cross {w : List (List Elementary)} (hw : IsSliced w 0 0) {y : ℕ × Bool × ℕ}
    (hy : IsEnd w y) :
    orbit w (Sliced.cross y) = ((orbit w y).map (Sliced.exit w)).reverse := by
  obtain ⟨hnd, hend, -, hlast, hmem⟩ := hy.orbit_closed hw
  have hchain := isChain_orbit w y
  have hne : orbit w y ≠ [] := List.ne_nil_of_mem hmem
  have hhead := head?_orbit w y hne
  obtain ⟨l, hl⟩ : ∃ l, orbit w y = y :: l := by
    rcases ho : orbit w y with _ | ⟨a, l⟩
    · exact absurd ho hne
    · rw [ho] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨l, by rw [hhead]⟩
  refine orbit_eq_of_isChain w (Sliced.cross y) _ ?_ ?_ ?_ ?_ ?_
  · rw [List.head?_reverse, List.getLast?_map]
    obtain ⟨x, hx, hxy⟩ := Option.map_eq_some_iff.1 hlast
    have hxe := hend x (List.mem_of_getLast? hx)
    rw [hx, Option.map_some, ← hxy]
    unfold Sliced.next
    rw [hxe.exit.cross_cross hw]
  · rw [List.isChain_reverse, List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    have h1 := List.isChain_iff_getElem.1 hchain i hi
    have hei := hend _ (List.getElem_mem (by omega : i < (orbit w y).length))
    rw [← h1]
    show Sliced.cross (Sliced.exit w (Sliced.exit w (Sliced.next w (orbit w y)[i]))) = _
    rw [(hei.next hw).exit_exit]
    unfold Sliced.next
    rw [hei.exit.cross_cross hw]
  · intro x hx
    rw [List.dropLast_reverse, List.mem_reverse, List.map_tail.symm, hl, List.tail_cons] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have hze : IsEnd w z := hend z (by rw [hl]; exact List.mem_cons_of_mem _ hz)
    refine ⟨by rw [hze.exit_exit]; exact hze.isOuter hw, fun h => ?_⟩
    have h2 : Sliced.cross z = Sliced.cross y := by
      have : Sliced.next w (Sliced.exit w z) = Sliced.cross z := by
        unfold Sliced.next
        rw [hze.exit_exit]
      rw [← this, h]
    have h3 : z = y := by rw [← hze.cross_cross hw, ← hy.cross_cross hw, h2]
    rw [hl] at hnd
    exact (List.nodup_cons.1 hnd).1 (h3 ▸ hz)
  · intro x hx
    rw [List.getLast?_reverse, List.head?_map, hhead] at hx
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    right
    unfold Sliced.next
    rw [hy.exit_exit]
  · rw [List.length_reverse, List.length_map]
    exact length_orbit_le w y

/-- In a sliced link diagram the bends along the walk around a component add up to twice its
rotation number. -/
theorem IsEnd.sum_bend_orbit {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    ((orbit w g).map (bend w)).sum = 2 * whitneyDegree w g := by
  obtain ⟨-, hend, -, hlast, hmem⟩ := hg.orbit_closed hw
  have hne : orbit w g ≠ [] := List.ne_nil_of_mem hmem
  have hhead := head?_orbit w g hne
  obtain ⟨l, hl⟩ : ∃ l, orbit w g = g :: l := by
    rcases ho : orbit w g with _ | ⟨a, l⟩
    · exact absurd ho hne
    · rw [ho] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨l, by rw [hhead]⟩
  have hmap := map_next_orbitAux w g (numEnds w) g
  change (orbit w g).map (Sliced.next w) =
    (orbit w g).tail ++ ((orbit w g).getLast?.map (Sliced.next w)).toList at hmap
  rw [hlast, Option.toList_some, hl, List.tail_cons] at hmap
  have := sum_bend_eq w g g l hmap fun z hz => (hend z (hl ▸ hz)).pieceAt_isSome
  rw [whitneyDegree, hl, this]
  ring

/-- **Reversing the direction of a component of a sliced link diagram.**  Let `g` and `g'` be
lower ends of pieces such that the walk from `g` passes `g'` downwards.  The walk from `g'`
follows the same component backwards: its passages are those of the walk from `g`, cut in two
parts, each in the reversed order, with an odd number of half-turns added, and the rotation
number is the opposite. -/
theorem IsEnd.exists_passages_of_cross_mem_orbit {w : List (List Elementary)}
    (hw : IsSliced w 0 0) {g g' : ℕ × Bool × ℕ} (hg : IsEnd w g) (hgl : g.2.1 = false)
    (hgl' : g'.2.1 = false) (hmem : Sliced.cross g' ∈ orbit w g) :
    ∃ (P Q : List (ℕ × Bool × ℤ)) (d : ℤ),
      passages w g = P ++ Q ∧
      passages w g' = (P.map fun q => (q.1, q.2.1, q.2.2 + (2 * d + 1))).reverse ++
        (Q.map fun q => (q.1, q.2.1, q.2.2 + (2 * d + 1 - 2 * whitneyDegree w g))).reverse ∧
      whitneyDegree w g' = -whitneyDegree w g := by
  obtain ⟨hnd, hend, hout, hlast, hgmem⟩ := hg.orbit_closed hw
  have hy : IsEnd w (Sliced.cross g') := hend _ hmem
  have hcc : Sliced.cross (Sliced.cross g') = g' := by
    obtain ⟨j, b, a⟩ := g'
    simp only at hgl'
    subst hgl'
    simp [Sliced.cross]
  have hg' : IsEnd w g' := hcc ▸ hy.cross hw
  have hytop : (Sliced.cross g').2.1 = true := by
    obtain ⟨j, b, a⟩ := g'
    simp only at hgl'
    subst hgl'
    simp [Sliced.cross]
  obtain ⟨A, B₀, hAB⟩ := List.append_of_mem hmem
  have hrot := orbit_rotate w A B₀ g (Sliced.cross g') hAB hnd hout hlast
  have horb' : orbit w g' = (A.map (Sliced.exit w)).reverse ++
      ((Sliced.cross g' :: B₀).map (Sliced.exit w)).reverse := by
    have := hy.orbit_cross hw
    rw [hcc, hrot, List.map_append, List.reverse_append] at this
    exact this
  have hendA : ∀ z ∈ A, IsEnd w z := fun z hz =>
    hend z (by rw [hAB]; exact List.mem_append_left _ hz)
  have hendB : ∀ z ∈ Sliced.cross g' :: B₀, IsEnd w z := fun z hz =>
    hend z (by rw [hAB]; exact List.mem_append_right _ hz)
  -- the first part starts at `g`
  have hhead := head?_orbit w g (List.ne_nil_of_mem hgmem)
  obtain ⟨A₀, rfl⟩ : ∃ A₀, A = g :: A₀ := by
    rcases A with _ | ⟨a, A₀⟩
    · rw [hAB, List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      rw [hhead, hgl] at hytop
      exact absurd hytop (by simp)
    · rw [hAB, List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      exact ⟨A₀, by rw [hhead]⟩
  -- the bends
  have hsum := hg.sum_bend_orbit hw
  rw [hAB, List.map_append, List.sum_append] at hsum
  have hmap := map_next_orbitAux w g (numEnds w) g
  change (orbit w g).map (Sliced.next w) =
    (orbit w g).tail ++ ((orbit w g).getLast?.map (Sliced.next w)).toList at hmap
  rw [hlast, Option.toList_some, hAB, List.map_append, List.cons_append, List.tail_cons,
    show A₀ ++ Sliced.cross g' :: B₀ ++ [g] = (A₀ ++ [Sliced.cross g']) ++ (B₀ ++ [g]) by simp]
    at hmap
  obtain ⟨hmapA, -⟩ := List.append_inj hmap (by simp)
  have hbA := sum_bend_eq w g (Sliced.cross g') A₀ hmapA fun z hz => (hendA z hz).pieceAt_isSome
  simp only [sideInt, hytop, hgl, if_true, Bool.false_eq_true, if_false, sub_zero] at hbA
  set bA := ((g :: A₀).map (bend w)).sum with hbAdef
  set bB := ((Sliced.cross g' :: B₀).map (bend w)).sum with hbBdef
  set tA := ((g :: A₀).map (turn w)).sum with htA
  refine ⟨passagesAux w (g :: A₀) 0, passagesAux w (Sliced.cross g' :: B₀) (0 + bA), -tA - 1,
    ?_, ?_, ?_⟩
  · rw [passages, hAB, passagesAux_append]
  · rw [passages, horb', passagesAux_append, sum_bend_map_exit_reverse _ hendA, ← hbAdef]
    congr 1
    · have h1 := passagesAux_map_exit_reverse (g :: A₀) hendA (-bA)
      rw [← hbAdef, neg_add_cancel] at h1
      rw [h1, show (-bA : ℤ) = 0 + (2 * (-tA - 1) + 1) by rw [hbA]; ring, passagesAux_add]
    · have h1 := passagesAux_map_exit_reverse (Sliced.cross g' :: B₀) hendB (-bA - bB)
      rw [← hbBdef, show -bA - bB + bB = 0 + -bA by ring] at h1
      rw [h1, show (-bA - bB : ℤ) = 0 + bA + (2 * (-tA - 1) + 1 - 2 * whitneyDegree w g) by
        rw [← hsum, hbA]; ring, passagesAux_add]
  · have h1 := hg'.sum_bend_orbit hw
    rw [horb', ← List.reverse_append, ← List.map_append,
      sum_bend_map_exit_reverse _ (fun z hz => by
        rcases List.mem_append.1 hz with h | h
        · exact hendB z h
        · exact hendA z h), List.map_append, List.sum_append] at h1
    linarith

end Sliced

end Diagram

namespace Hennings

open Diagram Diagram.Sliced HopfAlgebra

/-! ### Base points with the direction reversed -/

/-- A base point replaced by a lower end that the walk around its component passes downwards:
the entrances are base points again, and that component is followed in the reversed
direction. -/
theorem closureBracket.IsBasePoints.reverse {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)}
    {g g' : ℕ × Bool × ℕ} (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂))
    (hgl' : g'.2.1 = false)
    (hmem : Sliced.cross g' ∈ orbit w g) : closureBracket.IsBasePoints w (l₁ ++ g' :: l₂) := by
  obtain ⟨hw, hnd, hlow, hdis, hcount⟩ := h
  have hgmem : g ∈ l₁ ++ g :: l₂ := by simp
  have hend : ∀ x ∈ l₁ ++ g :: l₂, IsEnd w x := by
    intro x hx
    have := (hlow x hx).2
    unfold IsEnd
    rwa [(hlow x hx).1]
  have hg : IsEnd w g := hend g hgmem
  have hy : IsEnd w (Sliced.cross g') := (hg.orbit_closed hw).2.1 _ hmem
  have hcc : ∀ x : ℕ × Bool × ℕ, x.2.1 = false → Sliced.cross (Sliced.cross x) = x := by
    rintro ⟨j, b, a⟩ hb
    simp only at hb
    subst hb
    simp [Sliced.cross]
  have hg' : IsEnd w g' := hcc g' hgl' ▸ hy.cross hw
  have hperm := hg.orbit_perm hw hmem
  have hlen : (orbit w g').length = (orbit w g).length := by
    have := hy.orbit_cross hw
    rw [hcc g' hgl'] at this
    rw [this, List.length_reverse, List.length_map, hperm.length_eq]
  have hnd' := List.nodup_cons.1 (List.nodup_middle.1 hnd)
  have hsub : ∀ x ∈ l₁ ++ l₂, x ∈ l₁ ++ g :: l₂ ∧ x ≠ g := by
    intro x hx
    refine ⟨?_, fun e => hnd'.1 (e ▸ hx)⟩
    rw [List.mem_append] at hx
    rw [List.mem_append, List.mem_cons]
    tauto
  have hnew : ∀ x, x ∈ l₁ ++ g' :: l₂ ↔ x = g' ∨ x ∈ l₁ ++ l₂ := by
    intro x
    rw [List.mem_append, List.mem_cons, List.mem_append]
    tauto
  have hnotin : g' ∉ l₁ ++ l₂ := fun hx =>
    (hdis g hgmem g' (hsub g' hx).1 (hsub g' hx).2.symm).2 hmem
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_middle, List.nodup_cons]
    exact ⟨hnotin, hnd'.2⟩
  · intro x hx
    rcases (hnew x).1 hx with rfl | hx
    · refine ⟨hgl', ?_⟩
      have := hg'
      unfold IsEnd at this
      rwa [hgl'] at this
    · exact hlow x (hsub x hx).1
  · intro x hx y hy' hxy
    rcases (hnew x).1 hx with hx' | hx' <;> rcases (hnew y).1 hy' with hy'' | hy''
    · exact absurd (hx'.trans hy''.symm) hxy
    · rw [hx']
      have hye : IsEnd w y := hend y (hsub y hy'').1
      have := hdis g hgmem y (hsub y hy'').1 (hsub y hy'').2.symm
      refine ⟨fun h => this.2 (hperm.mem_iff.1 ?_), fun h => this.1 (hperm.mem_iff.1 ?_)⟩
      · exact (hye.cross hw).mem_orbit_symm hw (hg'.cross_mem_orbit_cross hw h)
      · have h2 := hg'.cross_mem_orbit_cross hw h
        rw [hcc y (hlow y (hsub y hy'').1).1] at h2
        exact hye.mem_orbit_symm hw h2
    · rw [hy'']
      have hxe : IsEnd w x := hend x (hsub x hx').1
      have := hdis g hgmem x (hsub x hx').1 (hsub x hx').2.symm
      refine ⟨fun h => this.2 (hperm.mem_iff.1 ?_), fun h => this.1 (hperm.mem_iff.1 ?_)⟩
      · exact hxe.cross_mem_orbit_cross hw h
      · exact hxe.mem_orbit_symm hw h
    · exact hdis x (hsub x hx').1 y (hsub y hy'').1 hxy
  · rw [← hcount]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hlen]

/-- The passages read along a component from two base points, `g` and a lower end `g'` that the
walk from `g` passes downwards, through a filter `F` that commutes with raising the half-turns,
such as the filter of `Hennings.closureBracket.sum`, which keeps the passages through crossings: the
second list is the first cut in two parts, each in the reversed order, with an odd number of
half-turns added, and the Whitney degree is the opposite. -/
theorem closureBracket.IsBasePoints.exists_code_of_cross_mem_orbit {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂))
    (hgl' : g'.2.1 = false) (hmem : Sliced.cross g' ∈ orbit w g) {m : ℕ}
    (F : ℕ × Bool × ℤ → Option (Fin m × Bool × ℤ))
    (hF : ∀ (p : ℕ × Bool × ℤ) (c : ℤ),
      F (p.1, p.2.1, p.2.2 + c) = (F p).map fun q => (q.1, q.2.1, q.2.2 + c)) :
    ∃ (P Q : List (Fin m × Bool × ℤ)) (d : ℤ),
      (passages w g).filterMap F = P ++ Q ∧
      (passages w g').filterMap F =
        (P.map fun q => (q.1, q.2.1, q.2.2 + (2 * d + 1))).reverse ++
          (Q.map fun q => (q.1, q.2.1, q.2.2 + (2 * d + 1 - 2 * whitneyDegree w g))).reverse ∧
      whitneyDegree w g' = -whitneyDegree w g := by
  have hmap : ∀ (c : ℤ) (l : List (ℕ × Bool × ℤ)),
      (l.map fun q => (q.1, q.2.1, q.2.2 + c)).filterMap F =
        (l.filterMap F).map fun q => (q.1, q.2.1, q.2.2 + c) := by
    intro c l
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih, hF]
      cases F p <;> simp
  obtain ⟨hw, -, hlow, -, -⟩ := h
  have hgmem : g ∈ l₁ ++ g :: l₂ := by simp
  have hg : IsEnd w g := by
    have := (hlow g hgmem).2
    unfold IsEnd
    rwa [(hlow g hgmem).1]
  obtain ⟨P, Q, d, h1, h2, h3⟩ :=
    hg.exists_passages_of_cross_mem_orbit hw (hlow g hgmem).1 hgl' hmem
  refine ⟨P.filterMap F, Q.filterMap F, d, ?_, ?_, h3⟩
  · rw [h1, List.filterMap_append]
  · rw [h2, List.filterMap_append, List.filterMap_reverse, List.filterMap_reverse, hmap, hmap]

/-! ### The antipode law along a component -/

section Laws

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (G : Hˣ) (lam : H →ₗ[k] k)
  (hG : Hopf.IsPivotalElem k (G : H))
  (hT : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))
  (hD : ∀ x : H, lam (antipode k x) = lam ((G : H) ^ 2 * x))

include hG in
/-- The antipode inverts the powers of a pivotal unit. -/
theorem antipode_pivotal_zpow (n : ℤ) : antipode k ((G ^ n : Hˣ) : H) = ↑(G ^ (-n)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, antipode_mul_antidistrib, ih, antipode_pivotal G hG,
      ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    congr 2
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, antipode_mul_antidistrib, ih, antipode_pivotal_inv G hG,
      ← Units.val_mul, ← zpow_one_add]
    congr 2
    ring

include hG hT hD in
/-- The product of the beads of a component read backwards.  If `G` is a pivotal element,
`λ (x y) = λ (S² y x)` and `λ (S x) = λ (G² x)`, the beads of a component with Whitney degree
`W`, `x` before `y`, may be read in the reversed direction: `S y` turned `d - W` times before
`S x` turned `d` times, with the Whitney degree `-W`. -/
theorem apply_reverse (W d : ℤ) (x y : H) :
    lam (↑(G ^ (1 - -W)) * (↑(G ^ (d - W)) * antipode k y * ↑(G ^ (-(d - W))) *
        (↑(G ^ d) * antipode k x * ↑(G ^ (-d))))) =
      lam (↑(G ^ (1 - W)) * (y * x)) := by
  have e1 : (↑(G ^ (1 - -W)) : H) * (↑(G ^ (d - W)) * antipode k y * ↑(G ^ (-(d - W))) *
        (↑(G ^ d) * antipode k x * ↑(G ^ (-d)))) =
      (↑(G ^ (1 + d)) * antipode k y * ↑(G ^ W) * antipode k x) * ↑(G ^ (-d)) := by
    have h1 : ((G ^ (1 - -W) : Hˣ) : H) * ↑(G ^ (d - W)) = ↑(G ^ (1 + d)) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    have h2 : ((G ^ (-(d - W)) : Hˣ) : H) * ↑(G ^ d) = ↑(G ^ W) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    calc (↑(G ^ (1 - -W)) : H) * (↑(G ^ (d - W)) * antipode k y * ↑(G ^ (-(d - W))) *
          (↑(G ^ d) * antipode k x * ↑(G ^ (-d))))
        = (↑(G ^ (1 - -W)) * ↑(G ^ (d - W))) * antipode k y *
            (↑(G ^ (-(d - W))) * ↑(G ^ d)) * antipode k x * ↑(G ^ (-d)) := by
          simp only [mul_assoc]
      _ = (↑(G ^ (1 + d)) * antipode k y * ↑(G ^ W) * antipode k x) * ↑(G ^ (-d)) := by
          rw [h1, h2]
  have e2 : (↑(G ^ (-d)) : H) * (↑(G ^ (1 + d)) * antipode k y * ↑(G ^ W) * antipode k x) =
      antipode k (x * ↑(G ^ (-W)) * y * ↑G⁻¹) := by
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_mul_antidistrib,
      antipode_pivotal_inv G hG, antipode_pivotal_zpow G hG, neg_neg]
    have h1 : ((G ^ (-d) : Hˣ) : H) * ↑(G ^ (1 + d)) = ↑G := by
      rw [← Units.val_mul, ← zpow_add]
      have : -d + (1 + d) = 1 := by ring
      rw [this, zpow_one]
    calc (↑(G ^ (-d)) : H) * (↑(G ^ (1 + d)) * antipode k y * ↑(G ^ W) * antipode k x)
        = (↑(G ^ (-d)) * ↑(G ^ (1 + d))) * antipode k y * ↑(G ^ W) * antipode k x := by
          simp only [mul_assoc]
      _ = ↑G * (antipode k y * (↑(G ^ W) * antipode k x)) := by
          rw [h1]
          simp only [mul_assoc]
  have e3 : (G : H) ^ 2 * (x * ↑(G ^ (-W)) * y * ↑G⁻¹) =
      (↑G * (↑G * x * (↑(G ^ (-W)) * y))) * ↑(G ^ (-1 : ℤ)) := by
    rw [zpow_neg_one]
    simp only [pow_two, mul_assoc]
  have e4 : (↑(G ^ (-1 : ℤ)) : H) * (↑G * (↑G * x * (↑(G ^ (-W)) * y))) =
      ↑G * x * (↑(G ^ (-W)) * y) := by
    rw [zpow_neg_one, Units.inv_mul_cancel_left]
  have e5 : (G : H) * (↑(G ^ (-W)) * y) * ↑G⁻¹ * (↑G * x) = ↑(G ^ (1 - W)) * (y * x) := by
    have h1 : (G : H) * ↑(G ^ (-W)) = ↑(G ^ (1 - W)) := by
      rw [← Units.val_mul, ← zpow_one_add]
      congr 2
    calc (G : H) * (↑(G ^ (-W)) * y) * ↑G⁻¹ * (↑G * x)
        = ((G : H) * ↑(G ^ (-W))) * y * (↑G⁻¹ * ↑G) * x := by simp only [mul_assoc]
      _ = ↑(G ^ (1 - W)) * (y * x) := by rw [h1, Units.inv_mul, mul_one, mul_assoc]
  rw [e1, apply_mul_zpow G lam hG hT, e2, hD, e3, apply_mul_zpow G lam hG hT, e4,
    apply_mul_comm_conj G lam hG hT, e5]

end Laws

end Hennings

/-
Cycles of pieces of walls on drawn spheres.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.RowColours

/-!
# Cycles of pieces of walls

A piece of a wall on a drawn sphere joins two punctures or comes back to one.  With the parts of the
rows from their left end to its ends its edges form a cycle.

## Main results

* `FurtherNotions.RTDefect.sum_pieceCycle`: this is a cycle.
* `FurtherNotions.RTDefect.pieceCycle_mark`: inside the two halves of the sphere it has no edges at the
  punctures but the first and the last one of the piece.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex TensorCat
open DefectTQFT.RTDefect FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe u v

namespace FurtherNotions.RTDefect

section Lists

variable {α : Type*} {l : List α} {a b c : α}

/-- In a list without repetitions a member has one successor. -/
theorem eq_of_infix_right (hl : l.Nodup) (h : [a, b] <:+: l) (h' : [a, c] <:+: l) : b = c := by
  obtain ⟨n, hn, h⟩ := List.infix_iff_getElem?.1 h
  obtain ⟨m, hm, h'⟩ := List.infix_iff_getElem?.1 h'
  have h₀ : l[0 + n]? = some a := h 0 (by simp)
  have h₁ : l[1 + n]? = some b := h 1 (by simp)
  have h₀' : l[0 + m]? = some a := h' 0 (by simp)
  have h₁' : l[1 + m]? = some c := h' 1 (by simp)
  have := (List.getElem?_inj (by simp at hn; omega) hl).1 (h₀.trans h₀'.symm)
  obtain rfl : n = m := by omega
  exact Option.some.inj (h₁.symm.trans h₁')

/-- In a list without repetitions a member has one predecessor. -/
theorem eq_of_infix_left (hl : l.Nodup) (h : [b, a] <:+: l) (h' : [c, a] <:+: l) : b = c :=
  eq_of_infix_right (List.nodup_reverse.2 hl) (List.reverse_infix.2 h) (List.reverse_infix.2 h')

/-- The first member has no predecessor. -/
theorem ne_head_of_infix (hl : l.Nodup) (h : [b, a] <:+: l) : l.head? ≠ some a := by
  obtain ⟨s, t, rfl⟩ := h
  cases s <;> simp_all [eq_comm]

end Lists

section Piece

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {M : Set ℕ} {l : List ℕ} {z u z' u' : ℕ}

/-- The edges at a vertex of a path that meets it only at its ends. -/
theorem pathEdges_eq_add {x m : ℕ} : ∀ {l : List ℕ} {a : ℕ}, x ∉ l.dropLast →
    (a :: l).IsChain (· ≠ ·) → pathEdges (a :: l) {x, m} =
      (if [x, m] <+: a :: l then 1 else 0) + if [m, x] <:+ a :: l then 1 else 0
  | [], a, _, _ => by simp [pathEdges, List.suffix_cons_iff]
  | [b], a, h, hc => by
    have hab : a ≠ b := List.isChain_pair.1 hc
    have e : ({x, m} : Finset ℕ) = {a, b} ↔ x = a ∧ m = b ∨ m = a ∧ x = b := by
      rw [← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff, and_comm (a := m = a)]
    change (if ({x, m} : Finset ℕ) = {a, b} then (1 : ZMod 2) else 0) + 0 = _
    by_cases h : x = a ∧ m = b
    · simp [h, hab, List.suffix_cons_iff]
    · simp [e, h, List.suffix_cons_iff]
  | b :: c :: l, a, h, hc => by
    have hx : x ≠ b ∧ x ∉ (c :: l).dropLast := by simpa using h
    have e : ({x, m} : Finset ℕ) = {a, b} ↔ x = a ∧ m = b := by
      rw [← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff]
      simp [hx.1]
    have ih := pathEdges_eq_add (m := m) hx.2 (List.isChain_cons_cons.1 hc).2
    change (if ({x, m} : Finset ℕ) = {a, b} then 1 else 0) + pathEdges (b :: c :: l) {x, m} = _
    simp [e, ih, hx.1, List.suffix_cons_iff (a := a)]

variable (hl : IsPiece S M l) (hz : [z, u] <+: l) (hz' : [z', u'] <+: l.reverse)
include hl hz hz'

/-- The edges of a piece of wall at a mark are those at its ends. -/
theorem pathEdges_mark {x m : ℕ} (hx : x ∈ M) : pathEdges l {x, m} =
    (if x = z ∧ m = u then 1 else 0) + if x = z' ∧ m = u' then 1 else 0 := by
  have hs : [u', z'] <:+ l := by simpa using List.reverse_suffix.2 hz'
  have h₁ : [x, m] <+: l ↔ x = z ∧ m = u := by
    refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact hz⟩
    simpa using (List.prefix_of_prefix_length_le h hz le_rfl).eq_of_length rfl
  have h₂ : [m, x] <:+ l ↔ x = z' ∧ m = u' := by
    refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact hs⟩
    simpa [and_comm] using (List.suffix_of_suffix_length_le h hs le_rfl).eq_of_length rfl
  obtain ⟨r, rfl⟩ := hz
  rw [← if_congr h₁ rfl rfl, ← if_congr h₂ rfl rfl]
  exact pathEdges_eq_add (fun h => notMem_of_isPiece hl h hx) (hl.1.imp fun _ _ h => h.1)

end Piece

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  (d : EquatorialSphere P E)

/-- A row is a path of edges. -/
theorem isChain_row (b : Bool) : (d.left :: d.marks b ++ [d.right]).IsChain
    fun u w => u ≠ w ∧ {u, w} ∈ d.sphere.faces := by
  refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun {a c l l'} h => ?_
  have hn := nodup_row d b
  obtain ⟨r, hr⟩ := exists_region_of_infix d b (u := a) (w := c) ⟨l, l', by rw [h]; simp⟩
  rw [h] at hn
  refine ⟨?_, mem_faces.2 (by rw [hr]; rfl)⟩
  rintro rfl
  simp [List.nodup_append] at hn

/-- A mark with its neighbours in the row. -/
theorem infix_row (b : Bool) (i : Fin (d.marks b).length) :
    [(d.left :: d.marks b)[i.1], (d.marks b)[i], (d.marks b ++ [d.right])[i.1 + 1]'(by simp)] <:+:
      d.left :: d.marks b ++ [d.right] := by
  obtain ⟨l, r, h, -⟩ := d.exists_isPuncture b i
  obtain ⟨rfl, rfl⟩ := eq_of_infix d h
  exact h

/-- A mark is in one row. -/
theorem eq_of_mem_row {b c : Bool} {i : Fin (d.marks b).length}
    (h : (d.marks b)[i] ∈ d.left :: d.marks c ++ [d.right]) : b = c := by
  have hn := nodup_row d b
  have hi : (d.marks b)[i] ∈ d.marks b := List.getElem_mem _
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_cons.1 h with h | h
    · simp [List.nodup_cons, ← h] at hn
    · obtain ⟨j, hj, h⟩ := List.mem_iff_getElem.1 h
      exact (eq_of_marks_eq d (i := i) (j := ⟨j, hj⟩) h.symm).1
  · refine ((List.nodup_append.1 hn).2.2 _ (List.mem_cons_of_mem _ hi) d.right (by simp) ?_).elim
    simpa using h

/-- The edges of a row are not inside the two halves of the sphere. -/
theorem pathEdges_of_isInfix {b c : Bool} {i : Fin (d.marks b).length} {l : List ℕ}
    (h : l <:+: d.left :: d.marks c ++ [d.right]) {m : ℕ}
    (hl : m ≠ (d.left :: d.marks b)[i.1]) (hr : m ≠ (d.marks b ++ [d.right])[i.1 + 1]'(by simp)) :
    pathEdges l {(d.marks b)[i], m} = 0 := by
  by_contra h'
  obtain ⟨x, y, hxy, he⟩ := exists_infix_of_pathEdges h'
  have hxy := hxy.trans h
  have he := congrArg ((↑) : Finset ℕ → Set ℕ) he
  rw [coe_pair, coe_pair] at he
  rcases Set.pair_eq_pair_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : b = c := eq_of_mem_row d (i := i) (hxy.subset (by simp))
    exact hr (eq_of_infix_right (nodup_row d b) hxy
      ((List.IsSuffix.isInfix ⟨[_], rfl⟩).trans (infix_row d b i)))
  · obtain rfl : b = c := eq_of_mem_row d (i := i) (hxy.subset (by simp))
    exact hl (eq_of_infix_left (nodup_row d b) hxy
      ((List.IsPrefix.isInfix ⟨[_], rfl⟩).trans (infix_row d b i)))

/-- The first edge of a row is its only edge at the left end. -/
theorem pathEdges_left_of_isInfix {b : Bool} (h₀ : 0 < (d.marks b).length) {l : List ℕ}
    (h : l <:+: d.left :: d.marks b ++ [d.right]) {m : ℕ} (hm : m ≠ (d.marks b)[0]) :
    pathEdges l {d.left, m} = 0 := by
  by_contra hne
  obtain ⟨x, y, hxy, he⟩ := exists_infix_of_pathEdges hne
  have he := congrArg ((↑) : Finset ℕ → Set ℕ) he
  rw [coe_pair, coe_pair] at he
  rcases Set.pair_eq_pair_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hm (eq_of_infix_right (nodup_row d b) (hxy.trans h)
      ((List.IsPrefix.isInfix ⟨[_], rfl⟩).trans (infix_row d b ⟨0, h₀⟩)))
  · exact ne_head_of_infix (nodup_row d b) (hxy.trans h) rfl

/-- The part of a row from its left end to a mark. -/
def rowArc (b : Bool) (i : Fin (d.marks b).length) : List ℕ :=
  d.left :: (d.marks b).take (i.1 + 1)

/-- It is a part of the row. -/
theorem rowArc_prefix (b : Bool) (i : Fin (d.marks b).length) :
    rowArc d b i <+: d.left :: d.marks b ++ [d.right] :=
  ⟨(d.marks b).drop (i.1 + 1) ++ [d.right], by simp [rowArc, ← List.append_assoc]⟩

variable {d} {b c : Bool} {i : Fin (d.marks b).length} {j : Fin (d.marks c).length} {l : List ℕ}
  {u t : ℕ}

variable (i j l) in
/-- The cycle of a piece of wall: its edges and those of the rows from the left end to its ends. -/
def pieceCycle (e : Finset ℕ) : ZMod 2 :=
  pathEdges l e + (pathEdges (rowArc d b i) e + pathEdges (rowArc d c j) e)

section Cycle

variable (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hi : [(d.marks b)[i], u] <+: l)
  (hj : [(d.marks c)[j], t] <+: l.reverse)
include hl hi hj

/-- It is a cycle. -/
theorem sum_pieceCycle {v : Finset ℕ} (hv : v ∈ facesOf d.sphere 1) :
    ∑ e ∈ (facesOf d.sphere 2).filter (v ⊆ ·), pieceCycle i j l e = 0 := by
  obtain ⟨v, rfl⟩ := card_eq_one.1 (mem_facesOf.1 hv).2
  have hr {b : Bool} (i : Fin (d.marks b).length) :
      ∑ e ∈ (facesOf d.sphere 2).filter ({v} ⊆ ·), pathEdges (rowArc d b i) e =
        (if v = d.left then 1 else 0) + if v = (d.marks b)[i] then 1 else 0 := by
    have h := List.IsChain.prefix (isChain_row d b) (rowArc_prefix d b i)
    rw [rowArc, ← List.take_append_getElem i.2] at h ⊢
    refine (sum_pathEdges v _ h).trans ?_
    simp [-List.take_append_getElem]
  have hl' : ∑ e ∈ (facesOf d.sphere 2).filter ({v} ⊆ ·), pathEdges l e =
      (if v = (d.marks b)[i] then 1 else 0) + if v = (d.marks c)[j] then 1 else 0 := by
    have h : l.getLast? = some (d.marks c)[j] := by
      rw [← List.head?_reverse]
      obtain ⟨s, hs⟩ := hj
      rw [← hs]
      rfl
    obtain ⟨l, rfl⟩ := hi
    refine (sum_pathEdges v _ (hl.1.imp fun u w h => ⟨h.1, ?_⟩)).trans ?_
    · obtain ⟨w, hw⟩ := h.2
      exact mem_faces.2 (by rw [hw]; rfl)
    · rw [List.getLast?_eq_some_getLast (by simp)] at h
      rw [← Option.some.inj h]
      rfl
  simp only [pieceCycle]
  rw [sum_add_distrib, sum_add_distrib, hr, hr, hl']
  generalize (if v = (d.marks b)[i] then 1 else 0 : ZMod 2) = x
  generalize (if v = (d.marks c)[j] then 1 else 0 : ZMod 2) = y
  generalize (if v = d.left then 1 else 0 : ZMod 2) = z
  revert x y z
  decide

/-- Its edges at a mark inside the two halves of the sphere. -/
theorem pieceCycle_mark {b' : Bool} {i' : Fin (d.marks b').length} {m : ℕ}
    (hm : m ≠ (d.left :: d.marks b')[i'.1])
    (hm' : m ≠ (d.marks b' ++ [d.right])[i'.1 + 1]'(by simp)) :
    pieceCycle i j l {(d.marks b')[i'], m} =
      (if (d.marks b')[i'] = (d.marks b)[i] ∧ m = u then 1 else 0) +
        if (d.marks b')[i'] = (d.marks c)[j] ∧ m = t then 1 else 0 := by
  rw [pieceCycle, pathEdges_of_isInfix d (rowArc_prefix d b i).isInfix hm hm',
    pathEdges_of_isInfix d (rowArc_prefix d c j).isInfix hm hm', add_zero, add_zero]
  exact pathEdges_mark hl hi hj ⟨b', List.getElem_mem _⟩

end Cycle

end FurtherNotions.RTDefect

end

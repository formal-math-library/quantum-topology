/-
Colours of triangles along paths on triangulated spheres.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.SphereCycles

/-!
# Colours along paths

The triangles of a sphere have colours in `ZMod 2`, and for every edge the sum of the two colours at
it is given.  Going around a vertex from one edge to another one, the colour changes by the sum over
the edges between them.  Along a path it does not change if the given values at its edges, and at
all edges that meet it, vanish.

## Main results

* `FurtherNotions.RTDefect.add_eq_sum`: colours around a vertex.
* `FurtherNotions.RTDefect.eq_along_path`: colours along a path.
* `FurtherNotions.RTDefect.sum_pathEdges`: the edges of a path have its two ends as boundary.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherNotions.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {c g : Finset ℕ → ZMod 2}
  (hg : ∀ e ∈ facesOf S 2, ∑ t ∈ (facesOf S 3).filter (e ⊆ ·), g t = c e)

include hg

/-- The colours of the two triangles at an edge. -/
theorem add_eq_of_triangles {v m : ℕ} (C : CyclicOrder (S.link v)) (hvm : v ≠ m) {s t : Finset ℕ}
    (hs : s ∈ facesOf S 3) (ht : t ∈ facesOf S 3) (hst : s ≠ t) (hs' : {v, m} ⊆ s)
    (ht' : {v, m} ⊆ t) : g s + g t = c {v, m} := by
  have he : {v, m} ∈ S.faces := S.isSome_of_subset (mem_facesOf.1 hs).1 hs' (by simp)
  obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := m)
    (mem_faces_link.2 ⟨by simpa using hvm, by simp, he⟩)
  have h := sum_triangles C i fun _ => 1
  rw [← hg _ (mem_facesOf.2 ⟨he, card_pair hvm⟩), ← sum_pair hst, sum_congr
    (eq_of_subset_of_card_le (insert_subset (mem_filter.2 ⟨hs, hs'⟩)
      (singleton_subset_iff.2 (mem_filter.2 ⟨ht, ht'⟩))) ?_) fun _ _ => rfl]
  rw [card_pair hst]
  exact ((card_eq_sum_ones _).trans h).le

/-- Going around a vertex, the colour changes at the edges between different colours. -/
theorem add_eq_sum {v : ℕ} (C : CyclicOrder (S.link v)) {b : ℕ} : ∀ (M : List ℕ) {a : ℕ},
    (v :: a :: (M ++ [b])).Nodup →
      (a :: (M ++ [b])).IsChain (fun u w => {v, u, w} ∈ S.faces) →
        g {v, a, (M ++ [b]).head (by simp)} + g {v, (a :: M).getLast (by simp), b} =
          (M.map fun m => c {v, m}).sum
  | [], a, _, _ => CharTwo.add_self_eq_zero _
  | m :: M, a, hn, hc => by
    have ih := add_eq_sum C (b := b) M (a := m) (by simp_all) (List.isChain_cons_cons.1 hc).2
    obtain ⟨w, hw⟩ : ∃ w, w = (M ++ [b]).head (by simp) := ⟨_, rfl⟩
    have hwm : w ∈ M ++ [b] := hw ▸ List.head_mem _
    have h₁ := (List.isChain_cons_cons.1 hc).1
    have h₂ : {v, m, w} ∈ S.faces := (List.isChain_cons.1 (List.isChain_cons_cons.1 hc).2).1 w
      (hw ▸ List.head_mem_head? _)
    have ha : a ∉ v :: m :: (M ++ [b]) := by simp_all; tauto
    have hm : m ∉ v :: (M ++ [b]) := by simp_all; tauto
    have hv : v ∉ M ++ [b] := by simp_all
    have hva : v ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have hvm : v ≠ m := fun h => hm (h ▸ List.mem_cons_self)
    have ham : a ≠ m := fun h => ha (h ▸ by simp)
    have hwa : a ≠ w := fun h => ha (h ▸ by simp [hwm])
    have hwm' : m ≠ w := fun h => hm (h ▸ by simp [hwm])
    have hvw : v ≠ w := fun h => hv (h ▸ hwm)
    have h := add_eq_of_triangles hg C hvm (s := {v, a, m}) (t := {v, m, w})
      (mem_facesOf.2 ⟨h₁, card_eq_three.2 ⟨_, _, _, hva, hvm, ham, rfl⟩⟩)
      (mem_facesOf.2 ⟨h₂, card_eq_three.2 ⟨_, _, _, hvm, hvw, hwm', rfl⟩⟩)
      (fun h => by
        have := h ▸ (by simp : a ∈ ({v, a, m} : Finset ℕ))
        simp [hva.symm, ham, hwa] at this) (by intro; simp; tauto) (by intro; simp; tauto)
    rw [← hw] at ih
    rw [List.map_cons, List.sum_cons, ← ih, ← h]
    change g {v, a, m} + g {v, (m :: M).getLast _, b} = _
    rw [add_assoc, ← add_assoc (g {v, m, w}), CharTwo.add_self_eq_zero, zero_add]

/-- Along a path that no edge crosses the colour does not change. -/
theorem eq_along_path (hC : ∀ v ∈ S.vertices, Nonempty (CyclicOrder (S.link v))) :
    ∀ (l : List ℕ) {a b u q : ℕ},
      (a :: b :: l).IsChain (fun u w => u ≠ w ∧ {u, w} ∈ S.faces) → [u, q] <:+ a :: b :: l →
      (∀ w ∈ (b :: l).dropLast, ∀ t, {w, t} ∈ facesOf S 2 → c {w, t} = 0) → c {a, b} = 0 →
      ∀ {s t : Finset ℕ}, s ∈ facesOf S 3 → t ∈ facesOf S 3 → {a, b} ⊆ s → {u, q} ⊆ t → g s = g t
  | [], a, b, u, q, hl, hq, _, hab, s, t, hs, ht, hs', ht' => by
    obtain ⟨rfl, rfl⟩ : u = a ∧ q = b := by simpa using hq.eq_of_length rfl
    rcases eq_or_ne s t with rfl | hst
    · rfl
    have h := (List.isChain_cons_cons.1 hl).1
    obtain ⟨C⟩ := hC u (mem_vertices_of_mem h.2 (by simp))
    exact CharTwo.add_eq_zero.1 ((add_eq_of_triangles hg C h.1 hs ht hst hs' ht').trans hab)
  | x :: l, a, b, u, q, hl, hq, hw, _, s, t, hs, ht, hs', ht' => by
    have h := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hl).2).1
    obtain ⟨C⟩ := hC b (mem_vertices_of_mem h.2 (by simp))
    obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := x)
      (mem_faces_link.2 ⟨by simpa using h.1, by simp, h.2⟩)
    have hb := hw b (by simp)
    have h₁ := eq_of_sum_eq_zero C (fun u hu => (hg _ hu).trans (hb u hu)) hs
      (triangle_mem_facesOf C (i + 1)) (hs' (by simp)) (by simp)
    exact h₁.trans (eq_along_path hC l (List.isChain_cons_cons.1 hl).2
      ((List.suffix_cons_iff.1 hq).resolve_left fun h => by simp at h)
      (fun w h => hw w (List.mem_cons_of_mem b h)) (hb _ (mem_facesOf.2 ⟨h.2, card_pair h.1⟩))
      (triangle_mem_facesOf C (i + 1)) ht (by intro; simp; tauto) ht')

omit hg

/-- The edges of a path. -/
def pathEdges : List ℕ → Finset ℕ → ZMod 2
  | a :: b :: l => fun e => (if e = {a, b} then 1 else 0) + pathEdges (b :: l) e
  | _ => 0

/-- The number of edges of a path at a vertex is even except at the ends. -/
theorem sum_pathEdges (v : ℕ) : ∀ (l : List ℕ) {a : ℕ},
    (a :: l).IsChain (fun u w => u ≠ w ∧ {u, w} ∈ S.faces) →
      ∑ e ∈ (facesOf S 2).filter ({v} ⊆ ·), pathEdges (a :: l) e =
        (if v = a then 1 else 0) + if v = (a :: l).getLast (by simp) then 1 else 0
  | [], a, _ => (sum_const_zero).trans (CharTwo.add_self_eq_zero _).symm
  | b :: l, a, h => by
    have ih := sum_pathEdges v l (List.isChain_cons_cons.1 h).2
    have hab := (List.isChain_cons_cons.1 h).1
    have h₁ : ({a, b} ∈ (facesOf S 2).filter ({v} ⊆ ·)) ↔ v = a ∨ v = b := by
      simp [mem_facesOf, hab.2, card_pair hab.1]
    have h₂ : (if v = a ∨ v = b then 1 else 0 : ZMod 2) =
        (if v = a then 1 else 0) + if v = b then 1 else 0 := by
      by_cases ha : v = a
      · simp [ha, hab.1]
      · simp [ha]
    simp only [pathEdges]
    rw [sum_add_distrib, ih, sum_ite_eq' _ _ fun _ => 1, if_congr h₁ rfl rfl, h₂, add_assoc,
      ← add_assoc (if v = b then 1 else 0 : ZMod 2), CharTwo.add_self_eq_zero, zero_add]
    rfl

/-- The edges of a path lie between consecutive vertices. -/
theorem exists_infix_of_pathEdges {e : Finset ℕ} : ∀ {l : List ℕ}, pathEdges l e ≠ 0 →
    ∃ a b, [a, b] <:+: l ∧ e = {a, b}
  | [], h => (h rfl).elim
  | [_], h => (h rfl).elim
  | a :: b :: l, h => by
    by_cases he : e = {a, b}
    · exact ⟨a, b, List.IsPrefix.isInfix ⟨l, rfl⟩, he⟩
    · obtain ⟨x, y, hxy, h⟩ := exists_infix_of_pathEdges (e := e) (l := b :: l) fun h' =>
        h (by simp [pathEdges, he, h'])
      exact ⟨x, y, hxy.trans (List.suffix_cons a _).isInfix, h⟩

/-- A path has no edges at other vertices. -/
theorem pathEdges_of_notMem {l : List ℕ} {w : ℕ} (h : w ∉ l) (m : ℕ) : pathEdges l {w, m} = 0 := by
  by_contra hne
  obtain ⟨x, y, hxy, he⟩ := exists_infix_of_pathEdges hne
  have hw : w ∈ ({x, y} : Finset ℕ) := he ▸ mem_insert_self w {m}
  exact h (hxy.subset (by simpa using hw))

/-- A path without repeated vertices runs once through each of its edges. -/
theorem pathEdges_eq_one {a b : ℕ} : ∀ {l : List ℕ}, l.Nodup → [a, b] <:+: l →
    pathEdges l {a, b} = 1
  | [], _, h => by simp at h
  | [x], _, h => by simpa using h.length_le
  | x :: y :: l, hn, h => by
    have hx := (List.nodup_cons.1 hn).1
    rcases List.infix_cons_iff.1 h with h | h
    · obtain ⟨t, ht⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ : a = x ∧ b = y ∧ t = l := by simpa using ht
      by_cases h₀ : pathEdges (b :: t) {a, b} = 0
      · simp [pathEdges, h₀]
      · obtain ⟨u, w, h, he⟩ := exists_infix_of_pathEdges h₀
        have ha : a ∈ ({u, w} : Finset ℕ) := he ▸ mem_insert_self a {b}
        exact (hx (h.subset (by simpa using ha))).elim
    · have hne : ({a, b} : Finset ℕ) ≠ {x, y} := fun he => by
        have hx' : x ∈ ({a, b} : Finset ℕ) := he ▸ mem_insert_self x {y}
        exact hx (h.subset (by simpa using hx'))
      simp [pathEdges, hne, pathEdges_eq_one (List.nodup_cons.1 hn).2 h]

end FurtherNotions.RTDefect

end

import Canon.Lemmas.Links2.Proofs.PolygonFlips.Flip
import Canon.Published2.PolygonFlip.Homotopy

/-!
# Squares of flips

The proofs on the one-loop invariant read a square of the associahedron off the sets of triangles:
two flips of disjoint parts of a set, in both orders. The official notion names the two diagonals.

## Main statements

* `Published2.Links.PolygonFlips.isSquare_triangles_iff`: both give the same squares.
-/

open Finset

namespace Published2.Links.PolygonFlips

open Published2.PolygonFlip

variable {n : ℕ} {T A B C D : PolygonTriangulation n} {s t u : Finset (Fin (n + 3))}

/-- Two triangles with two common vertices lie on a diagonal. -/
theorem exists_inter_eq (hs : s ∈ triangles T) (ht : t ∈ triangles T) (hst : s ≠ t)
    (h : 2 ≤ #(s ∩ t)) : ∃ d ∈ T.diagonals, s ∩ t = {d.1.1, d.1.2} := by
  have hs3 := (mem_filter.1 hs).2.1
  have ht3 := (mem_filter.1 ht).2.1
  have h2 : #(s ∩ t) = 2 := by
    refine le_antisymm (by_contra fun h3 => hst ?_) h
    have h4 : s ∩ t = s := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact eq_of_subset_of_card_le (h4 ▸ inter_subset_right) (by omega)
  obtain ⟨a, c, hac, h4⟩ := card_eq_two.1 h2
  have ha : a ∈ s ∩ t := h4 ▸ mem_insert_self _ _
  have hc : c ∈ s ∩ t := h4 ▸ by simp
  obtain ⟨b, rfl⟩ := exists_eq_of_mem hs (mem_inter.1 ha).1 (mem_inter.1 hc).1 hac
  obtain ⟨e, rfl⟩ := exists_eq_of_mem ht (mem_inter.1 ha).2 (mem_inter.1 hc).2 hac
  obtain ⟨d, hd, h5, -⟩ := exists_flip hs (pair_comm e c ▸ ht) fun h => hst (by rw [h])
  exact ⟨d, hd, h4.trans h5.symm⟩

/-- The two triangles on a diagonal are the only ones. -/
theorem eq_or_eq_of_subset {d : PolygonDiagonal n} (hs : s ∈ triangles T) (ht : t ∈ triangles T)
    (hu : u ∈ triangles T) (h : s ∩ t = {d.1.1, d.1.2}) (h1 : d.1.1 ∈ u) (h2 : d.1.2 ∈ u) :
    u = s ∨ u = t := by
  have hd := d.2.1
  have hne : d.1.1 ≠ d.1.2 := fun h => by rw [h] at hd; omega
  have h3 : d.1.1 ∈ s ∩ t := h ▸ mem_insert_self _ _
  have h4 : d.1.2 ∈ s ∩ t := h ▸ by simp
  obtain ⟨b, rfl⟩ := exists_eq_of_mem hs (mem_inter.1 h3).1 (mem_inter.1 h4).1 hne
  obtain ⟨e, rfl⟩ := exists_eq_of_mem ht (mem_inter.1 h3).2 (mem_inter.1 h4).2 hne
  obtain ⟨x, rfl⟩ := exists_eq_of_mem hu h1 h2 hne
  have hbe : b ≠ e := by
    rintro rfl
    have := (mem_filter.1 hs).2.1
    rw [← inter_self {d.1.1, b, d.1.2}, h, card_pair hne] at this
    omega
  obtain rfl | rfl := eq_or_eq_of_mem_triangles hs ht hu hbe
  exacts [.inl rfl, .inr rfl]

/-- A flip of a part of the triangles of a triangulated polygon. -/
theorem triangles_flip_eq_union {P Q : Finset (Finset (Fin (n + 3)))} {d : PolygonDiagonal n}
    (hT : triangles T = P ∪ Q) (hPQ : Disjoint P Q) (hs : s ∈ P) (ht : t ∈ P)
    (hst : s ∩ t = {d.1.1, d.1.2}) :
    triangles (flip T d) = SpineCalculus.PolygonFlips.flipPair P s t ∪ Q := by
  rw [← flipPair_triangles (hT ▸ mem_union_left _ hs) (hT ▸ mem_union_left _ ht) hst, hT,
    SpineCalculus.PolygonFlips.flipPair_union hs ht hPQ]

/-- Two flips of disjoint parts of the triangles of a polygon are official flips that form a
square. -/
theorem isSquare_of_isSquare_triangles (h : SpineCalculus.PolygonFlips.IsSquare (triangles A)
    (triangles B) (triangles C) (triangles D)) : IsSquare A B C D := by
  obtain ⟨P, P', Q, Q', hP, hQ, hPQ, hA, hB, hC, hD⟩ := h
  simp only [disjoint_union_left, disjoint_union_right] at hPQ
  obtain ⟨s, hs, t, ht, hst, hst2, rfl⟩ := hP.exists_eq_flipPair
  obtain ⟨u, hu, v, hv, huv, huv2, rfl⟩ := hQ.exists_eq_flipPair
  have hPA {y} (hy : y ∈ P) : y ∈ triangles A := hA ▸ mem_union_left _ hy
  have hQA {y} (hy : y ∈ Q) : y ∈ triangles A := hA ▸ mem_union_right _ hy
  obtain ⟨d, hd, hd'⟩ := exists_inter_eq (hPA hs) (hPA ht) hst hst2
  obtain ⟨e, he, he'⟩ := exists_inter_eq (hQA hu) (hQA hv) huv huv2
  refine ⟨d, hd, e, he, fun x hx h => ?_, triangles_injective ?_, triangles_injective ?_,
    triangles_injective ?_⟩
  · simp only [insert_subset_iff, singleton_subset_iff] at h
    have h1 : x ∈ P := by
      obtain rfl | rfl := eq_or_eq_of_subset (hPA hs) (hPA ht) hx hd' h.1 h.2.1 <;> assumption
    have h2 : x ∈ Q := by
      obtain rfl | rfl := eq_or_eq_of_subset (hQA hu) (hQA hv) hx he' h.2.2.1 h.2.2.2 <;> assumption
    exact disjoint_left.1 hPQ.1.1 h1 h2
  · rw [hB, triangles_flip_eq_union hA hPQ.1.1 hs ht hd']
  · rw [hC, triangles_flip_eq_union (hA.trans (union_comm _ _)) hPQ.1.1.symm hu hv he', union_comm]
  · rw [hD, triangles_flip_eq_union (hB.trans (union_comm _ _)) hPQ.1.2.symm hu hv he', union_comm]

/-- Two exchanges of disjoint pairs of triangles form a square. -/
theorem isSquare_exchange {S P P' Q Q' : Finset (Finset (Fin (n + 3)))}
    (hP : SpineCalculus.PolygonFlips.IsFlip P P') (hQ : SpineCalculus.PolygonFlips.IsFlip Q Q')
    (h : Disjoint (P ∪ P') (Q ∪ Q')) (hPS : P ⊆ S) (hQS : Q ⊆ S) (hPS' : Disjoint S P')
    (hQS' : Disjoint S Q') : SpineCalculus.PolygonFlips.IsSquare S (P' ∪ (S \ P)) (Q' ∪ (S \ Q))
      (Q' ∪ ((P' ∪ (S \ P)) \ Q)) := by
  simp only [disjoint_left, mem_union] at h
  rw [disjoint_left] at hPS' hQS'
  refine ⟨P, P', S \ P, Q' ∪ ((S \ P) \ Q), hP, ?_, ?_, (union_sdiff_of_subset hPS).symm, rfl, ?_,
    ?_⟩
  · have hQP : Q ⊆ S \ P := fun x hx => mem_sdiff.2 ⟨hQS hx, fun hx' => h (.inl hx') (.inl hx)⟩
    have h' := hQ.union (Y := (S \ P) \ Q) (disjoint_left.2 fun x hx hx' => ?_)
    · rwa [union_sdiff_of_subset hQP] at h'
    · simp only [mem_union, mem_sdiff] at hx hx'
      grind
  · simp only [disjoint_left, mem_union, mem_sdiff]
    grind
  · ext x
    simp only [mem_union, mem_sdiff]
    grind
  · ext x
    simp only [mem_union, mem_sdiff]
    grind

/-- Two official flips that form a square take place in disjoint parts of the triangles. -/
theorem isSquare_triangles_of_isSquare (h : IsSquare A B C D) : SpineCalculus.PolygonFlips.IsSquare
    (triangles A) (triangles B) (triangles C) (triangles D) := by
  obtain ⟨d, hd, e, he, hde, rfl, rfl, rfl⟩ := h
  obtain ⟨b, x, hbx, -, -, -, -, hb, hx⟩ := exists_triangles hd
  obtain ⟨c, y, hcy, -, -, -, -, hc, hy⟩ := exists_triangles he
  rw [pair_comm x] at hx
  rw [pair_comm y] at hy
  have hne {s t} (hs : s ∈ triangles A) (h1 : {d.1.1, d.1.2} ⊆ s) (h2 : {e.1.1, e.1.2} ⊆ t) :
      s ≠ t := by
    rintro rfl
    refine hde s hs ?_
    simp only [insert_subset_iff, singleton_subset_iff] at h1 h2 ⊢
    exact ⟨h1.1, h1.2, h2⟩
  have hPQ : Disjoint ({{d.1.1, b, d.1.2}, {d.1.1, d.1.2, x}} : Finset (Finset (Fin (n + 3))))
      {{e.1.1, c, e.1.2}, {e.1.1, e.1.2, y}} := by
    rw [disjoint_left]
    intro s hs ht
    simp only [mem_insert, mem_singleton] at hs ht
    refine hne (s := s) (t := s) ?_ ?_ ?_ rfl
    · obtain rfl | rfl := hs <;> assumption
    · obtain rfl | rfl := hs <;> simp [insert_subset_iff]
    · obtain rfl | rfl := ht <;> simp [insert_subset_iff]
  obtain ⟨d', -, h, h1⟩ := exists_flip hb hx hbx
  obtain rfl := diagonal_ext h
  obtain ⟨e', -, h, h2⟩ := exists_flip hc hy hcy
  obtain rfl := diagonal_ext h
  have hQ : {{e'.1.1, c, e'.1.2}, {e'.1.1, e'.1.2, y}} ⊆ triangles (flip A d') := by
    rw [h1]
    refine (subset_sdiff.2 ⟨?_, hPQ.symm⟩).trans subset_union_right
    simp [insert_subset_iff, hc, hy]
  simp only [insert_subset_iff, singleton_subset_iff] at hQ
  obtain ⟨e'', -, h, h3⟩ := exists_flip hQ.1 hQ.2 hcy
  obtain rfl := diagonal_ext h
  obtain ⟨m1, m2, m3⟩ := ne_of_mem_triangles hb
  obtain ⟨-, m4, m5⟩ := ne_of_mem_triangles hx
  obtain ⟨l1, l2, l3⟩ := ne_of_mem_triangles hc
  obtain ⟨-, l4, l5⟩ := ne_of_mem_triangles hy
  have k1 := disjoint_triangles hb hx hbx
  have k2 := disjoint_triangles hc hy hcy
  have k3 := disjoint_triangles hQ.1 hQ.2 hcy
  rw [h3, h1, h2]
  refine isSquare_exchange ⟨d'.1.1, b, d'.1.2, x, ∅, by simp [*], disjoint_empty_left _, by simp,
    by simp⟩ ⟨e''.1.1, c, e''.1.2, y, ∅, by simp [*], disjoint_empty_left _, by simp, by simp⟩ ?_
    (by simp [insert_subset_iff, hb, hx]) (by simp [insert_subset_iff, hc, hy]) k1 k2
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨hPQ, k2.mono_left (by simp [insert_subset_iff, hb, hx])⟩,
    (k1.mono_left (by simp [insert_subset_iff, hc, hy])).symm, k3.mono_left ?_⟩
  rw [h1]
  exact subset_union_left

/-- **Squares of flips.** Four triangulations of a polygon are the corners of an official square if
and only if their sets of triangles are the four sets that two flips of disjoint parts produce, as
in the proofs. -/
theorem isSquare_triangles_iff : SpineCalculus.PolygonFlips.IsSquare (triangles A) (triangles B)
    (triangles C) (triangles D) ↔ IsSquare A B C D :=
  ⟨isSquare_of_isSquare_triangles, isSquare_triangles_of_isSquare⟩

end Published2.Links.PolygonFlips

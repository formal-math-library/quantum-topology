import Canon.Lemmas.Links2.PolygonFlip
import Canon.Lemmas.SpineCalculus.PolygonFlips.Basic

/-!
# Flips of sets of triangles and of triangulations of a polygon

The proofs on the one-loop invariant describe a triangulation of a polygon by the set of its
triangles and a flip by the exchange of two of them. The official notion starts from the diagonals.

## Main statements

* `Published2.Links.PolygonFlips.isFlip_triangles_iff`: the flips of the proofs are the official
  ones.
* `Published2.Links.PolygonFlips.flipPair_triangles`: the exchange of the two triangles on a
  diagonal is the official flip at it.
-/

open Finset

namespace Published2.Links.PolygonFlips

open Published2.PolygonFlip

variable {n : ℕ} {T : PolygonTriangulation n} {a b c e x : Fin (n + 3)}

/-- The ends of an edge in their order on the polygon. -/
theorem joined_min_max (h : T.IsEdge a b) (hab : a ≠ b) :
    Joined T (min a.val b.val) (max a.val b.val) := by
  obtain hlt | hlt := lt_or_gt_of_ne hab
  · rw [min_eq_left (by omega), max_eq_right (by omega)]
    exact (isEdge_iff hlt).1 h
  · rw [min_eq_right (by omega), max_eq_left (by omega)]
    exact (isEdge_iff hlt).1 (isEdge_comm.1 h)

/-- The vertices of a triangle are different. -/
theorem ne_of_mem_triangles (h : {a, b, c} ∈ triangles T) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h3 := (mem_filter.1 h).2.1
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [insert_eq_of_mem (mem_insert_self _ _)] at h3
    exact absurd (h3 ▸ card_le_two) (by decide)
  · rw [insert_eq_of_mem (by simp)] at h3
    exact absurd (h3 ▸ card_le_two) (by decide)
  · rw [pair_eq_singleton] at h3
    exact absurd (h3 ▸ card_le_two) (by decide)

/-- Any two vertices of a triangle are joined. -/
theorem isEdge_of_mem_triangles {t : Finset (Fin (n + 3))} (h : t ∈ triangles T) (ha : a ∈ t)
    (hb : b ∈ t) (hab : a ≠ b) : T.IsEdge a b :=
  (mem_filter.1 h).2.2 a ha b hb hab

/-- Two triangles on the edge `ac` lie on different sides of it. -/
theorem between_iff (hb : {a, b, c} ∈ triangles T) (he : {a, e, c} ∈ triangles T) (hbe : b ≠ e) :
    (min a c < b ∧ b < max a c) ↔ ¬(min a c < e ∧ e < max a c) := by
  obtain ⟨h1, h2, h3⟩ := ne_of_mem_triangles hb
  obtain ⟨h4, -, h5⟩ := ne_of_mem_triangles he
  have k1 := (joined_min_max (isEdge_of_mem_triangles hb (by simp) (by simp) h1) h1).not_cross
    (joined_min_max (isEdge_of_mem_triangles he (by simp) (by simp) h5) h5)
  have k2 := (joined_min_max (isEdge_of_mem_triangles he (by simp) (by simp) h4) h4).not_cross
    (joined_min_max (isEdge_of_mem_triangles hb (by simp) (by simp) h3) h3)
  simp only [min_lt_iff, lt_max_iff, Fin.lt_def, ← Fin.val_ne_iff, ne_eq] at *
  unfold Cross at k1 k2
  omega

/-- No more than two triangles lie on an edge. -/
theorem eq_or_eq_of_mem_triangles (hb : {a, b, c} ∈ triangles T) (he : {a, e, c} ∈ triangles T)
    (hx : {a, x, c} ∈ triangles T) (hbe : b ≠ e) : x = b ∨ x = e := by
  by_contra! h
  have h1 := between_iff hb he hbe
  have h2 := between_iff hb hx h.1.symm
  have h3 := between_iff he hx h.2.symm
  tauto

/-- The triangles with vertices in a set of four. -/
theorem powersetCard_three (h : [a, b, c, e].Nodup) : ({a, b, c, e} : Finset _).powersetCard 3 =
    {{a, b, c}, {a, c, e}, {a, b, e}, {b, c, e}} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  have h7 : #{a, b, c, e} = 4 := by simp [*]
  have h8 : ({{a, b, c}, {a, c, e}, {a, b, e}, {b, c, e}} : Finset (Finset (Fin (n + 3)))) =
      ({a, b, c, e} : Finset _).image fun y => ({a, b, c, e} : Finset _).erase y := by
    have ka : ({a, b, c, e} : Finset _).erase a = {b, c, e} := by ext; simp; grind
    have kb : ({a, b, c, e} : Finset _).erase b = {a, c, e} := by ext; simp; grind
    have kc : ({a, b, c, e} : Finset _).erase c = {a, b, e} := by ext; simp; grind
    have ke : ({a, b, c, e} : Finset _).erase e = {a, b, c} := by ext; simp; grind
    rw [image_insert, image_insert, image_insert, image_singleton, ka, kb, kc, ke]
    ext
    simp
    tauto
  rw [h8]
  ext t
  rw [mem_powersetCard, mem_image]
  constructor
  · rintro ⟨ht, h⟩
    have hlt : t.card < #{a, b, c, e} := by rw [h, h7]; decide
    obtain ⟨y, hy, hyt⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨y, hy, (eq_of_subset_of_card_le (subset_erase.2 ⟨ht, hyt⟩)
      (by rw [card_erase_of_mem hy, h7, h])).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨erase_subset _ _, by rw [card_erase_of_mem hy, h7]⟩

/-- The vertices opposite to the common side of two triangles are not joined. -/
theorem not_isEdge (hb : {a, b, c} ∈ triangles T) (he : {a, c, e} ∈ triangles T) (hbe : b ≠ e) :
    ¬T.IsEdge b e := by
  intro h
  obtain ⟨h1, h2, h3⟩ := ne_of_mem_triangles hb
  obtain ⟨-, h4, h5⟩ := ne_of_mem_triangles he
  have h6 : #{a, b, c, e} = 4 := by simp [*]
  have := card_le_three (T := T) (s := {a, b, c, e}) fun x hx y hy hxy => ?_
  · omega
  · have h7 {t} (ht : t ∈ triangles T) (hx : x ∈ t) (hy : y ∈ t) : T.IsEdge x y :=
      isEdge_of_mem_triangles ht hx hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    obtain rfl | rfl | rfl | rfl := hx <;> obtain rfl | rfl | rfl | rfl := hy <;>
      first
        | exact (hxy rfl).elim
        | (refine h7 hb ?_ ?_ <;> simp; done)
        | (refine h7 he ?_ ?_ <;> simp; done)
        | exact h
        | exact isEdge_comm.1 h

/-- The triangles after a flip, when the third vertex of the first triangle lies between the ends of
the diagonal. -/
theorem exists_flip_of_lt (hab : a < b) (hbc : b < c) (hb : {a, b, c} ∈ triangles T)
    (he : {a, c, e} ∈ triangles T) (hbe : b ≠ e) : ∃ d ∈ T.diagonals, d.1 = (a, c) ∧
      triangles (flip T d) = {{a, b, e}, {b, c, e}} ∪ (triangles T \ {{a, b, c}, {a, c, e}}) := by
  have he' : {a, e, c} ∈ triangles T := pair_comm e c ▸ he
  obtain ⟨h1, h2, h3⟩ := ne_of_mem_triangles hb
  obtain ⟨-, h4, h5⟩ := ne_of_mem_triangles he
  have hac := hab.trans hbc
  have hout := between_iff hb he' hbe
  rw [min_eq_left hac.le, max_eq_right hac.le] at hout
  have hout := hout.1 ⟨hab, hbc⟩
  let d : PolygonDiagonal n := ⟨(a, c), by dsimp only; omega, by dsimp only; omega⟩
  have hd : d ∈ T.diagonals := mem_of_mem_triangles hb (by simp [d]) (by simp [d])
  have hj {t} (ht : t ∈ triangles T) {x y} (hx : x ∈ t) (hy : y ∈ t) (hxy : x < y) : Joined T x y :=
    (isEdge_iff hxy).1 (isEdge_of_mem_triangles ht hx hy hxy.ne)
  have jab : Joined T a b := hj hb (by simp) (by simp) hab
  have jbc : Joined T b c := hj hb (by simp) (by simp) hbc
  have hq : T.quadrilateral d = ![a, b, c, e] := by
    refine quadrilateral_eq hab hbc jab jbc ?_
    obtain h | h := lt_or_gt_of_ne h4
    · have hce : c < e := by omega
      have jae : Joined T a e := hj he (by simp) (by simp) h
      have jce : Joined T c e := hj he (by simp) (by simp) hce
      exact .inr ⟨hce, jae, jce⟩
    · have jea : Joined T e a := hj he (by simp) (by simp) h
      have jec : Joined T e c := hj he (by simp) (by simp) (h.trans hac)
      exact .inl ⟨h, jea, jec⟩
  refine ⟨d, hd, rfl, ?_⟩
  have hne := not_isEdge hb he hbe
  have k1 : {a, b, e} ∉ triangles T := fun h =>
    hne (isEdge_of_mem_triangles h (by simp) (by simp) hbe)
  have k2 : {b, c, e} ∉ triangles T := fun h =>
    hne (isEdge_of_mem_triangles h (by simp) (by simp) hbe)
  rw [triangles_flip hd, hq, image_vec_four, powersetCard_three (by simp [*])]
  ext t
  simp only [mem_symmDiff, mem_insert, mem_singleton, mem_union, mem_sdiff]
  grind

/-- The same, when the third vertex of any of the two triangles lies between the ends. -/
theorem exists_flip_of_lt' (hac : a < c) (hb : {a, b, c} ∈ triangles T)
    (he : {a, c, e} ∈ triangles T) (hbe : b ≠ e) : ∃ d ∈ T.diagonals, d.1 = (a, c) ∧
      triangles (flip T d) = {{a, b, e}, {b, c, e}} ∪ (triangles T \ {{a, b, c}, {a, c, e}}) := by
  have he' : {a, e, c} ∈ triangles T := pair_comm e c ▸ he
  have h := between_iff hb he' hbe
  rw [min_eq_left hac.le, max_eq_right hac.le] at h
  by_cases h' : a < b ∧ b < c
  · exact exists_flip_of_lt h'.1 h'.2 hb he hbe
  · obtain ⟨h1, h2⟩ := not_not.1 (mt h.2 h')
    obtain ⟨d, hd, h3, h4⟩ := exists_flip_of_lt h1 h2 he' (pair_comm b c ▸ hb) hbe.symm
    refine ⟨d, hd, h3, ?_⟩
    have e1 : ({e, c, b} : Finset (Fin (n + 3))) = {b, c, e} := by ext; simp; tauto
    rw [h4, e1, pair_comm e b, pair_comm c b, pair_comm e c,
      pair_comm ({a, c, e} : Finset (Fin (n + 3)))]

/-- **A flip on a common side.** Two triangles with a common side lie on a diagonal, and the flip at
this diagonal replaces them by the other two triangles of their quadrilateral. -/
theorem exists_flip (hb : {a, b, c} ∈ triangles T) (he : {a, c, e} ∈ triangles T) (hbe : b ≠ e) :
    ∃ d ∈ T.diagonals, ({d.1.1, d.1.2} : Finset _) = {a, c} ∧
      triangles (flip T d) = {{a, b, e}, {b, c, e}} ∪ (triangles T \ {{a, b, c}, {a, c, e}}) := by
  obtain h | h := lt_or_gt_of_ne (ne_of_mem_triangles hb).2.1
  · obtain ⟨d, hd, h1, h2⟩ := exists_flip_of_lt' h hb he hbe
    exact ⟨d, hd, by rw [h1], h2⟩
  · have e1 : ({c, b, a} : Finset (Fin (n + 3))) = {a, b, c} := by ext; simp; tauto
    have e2 : ({b, a, e} : Finset (Fin (n + 3))) = {a, b, e} := insert_comm b a {e}
    have e3 : ({c, b, e} : Finset (Fin (n + 3))) = {b, c, e} := insert_comm c b {e}
    obtain ⟨d, hd, h1, h2⟩ := exists_flip_of_lt' h (e1 ▸ hb) (insert_comm a c {e} ▸ he) hbe
    refine ⟨d, hd, by rw [h1, pair_comm], ?_⟩
    rw [h2, e1, e2, e3, insert_comm c a, pair_comm ({b, c, e} : Finset (Fin (n + 3)))]

/-- The triangles that a flip of the set of triangles brings in were not there before. -/
theorem disjoint_triangles (hb : {a, b, c} ∈ triangles T) (he : {a, c, e} ∈ triangles T)
    (hbe : b ≠ e) : Disjoint (triangles T) {{a, b, e}, {b, c, e}} := by
  have h := not_isEdge hb he hbe
  rw [disjoint_insert_right, disjoint_singleton_right]
  exact ⟨fun h' => h (isEdge_of_mem_triangles h' (by simp) (by simp) hbe),
    fun h' => h (isEdge_of_mem_triangles h' (by simp) (by simp) hbe)⟩

/-- A diagonal is determined by the set of its ends. -/
theorem diagonal_ext {d d' : PolygonDiagonal n}
    (h : ({d.1.1, d.1.2} : Finset _) = {d'.1.1, d'.1.2}) : d = d' := by
  have h1 := d.2.1
  have h2 := d'.2.1
  have k1 : d.1.1 ∈ ({d'.1.1, d'.1.2} : Finset _) := h ▸ mem_insert_self _ _
  have k2 : d.1.2 ∈ ({d'.1.1, d'.1.2} : Finset _) := h ▸ by simp
  rw [mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff] at k1 k2
  exact diag_ext (by omega) (by omega)

/-- A flip of a set of triangles, for triangles of a triangulated polygon with a common side. -/
theorem isFlip_exchange (hb : {a, b, c} ∈ triangles T) (he : {a, c, e} ∈ triangles T)
    (hbe : b ≠ e) : SpineCalculus.PolygonFlips.IsFlip (triangles T)
      ({{a, b, e}, {b, c, e}} ∪ (triangles T \ {{a, b, c}, {a, c, e}})) := by
  obtain ⟨h1, h2, h3⟩ := ne_of_mem_triangles hb
  obtain ⟨-, h4, h5⟩ := ne_of_mem_triangles he
  refine ⟨a, b, c, e, _, by simp [*], ?_, ?_, rfl⟩
  · have h := (disjoint_triangles hb he hbe).mono_left
      (sdiff_subset (s := triangles T) (t := {{a, b, c}, {a, c, e}}))
    simp only [disjoint_insert_right, disjoint_singleton_right] at h ⊢
    exact ⟨by simp, by simp, h⟩
  · exact (union_sdiff_of_subset (by simp [insert_subset_iff, hb, he])).symm

/-- **Flips of sets of triangles.** Applied to the triangles of a triangulated polygon, the flips of
the proofs, which exchange the two triangles on one diagonal of a quadrilateral for those on the
other one, are the official flips: what arises are the sets of triangles of the triangulations that
differ from the given one by an official flip. -/
theorem isFlip_triangles_iff {B : Finset (Finset (Fin (n + 3)))} :
    SpineCalculus.PolygonFlips.IsFlip (triangles T) B ↔ ∃ T', IsFlip T T' ∧ triangles T' = B := by
  constructor
  · rintro ⟨a, b, c, e, X, h, hX, hA, rfl⟩
    have hb : {a, b, c} ∈ triangles T := by simp [hA]
    have he : {a, c, e} ∈ triangles T := by simp [hA]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨d, hd, -, h'⟩ := exists_flip hb he h.2.1.2
    refine ⟨_, ⟨d, hd, rfl⟩, ?_⟩
    rw [h', hA, union_sdiff_distrib, sdiff_self, bot_eq_empty, empty_union,
      sdiff_eq_self_of_disjoint (hX.mono_right ?_)]
    simp [insert_subset_iff]
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    obtain ⟨b, e, hbe, -, -, -, -, hb, he⟩ := exists_triangles hd
    rw [pair_comm e] at he
    obtain ⟨d', -, h, h'⟩ := exists_flip hb he hbe
    obtain rfl := diagonal_ext h
    exact h' ▸ isFlip_exchange hb he hbe

/-- A triangle with two given vertices has a third one. -/
theorem exists_eq_of_mem {t : Finset (Fin (n + 3))} (ht : t ∈ triangles T) (ha : a ∈ t) (hc : c ∈ t)
    (hac : a ≠ c) : ∃ b, t = {a, b, c} := by
  have h : #((t.erase a).erase c) = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hac.symm, hc⟩), card_erase_of_mem ha, (mem_filter.1 ht).2.1]
  obtain ⟨b, hb⟩ := card_eq_one.1 h
  refine ⟨b, ?_⟩
  rw [pair_comm, ← hb, insert_erase (mem_erase.2 ⟨hac.symm, hc⟩), insert_erase ha]

/-- **Flipping a common side.** Let `s` and `t` be the two triangles of a triangulated polygon on a
diagonal. The exchange `flipPair` of the proofs, which replaces them by the two triangles on the
other diagonal, gives the triangles of the official flip at this diagonal. -/
theorem flipPair_triangles {d : PolygonDiagonal n} {s t : Finset (Fin (n + 3))}
    (hs : s ∈ triangles T) (ht : t ∈ triangles T) (h : s ∩ t = {d.1.1, d.1.2}) :
    SpineCalculus.PolygonFlips.flipPair (triangles T) s t = triangles (flip T d) := by
  have hd := d.2.1
  have hne : d.1.1 ≠ d.1.2 := fun h => by rw [h] at hd; omega
  have h1 : d.1.1 ∈ s ∩ t := h ▸ mem_insert_self _ _
  have h2 : d.1.2 ∈ s ∩ t := h ▸ by simp
  obtain ⟨b, rfl⟩ := exists_eq_of_mem hs (mem_inter.1 h1).1 (mem_inter.1 h2).1 hne
  obtain ⟨e, rfl⟩ := exists_eq_of_mem ht (mem_inter.1 h1).2 (mem_inter.1 h2).2 hne
  have hbe : b ≠ e := by
    rintro rfl
    have := (mem_filter.1 hs).2.1
    rw [← inter_self {d.1.1, b, d.1.2}, h, card_pair hne] at this
    omega
  rw [pair_comm e] at ht ⊢
  obtain ⟨h3, -, h4⟩ := ne_of_mem_triangles hs
  obtain ⟨-, h5, h6⟩ := ne_of_mem_triangles ht
  obtain ⟨d', -, h', hd'⟩ := exists_flip hs ht hbe
  obtain rfl := diagonal_ext h'
  rw [hd', ← SpineCalculus.PolygonFlips.flipPair_quad (by simp [*]) sdiff_disjoint,
    union_sdiff_of_subset (by simp [insert_subset_iff, hs, ht])]

end Published2.Links.PolygonFlips

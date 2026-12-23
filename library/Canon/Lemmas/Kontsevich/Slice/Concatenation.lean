/-
An arc of a slice of a Morse knot is a concatenation of arcs of two smaller slices.
-/
import Canon.Kontsevich.SliceStack
import Canon.Lemmas.Kontsevich.Slice.Next

/-!
# The slice `K^{[a,c]}` as a concatenation of `K^{[a,b]}` and `K^{[b,c]}`

For a Morse knot `K` and heights `a < b < c` between the least and the greatest height of the
knot, the lists `Kontsevich.pieces K a b c` present the skeleton `K^{[a,c]}` as a
concatenation of the skeletons `K^{[a,b]}` and `K^{[b,c]}` in the sense of
`Jacobi.IsConcatenation`: every arc of the two smaller slices is a piece of exactly one component
of `K^{[a,c]}`, the pieces of a component come in turn from the two slices, and the whole knot is
made of an even number of pieces.

* `Kontsevich.mem_pieces`: the pieces of a component.
* `Kontsevich.isConcatenation_pieces`: the concatenation.
-/

open scoped Manifold Topology

open Set Filter

namespace Kontsevich

open SliceSpace (sliceSet IsStart Site kind)
open SliceSpace.stack (pieceStarts piece pieces)

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-! ### Lists -/

/-- In a strictly increasing list of real numbers, of two entries that follow each other the
first is smaller, and no entry lies strictly between them. -/
theorem isChain_consecutive_of_pairwise_lt {l : List ℝ} (h : l.Pairwise (· < ·)) :
    l.IsChain fun x y => x < y ∧ ∀ w ∈ l, ¬ (x < w ∧ w < y) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  refine ⟨List.pairwise_iff_getElem.1 h i (i + 1) (by omega) hi (Nat.lt_succ_self i),
    fun w hw hcon => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have mono : ∀ m n (hm : m < l.length) (hn : n < l.length), m ≤ n → l[m] ≤ l[n] := by
    intro m n hm hn hmn
    rcases Nat.lt_or_eq_of_le hmn with h' | rfl
    · exact (List.pairwise_iff_getElem.1 h m n hm hn h').le
    · exact le_rfl
  have h1 : i < j := by
    by_contra hij
    exact absurd (mono j i hj (by omega) (not_lt.1 hij)) (not_le.2 hcon.1)
  have h2 : j < i + 1 := by
    by_contra hij
    exact absurd (mono (i + 1) j hi hj (not_lt.1 hij)) (not_le.2 hcon.2)
  omega

/-- In a strictly increasing list of real numbers, every entry lies between the first and the
last. -/
theorem head_le_and_le_getLast_of_pairwise_lt {l : List ℝ} (h : l.Pairwise (· < ·))
    (hl : l ≠ []) {w : ℝ} (hw : w ∈ l) : l.head hl ≤ w ∧ w ≤ l.getLast hl := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  rw [List.head_eq_getElem, List.getLast_eq_getElem]
  constructor
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.1 h 0 j (by omega) hj h0).le
  · rcases Nat.lt_or_eq_of_le (show j ≤ l.length - 1 by omega) with h' | h'
    · exact (List.pairwise_iff_getElem.1 h j (l.length - 1) hj (by omega) h').le
    · subst h'
      exact le_rfl

/-- A chain is carried to a chain by a partial map that is defined on all entries and carries
related entries to related values. -/
theorem isChain_filterMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → Option β) (H : ∀ a b, R a b → ∀ x ∈ f a, ∀ y ∈ f b, S x y) :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → l.IsChain R → (l.filterMap f).IsChain S
  | [], _, _ => by simp
  | [a], hf, _ => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hf a (by simp))
    rw [List.filterMap_cons_some hx]
    simp
  | a :: b :: l, hf, hl => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hf a (by simp))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hf b (by simp))
    rw [List.isChain_cons_cons] at hl
    have ih := isChain_filterMap f H (l := b :: l)
      (fun c hc => hf c (List.mem_cons_of_mem _ hc)) hl.2
    rw [List.filterMap_cons_some hx]
    rw [List.filterMap_cons_some hy] at ih ⊢
    exact List.isChain_cons_cons.2 ⟨H a b hl.1 x hx y hy, ih⟩

/-- A partial map that is defined on all entries of a list keeps its length. -/
theorem length_filterMap_of_isSome {α β : Type*} (f : α → Option β) :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, hf => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hf a (by simp))
    rw [List.filterMap_cons_some hx, List.length_cons, List.length_cons,
      length_filterMap_of_isSome f fun c hc => hf c (List.mem_cons_of_mem _ hc)]

/-- In a list along which a property holds alternately, the first and the last entry agree on
the property exactly when the length is odd. -/
theorem odd_length_iff_of_isChain {α : Type*} {p : α → Prop} :
    ∀ {l : List α} (hl : l ≠ []), l.IsChain (fun x y => p x ↔ ¬ p y) →
      ((p (l.head hl) ↔ p (l.getLast hl)) ↔ Odd l.length)
  | [a], _, _ => by simp
  | a :: b :: l, _, h => by
    rw [List.isChain_cons_cons] at h
    have ih := odd_length_iff_of_isChain (l := b :: l) (List.cons_ne_nil _ _) h.2
    rw [List.head_cons] at ih
    rw [List.head_cons, List.getLast_cons (List.cons_ne_nil b l), List.length_cons,
      Nat.odd_add_one, ← ih]
    have h1 := h.1
    tauto

/-! ### The starts of the pieces -/

/-- Finitely many arcs of the slices `K^{[a,b]}` and `K^{[b,c]}` of a Morse knot start in a
turn of the knot. -/
theorem finite_pieceStarts (hK : K.IsMorse) (a b c s : ℝ) : (pieceStarts K a b c s).Finite := by
  refine ((finite_level_inter_Icc hK a s (s + 2 * Real.pi)).union
    ((finite_level_inter_Icc hK b s (s + 2 * Real.pi)).union
      (finite_level_inter_Icc hK c s (s + 2 * Real.pi)))).subset ?_
  rintro u ⟨hu, -, h | h⟩
  · rcases h.height_eq with e | e
    · exact Or.inl ⟨⟨hu.1, hu.2.le⟩, e⟩
    · exact Or.inr (Or.inl ⟨⟨hu.1, hu.2.le⟩, e⟩)
  · rcases h.height_eq with e | e
    · exact Or.inr (Or.inl ⟨⟨hu.1, hu.2.le⟩, e⟩)
    · exact Or.inr (Or.inr ⟨⟨hu.1, hu.2.le⟩, e⟩)

/-- The arc named by `Kontsevich.piece` at a parameter `u`, on a Morse knot: it is an arc
of the first slice exactly when an arc of the first slice starts at `u`; an arc of one of the two
slices starts at `u`; and the arc is named by the parameter of `[0, 2π)` of the same point. -/
theorem mem_piece (hK : K.IsMorse) {a b c u : ℝ} {x : Site K a b ⊕ Site K b c}
    (hx : x ∈ piece K a b c u) :
    (x.isLeft = true ↔ IsStart K a b u) ∧ (IsStart K a b u ∨ IsStart K b c u) ∧
      Sum.elim Subtype.val Subtype.val x = toIcoMod Real.two_pi_pos 0 u := by
  unfold piece at hx
  split_ifs at hx with h₁ h₂
  · obtain rfl := Option.mem_some_iff.1 hx
    exact ⟨⟨fun _ => isStart_toIcoMod.1 h₁, fun _ => rfl⟩,
      Or.inl (isStart_toIcoMod.1 h₁), rfl⟩
  · obtain rfl := Option.mem_some_iff.1 hx
    have h₂' := isStart_toIcoMod.1 h₂
    exact ⟨⟨fun h => Bool.noConfusion h, fun h => absurd h₂' (h.not_right hK)⟩, Or.inr h₂', rfl⟩
  · simp at hx

/-- Where an arc of one of the two slices starts, `Kontsevich.piece` names an arc. -/
theorem isSome_piece {a b c u : ℝ} (h : IsStart K a b u ∨ IsStart K b c u) :
    (piece K a b c u).isSome := by
  unfold piece
  split_ifs with h₁ h₂
  · rfl
  · rfl
  · exact absurd (h.imp isStart_toIcoMod.2 isStart_toIcoMod.2) (not_or.2 ⟨h₁, h₂⟩)

/-! ### The pieces of a component -/

/-- Two parameters within one turn of the knot that name the same point of the knot are
equal. -/
theorem eq_of_toIcoMod_eq {s u u' : ℝ} (hu : u ∈ Ico s (s + 2 * Real.pi))
    (hu' : u' ∈ Ico s (s + 2 * Real.pi))
    (h : toIcoMod Real.two_pi_pos 0 u = toIcoMod Real.two_pi_pos 0 u') : u = u' := by
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod Real.two_pi_pos).1 h
  rw [zsmul_eq_mul] at hn
  have hpi := Real.two_pi_pos
  have h1 : (n : ℝ) < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [hu.1, hu.2, hu'.1, hu'.2]
  have h2 : (-1 : ℝ) < n := by
    by_contra hcon
    push Not at hcon
    nlinarith [hu.1, hu.2, hu'.1, hu'.2]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  obtain rfl : n = 0 := by omega
  rw [Int.cast_zero, zero_mul] at hn
  linarith

/-- The list of the pieces of a component of the slice `K^{[a,c]}` of a Morse knot: the arcs
named at the starts of the arcs of the two smaller slices on the component, in increasing
order. -/
theorem pieces_eq (hK : K.IsMorse) (a b c : ℝ) (s : Site K a c) :
    pieces K a b c s =
      ((finite_pieceStarts hK a b c s.1).toFinset.sort (· ≤ ·)).filterMap
        (piece K a b c) := by
  unfold pieces
  rw [dif_pos (finite_pieceStarts hK a b c s.1)]

/-- The entries of the sorted list of the starts of the pieces. -/
theorem mem_sort_pieceStarts (hK : K.IsMorse) {a b c s u : ℝ} :
    u ∈ (finite_pieceStarts hK a b c s).toFinset.sort (· ≤ ·) ↔ u ∈ pieceStarts K a b c s := by
  rw [Finset.mem_sort, Set.Finite.mem_toFinset]

/-- The pieces of a component of the slice `K^{[a,c]}` of a Morse knot are the arcs named at
the starts of the arcs of the two smaller slices on the component. -/
theorem mem_pieces (hK : K.IsMorse) {a b c : ℝ} (s : Site K a c)
    {x : Site K a b ⊕ Site K b c} :
    x ∈ pieces K a b c s ↔ ∃ u ∈ pieceStarts K a b c s.1, x ∈ piece K a b c u := by
  rw [pieces_eq hK, List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, (mem_sort_pieceStarts hK).1 hu, hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, (mem_sort_pieceStarts hK).2 hu, hx⟩

/-- The arc named at a parameter is the given arc of one of the two slices, when the parameter
names the point of the knot at which that arc starts. -/
theorem piece_eq_some (hK : K.IsMorse) {a b c : ℝ} (hne₁ : sliceSet K a b ≠ univ)
    (hne₂ : sliceSet K b c ≠ univ) (t : Site K a b ⊕ Site K b c) {u : ℝ}
    (hu : toIcoMod Real.two_pi_pos 0 u = Sum.elim Subtype.val Subtype.val t) :
    piece K a b c u = some t := by
  rcases t with ⟨v, hv⟩ | ⟨v, hv⟩
  · change toIcoMod Real.two_pi_pos 0 u = v at hu
    subst hu
    have hstart := (hv.resolve_right fun h => hne₁ h.2).2
    unfold piece
    rw [dif_pos hstart]
  · change toIcoMod Real.two_pi_pos 0 u = v at hu
    subst hu
    have hstart := (hv.resolve_right fun h => hne₂ h.2).2
    unfold piece
    rw [dif_neg fun h => h.not_right hK hstart, dif_pos hstart]

/-- The pieces of a component are distinct. -/
theorem nodup_pieces (hK : K.IsMorse) (a b c : ℝ) (s : Site K a c) :
    (pieces K a b c s).Nodup := by
  rw [pieces_eq hK]
  have hpw : ((finite_pieceStarts hK a b c s.1).toFinset.sort (· ≤ ·)).Pairwise
      fun u u' => u < u' ∧ u ∈ pieceStarts K a b c s.1 ∧ u' ∈ pieceStarts K a b c s.1 :=
    (Finset.sortedLT_sort _).pairwise.imp_of_mem fun hu hu' h =>
      ⟨h, (mem_sort_pieceStarts hK).1 hu, (mem_sort_pieceStarts hK).1 hu'⟩
  refine List.Pairwise.filterMap _ ?_ hpw
  rintro u u' ⟨hlt, hu, hu'⟩ x hx y hy rfl
  exact hlt.ne (eq_of_toIcoMod_eq hu.1 hu'.1
    ((mem_piece hK hx).2.2.symm.trans (mem_piece hK hy).2.2))

/-- Two arcs of the slice `K^{[a,c]}` that start within one turn at `s < s'` have no piece in
common. -/
theorem not_toIcoMod_eq_of_mem_pieceStarts {a b c s s' u u' : ℝ} (hs : s ∈ Ico 0 (2 * Real.pi))
    (hs' : s' ∈ Ico 0 (2 * Real.pi)) (hss' : s < s') (hS : IsStart K a c s)
    (hS' : IsStart K a c s') (hu : u ∈ pieceStarts K a b c s)
    (hu' : u' ∈ pieceStarts K a b c s') :
    toIcoMod Real.two_pi_pos 0 u ≠ toIcoMod Real.two_pi_pos 0 u' := by
  intro h
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod Real.two_pi_pos).1 h
  rw [zsmul_eq_mul] at hn
  have hpi := Real.two_pi_pos
  have h1 : (n : ℝ) < 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [hu.1.1, hu.1.2, hu'.1.1, hu'.1.2, hs.1, hs.2, hs'.1, hs'.2]
  have h2 : (-1 : ℝ) < n := by
    by_contra hcon
    push Not at hcon
    nlinarith [hu.1.1, hu.1.2, hu'.1.1, hu'.1.2, hs.1, hs.2, hs'.1, hs'.2]
  have h1' : n < 2 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · rw [Int.cast_zero, zero_mul] at hn
    have huu' : u' = u := by linarith
    exact not_isStart_of_Icc_subset hu.2.1 hss' (huu' ▸ hu'.1.1) hS'
  · rw [Int.cast_one, one_mul] at hn
    have hS2 : IsStart K a c (s + 2 * Real.pi) := by
      simpa using hS.add_int_mul 1
    exact not_isStart_of_Icc_subset hu'.2.1
      (show s' < s + 2 * Real.pi by linarith [hs.1, hs'.2])
      (show s + 2 * Real.pi ≤ u' by linarith [hu.1.1]) hS2

/-- Two components of the slice `K^{[a,c]}` of a Morse knot have no piece in common. -/
theorem disjoint_pieces (hK : K.IsMorse) (a b c : ℝ) {s s' : Site K a c}
    (hss' : s ≠ s') : (pieces K a b c s).Disjoint (pieces K a b c s') := by
  intro x hx hx'
  obtain ⟨u, hu, hxu⟩ := (mem_pieces hK s).1 hx
  obtain ⟨u', hu', hxu'⟩ := (mem_pieces hK s').1 hx'
  have he : toIcoMod Real.two_pi_pos 0 u = toIcoMod Real.two_pi_pos 0 u' :=
    (mem_piece hK hxu).2.2.symm.trans (mem_piece hK hxu').2.2
  by_cases hX : sliceSet K a c = univ
  · refine hss' (Subtype.ext ?_)
    rw [(s.2.resolve_left fun h => not_isStart_of_eq_univ hX h.2).1,
      (s'.2.resolve_left fun h => not_isStart_of_eq_univ hX h.2).1]
  · have hs := s.2.resolve_right fun h => hX h.2
    have hs' := s'.2.resolve_right fun h => hX h.2
    rcases lt_trichotomy s.1 s'.1 with h | h | h
    · exact not_toIcoMod_eq_of_mem_pieceStarts hs.1 hs'.1 h hs.2 hs'.2 hu hu' he
    · exact hss' (Subtype.ext h)
    · exact not_toIcoMod_eq_of_mem_pieceStarts hs'.1 hs.1 h hs'.2 hs.2 hu' hu he.symm

/-- Every arc of the slices `K^{[a,b]}` and `K^{[b,c]}` of a Morse knot is a piece of a
component of `K^{[a,c]}`. -/
theorem exists_mem_pieces (hK : K.IsMorse) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hne₁ : sliceSet K a b ≠ univ) (hne₂ : sliceSet K b c ≠ univ)
    (t : Site K a b ⊕ Site K b c) : ∃ s : Site K a c, t ∈ pieces K a b c s := by
  have hU := sliceSet_union (K := K) hab hbc
  obtain ⟨v, hvt, hv, hstart⟩ : ∃ v, Sum.elim Subtype.val Subtype.val t = v ∧
      v ∈ Ico 0 (2 * Real.pi) ∧ (IsStart K a b v ∨ IsStart K b c v) := by
    rcases t with ⟨v, hv⟩ | ⟨v, hv⟩
    · have h := hv.resolve_right fun h => hne₁ h.2
      exact ⟨v, rfl, h.1, Or.inl h.2⟩
    · have h := hv.resolve_right fun h => hne₂ h.2
      exact ⟨v, rfl, h.1, Or.inr h.2⟩
  have hvX : v ∈ sliceSet K a c := by
    rw [← hU]
    exact hstart.imp (fun h => (isStart_iff.1 h).1) fun h => (isStart_iff.1 h).1
  have hvr : ∀ᶠ w in 𝓝[>] v, w ∈ sliceSet K a c := by
    rcases hstart with h | h
    · exact (isStart_iff.1 h).2.1.mono fun w hw => by rw [← hU]; exact Or.inl hw
    · exact (isStart_iff.1 h).2.1.mono fun w hw => by rw [← hU]; exact Or.inr hw
  have hmod : toIcoMod Real.two_pi_pos 0 v = v := (toIcoMod_eq_self _).2 (by simpa using hv)
  by_cases hX : sliceSet K a c = univ
  · refine ⟨⟨0, Or.inr ⟨rfl, hX⟩⟩, (mem_pieces hK _).2 ⟨v, ⟨?_, ?_, hstart⟩, ?_⟩⟩
    · simpa using hv
    · exact fun x _ => hX ▸ mem_univ x
    · exact piece_eq_some hK hne₁ hne₂ t (hmod.trans hvt.symm)
  · obtain ⟨s, hsv, hsub, hout⟩ := exists_arc_start hK hX hvX
    have hS : IsStart K a c s := by
      refine isStart_iff.2 ⟨hsub ⟨le_rfl, hsv⟩, ?_, fun h => ?_⟩
      · rcases eq_or_lt_of_le hsv with rfl | hlt
        · exact hvr
        · exact mem_nhdsGT_iff_exists_Ioo_subset.2
            ⟨v, hlt, fun x hx => hsub ⟨hx.1.le, hx.2.le⟩⟩
      · obtain ⟨w, hw1, hw2⟩ := (h.and hout).exists
        exact hw2 hw1
    have hv2 : v < s + 2 * Real.pi := by
      by_contra hcon
      have hS2 : IsStart K a c (s + 2 * Real.pi) := by simpa using hS.add_int_mul 1
      exact not_isStart_of_Icc_subset hsub (by linarith [Real.two_pi_pos]) (not_lt.1 hcon) hS2
    set k : ℤ := toIcoDiv Real.two_pi_pos 0 s with hk
    have hsk : toIcoMod Real.two_pi_pos 0 s = s - k * (2 * Real.pi) := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    refine ⟨⟨toIcoMod Real.two_pi_pos 0 s,
        Or.inl ⟨toIcoMod_mem_Ico' _ s, isStart_toIcoMod.2 hS⟩⟩,
      (mem_pieces hK _).2 ⟨v - k * (2 * Real.pi), ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · change v - k * (2 * Real.pi) ∈ Ico (toIcoMod Real.two_pi_pos 0 s)
        (toIcoMod Real.two_pi_pos 0 s + 2 * Real.pi)
      rw [hsk]
      exact ⟨by linarith, by linarith⟩
    · change Icc (toIcoMod Real.two_pi_pos 0 s) (v - k * (2 * Real.pi)) ⊆ sliceSet K a c
      rw [hsk]
      intro x hx
      rw [← mem_sliceSet_add_int_mul a c x k]
      exact hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have e : v - k * (2 * Real.pi) = v + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [e]
      exact hstart.imp (fun h => h.add_int_mul _) fun h => h.add_int_mul _
    · refine piece_eq_some hK hne₁ hne₂ t ?_
      rw [← zsmul_eq_mul, toIcoMod_sub_zsmul, hmod, hvt]

/-- The slice `K^{[a,c]}` of a Morse knot is cut into the arcs of the slices `K^{[a,b]}` and
`K^{[b,c]}`, none of which is the whole knot, so that diagrams on the pieces give diagrams on
the slice. -/
theorem isJoining_pieces (hK : K.IsMorse) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hne₁ : sliceSet K a b ≠ univ) (hne₂ : sliceSet K b c ≠ univ) :
    Jacobi.IsJoining (Sum.elim (kind K a b) (kind K b c)) (kind K a c)
      (pieces K a b c) := by
  refine ⟨⟨nodup_pieces hK a b c, fun s s' h => disjoint_pieces hK a b c h,
    exists_mem_pieces hK hab hbc hne₁ hne₂⟩, fun s => Or.inr ⟨fun t _ => ?_, ?_⟩⟩
  · rcases t with t | t
    · exact if_neg hne₁
    · exact if_neg hne₂
  · unfold kind
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Along a component of the slice `K^{[a,c]}` of a Morse knot, the arcs of `K^{[a,b]}` and of
`K^{[b,c]}` start in turn: of two starts that follow each other, exactly one is the start of an
arc of `K^{[a,b]}`. -/
theorem isChain_sort_pieceStarts (hK : K.IsMorse) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hne₁ : sliceSet K a b ≠ univ) (hne₂ : sliceSet K b c ≠ univ) (s : ℝ) :
    ((finite_pieceStarts hK a b c s).toFinset.sort (· ≤ ·)).IsChain
      fun u u' => IsStart K a b u ↔ ¬ IsStart K a b u' := by
  have hU := sliceSet_union (K := K) hab hbc
  refine (isChain_consecutive_of_pairwise_lt (Finset.sortedLT_sort _).pairwise).imp_of_mem_imp ?_
  rintro u u' hu hu' ⟨hlt, hno⟩
  rw [mem_sort_pieceStarts hK] at hu hu'
  have hsub : Icc u u' ⊆ sliceSet K a c := fun x hx => hu'.2.1 ⟨hu.1.1.trans hx.1, hx.2⟩
  have hbetween : ∀ w, u < w → w < u' →
      ¬ (IsStart K a b w ∨ IsStart K b c w) := fun w h1 h2 hw =>
    hno w ((mem_sort_pieceStarts hK).2
      ⟨⟨hu.1.1.trans h1.le, h2.trans hu'.1.2⟩,
        fun x hx => hu'.2.1 ⟨hx.1, hx.2.trans h2.le⟩, hw⟩) ⟨h1, h2⟩
  by_cases h₁ : IsStart K a b u
  · have h' : IsStart K b c u' :=
      isStart_next hK hne₁ hU (not_eventually_mem_right_and hK a b c)
        (not_eventually_mem_left_and hK a b c) h₁ hlt hsub hu'.2.2
        fun w h1 h2 hw => hbetween w h1 h2 (Or.inr hw)
    exact ⟨fun _ h => h.not_right hK h', fun _ => h₁⟩
  · have h₂ : IsStart K b c u := hu.2.2.resolve_left h₁
    have h' : IsStart K a b u' :=
      isStart_next hK hne₂ (by rw [union_comm]; exact hU)
        (fun s h => not_eventually_mem_right_and hK a b c s h.symm)
        (fun s h => not_eventually_mem_left_and hK a b c s h.symm) h₂ hlt hsub hu'.2.2.symm
        fun w h1 h2 hw => hbetween w h1 h2 (Or.inl hw)
    exact ⟨fun h => absurd h h₁, fun h => absurd h' h⟩

/-- The pieces of a component of the slice `K^{[a,c]}` of a Morse knot come in turn from the
slices `K^{[a,b]}` and `K^{[b,c]}`. -/
theorem isChain_pieces (hK : K.IsMorse) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hne₁ : sliceSet K a b ≠ univ) (hne₂ : sliceSet K b c ≠ univ) (s : Site K a c) :
    (pieces K a b c s).IsChain fun p q => p.isLeft ≠ q.isLeft := by
  rw [pieces_eq hK]
  refine isChain_filterMap _ ?_
    (fun u hu => isSome_piece ((mem_sort_pieceStarts hK).1 hu).2.2)
    (isChain_sort_pieceStarts hK hab hbc hne₁ hne₂ s.1)
  intro u u' h x hx y hy hxy
  have hx' := (mem_piece hK hx).1
  have hy' := (mem_piece hK hy).1
  rw [hxy] at hx'
  by_cases hu₁ : IsStart K a b u
  · exact h.1 hu₁ (hy'.1 (hx'.2 hu₁))
  · exact hu₁ (h.2 fun h' => hu₁ (hx'.1 (hy'.2 h')))

/-- Every component of the slice `K^{[a,c]}` of a Morse knot has a piece, when the slices
`K^{[a,b]}` and `K^{[b,c]}` are not the whole knot and the knot reaches the height `a`. -/
theorem exists_mem_pieceStarts (hK : K.IsMorse) {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hne₁ : sliceSet K a b ≠ univ) (ha : ∃ s, K.height 0 s ≤ a) (s : Site K a c) :
    ∃ u, u ∈ pieceStarts K a b c s.1 := by
  rcases s.2 with ⟨-, hstart⟩ | ⟨hs0, hX⟩
  · exact ⟨s.1, ⟨le_rfl, by linarith [Real.two_pi_pos]⟩,
      fun x hx => by rw [Icc_self] at hx; exact hx ▸ (isStart_iff.1 hstart).1,
      hstart.or_of_union hK hab.le hbc⟩
  · obtain ⟨p, hp⟩ := ha
    have hpa : a ≤ K.height 0 p := (show p ∈ sliceSet K a c from hX ▸ mem_univ p).1
    have hp₁ : p ∈ sliceSet K a b := ⟨hpa, hp.trans hab.le⟩
    obtain ⟨e, hep, hsub, hout⟩ := exists_arc_start hK hne₁ hp₁
    have hnear : ∀ᶠ w in 𝓝 p, w ∈ sliceSet K a b :=
      ((continuous_height K).continuousAt.eventually (Iio_mem_nhds (hp.trans_lt hab))).mono
        fun w hw => ⟨(show w ∈ sliceSet K a c from hX ▸ mem_univ w).1, le_of_lt hw⟩
    have hlt : e < p := by
      rcases eq_or_lt_of_le hep with rfl | h
      · obtain ⟨w, hw1, hw2⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hout).exists
        exact absurd hw1 hw2
      · exact h
    have hS : IsStart K a b e := by
      refine isStart_iff.2 ⟨hsub ⟨le_rfl, hep⟩, mem_nhdsGT_iff_exists_Ioo_subset.2
        ⟨p, hlt, fun x hx => hsub ⟨hx.1.le, hx.2.le⟩⟩, fun h => ?_⟩
      obtain ⟨w, hw1, hw2⟩ := (h.and hout).exists
      exact hw2 hw1
    refine ⟨toIcoMod Real.two_pi_pos 0 e, ?_, fun x _ => hX ▸ mem_univ x,
      Or.inl (isStart_toIcoMod.2 hS)⟩
    rw [hs0]
    exact toIcoMod_mem_Ico _ _ _

/-- Every component of the slice `K^{[a,c]}` of a Morse knot has a piece. -/
theorem pieces_ne_nil (hK : K.IsMorse) {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hne₁ : sliceSet K a b ≠ univ) (ha : ∃ s, K.height 0 s ≤ a) (s : Site K a c) :
    pieces K a b c s ≠ [] := by
  obtain ⟨u, hu⟩ := exists_mem_pieceStarts hK hab hbc hne₁ ha s
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (isSome_piece (K := K) hu.2.2)
  exact List.ne_nil_of_mem ((mem_pieces hK s).2 ⟨u, hu, hx⟩)

/-- When the slice `K^{[a,c]}` of a Morse knot is the whole knot, it is made of an even number
of arcs of the slices `K^{[a,b]}` and `K^{[b,c]}`. -/
theorem even_length_pieces (hK : K.IsMorse) {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hne₁ : sliceSet K a b ≠ univ) (hne₂ : sliceSet K b c ≠ univ) (ha : ∃ s, K.height 0 s ≤ a)
    (s : Site K a c) (hX : sliceSet K a c = univ) : Even (pieces K a b c s).length := by
  have hs0 : s.1 = 0 := (s.2.resolve_left fun h => not_isStart_of_eq_univ hX h.2).1
  have hU := sliceSet_union (K := K) hab.le hbc
  have hpi := Real.two_pi_pos
  rw [pieces_eq hK, length_filterMap_of_isSome _
    fun u hu => isSome_piece ((mem_sort_pieceStarts hK).1 hu).2.2]
  set L := (finite_pieceStarts hK a b c s.1).toFinset.sort (· ≤ ·) with hL
  have hpw : L.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hmem : ∀ {u}, u ∈ L ↔ u ∈ pieceStarts K a b c 0 := fun {u} => by
    rw [hL, mem_sort_pieceStarts hK, hs0]
  have hLne : L ≠ [] := by
    obtain ⟨u, hu⟩ := exists_mem_pieceStarts hK hab hbc hne₁ ha s
    exact List.ne_nil_of_mem ((mem_sort_pieceStarts hK).2 hu)
  rw [← Nat.not_odd_iff_even,
    ← odd_length_iff_of_isChain hLne (isChain_sort_pieceStarts hK hab.le hbc hne₁ hne₂ s.1)]
  have hf : L.head hLne ∈ Ico 0 (2 * Real.pi) ∧
      (IsStart K a b (L.head hLne) ∨ IsStart K b c (L.head hLne)) := by
    have h := hmem.1 (List.head_mem hLne)
    exact ⟨by simpa using h.1, h.2.2⟩
  have hl : L.getLast hLne ∈ Ico 0 (2 * Real.pi) ∧
      (IsStart K a b (L.getLast hLne) ∨ IsStart K b c (L.getLast hLne)) := by
    have h := hmem.1 (List.getLast_mem hLne)
    exact ⟨by simpa using h.1, h.2.2⟩
  have hsub : Icc (L.getLast hLne) (L.head hLne + 2 * Real.pi) ⊆ sliceSet K a c :=
    fun x _ => hX ▸ mem_univ x
  have hlt : L.getLast hLne < L.head hLne + 2 * Real.pi := by linarith [hl.1.2, hf.1.1]
  have hbetween : ∀ w, L.getLast hLne < w → w < L.head hLne + 2 * Real.pi →
      ¬ (IsStart K a b w ∨ IsStart K b c w) := by
    intro w h1 h2 hw
    rcases lt_or_ge w (2 * Real.pi) with h | h
    · have hwL : w ∈ L := hmem.2 ⟨⟨by linarith [hl.1.1], by linarith⟩,
        fun x _ => hX ▸ mem_univ x, hw⟩
      exact absurd (head_le_and_le_getLast_of_pairwise_lt hpw hLne hwL).2 (not_le.2 h1)
    · have hw' : IsStart K a b (w - 2 * Real.pi) ∨ IsStart K b c (w - 2 * Real.pi) := by
        have e : w - 2 * Real.pi = w + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast
          ring
        rw [e]
        exact hw.imp (fun h => h.add_int_mul _) fun h => h.add_int_mul _
      have hwL : w - 2 * Real.pi ∈ L := hmem.2 ⟨⟨by linarith, by linarith [hf.1.2]⟩,
        fun x _ => hX ▸ mem_univ x, hw'⟩
      have := (head_le_and_le_getLast_of_pairwise_lt hpw hLne hwL).1
      linarith
  have hf2 : IsStart K a b (L.head hLne + 2 * Real.pi) ∨
      IsStart K b c (L.head hLne + 2 * Real.pi) := by
    have e : L.head hLne + 2 * Real.pi = L.head hLne + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e]
    exact hf.2.imp (fun h => h.add_int_mul _) fun h => h.add_int_mul _
  have back : ∀ {p q : ℝ}, IsStart K p q (L.head hLne + 2 * Real.pi) →
      IsStart K p q (L.head hLne) := by
    intro p q h
    have e : L.head hLne + 2 * Real.pi = L.head hLne + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e] at h
    exact (isStart_add_int_mul 1).1 h
  intro hiff
  by_cases h₁ : IsStart K a b (L.getLast hLne)
  · have h' : IsStart K b c (L.head hLne) :=
      back (isStart_next hK hne₁ hU (not_eventually_mem_right_and hK a b c)
        (not_eventually_mem_left_and hK a b c) h₁ hlt hsub hf2
        fun w h1 h2 hw => hbetween w h1 h2 (Or.inr hw))
    exact (hiff.2 h₁).not_right hK h'
  · have h₂ : IsStart K b c (L.getLast hLne) := hl.2.resolve_left h₁
    have h' : IsStart K a b (L.head hLne) :=
      back (isStart_next hK hne₂ (by rw [union_comm]; exact hU)
        (fun s h => not_eventually_mem_right_and hK a b c s h.symm)
        (fun s h => not_eventually_mem_left_and hK a b c s h.symm) h₂ hlt hsub hf2.symm
        fun w h1 h2 hw => hbetween w h1 h2 (Or.inl hw))
    exact h₁ (hiff.1 h')

/-- **The slice `K^{[a,c]}` as a concatenation.** Let `K` be a Morse knot and `a < b < c`
heights between the least and the greatest height of `K`. Then the lists
`Kontsevich.pieces K a b c` present the skeleton `K^{[a,c]}` as a concatenation of the
skeletons `K^{[a,b]}` and `K^{[b,c]}`: every arc of the two smaller slices is a piece of exactly
one component, and the pieces of a component come in turn from the two slices. -/
theorem isConcatenation_pieces (hK : K.IsMorse) {a b c : ℝ}
    (ha : ∃ s, K.height 0 s ≤ a) (hab : a < b) (hbc : b < c) (hc : ∃ s, c ≤ K.height 0 s) :
    Jacobi.IsConcatenation (kind K a b) (kind K b c) (kind K a c)
      (pieces K a b c) := by
  have hne₁ : sliceSet K a b ≠ univ := sliceSet_ne_univ_of_lt_of_le hbc hc
  have hne₂ : sliceSet K b c ≠ univ := sliceSet_ne_univ_of_le_of_lt hab ha
  refine ⟨isJoining_pieces hK hab.le hbc.le hne₁ hne₂,
    isChain_pieces hK hab.le hbc.le hne₁ hne₂,
    pieces_ne_nil hK hab hbc.le hne₁ ha, fun s hs => Or.inr ?_⟩
  refine even_length_pieces hK hab hbc.le hne₁ hne₂ ha s ?_
  by_contra hX
  rw [kind, if_neg hX] at hs
  exact absurd hs (by decide)

end Kontsevich

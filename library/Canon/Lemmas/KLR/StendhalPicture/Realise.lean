import Canon.Lemmas.KLR.StendhalPicture.Events
import Canon.Lemmas.KLR.StendhalPicture.Positions

/-!
# Drawing the events of a run

Every run of crossings and dots is read off from a picture, and two successive events on different
strands are read off in both orders from a picture that has them at the same height.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalDiagram (Piece Neighbours)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StrandRow

variable {r r' : StrandRow l ν} {x x' : Strand l ν → ℝ}

/-- Two families of positions with the same row are in the same order. -/
theorem Fits.lt_iff_lt (h : r.Fits x) (h' : r.Fits x') (hx : Function.Injective x)
    (hx' : Function.Injective x') (hr : ∀ m m' : Fin l, m < m' → x (Sum.inl m) < x (Sum.inl m'))
    (hr' : ∀ m m' : Fin l, m < m' → x' (Sum.inl m) < x' (Sum.inl m')) (s t : Strand l ν) :
    x s < x t ↔ x' s < x' t := by
  rcases s with m | a <;> rcases t with m' | b
  · have key : ∀ {z : Strand l ν → ℝ}, (∀ m m' : Fin l, m < m' → z (Sum.inl m) < z (Sum.inl m')) →
        (z (Sum.inl m) < z (Sum.inl m') ↔ m < m') := fun {z} hz => by
      refine ⟨fun hlt => ?_, hz m m'⟩
      by_contra! hle
      rcases hle.eq_or_lt with rfl | hle
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (hz _ _ hle)
    rw [key hr, key hr']
  · rw [← not_iff_not, not_lt, not_lt, (hx.ne (by simp)).le_iff_lt, (hx'.ne (by simp)).le_iff_lt,
      h.lt_red_iff, h'.lt_red_iff]
  · rw [h.lt_red_iff, h'.lt_red_iff]
  · rw [h.lt_iff, h'.lt_iff]

end StrandRow

namespace StendhalPicture

open StrandRow

/-- The strands of a picture are at different positions at the top. -/
theorem curve_one_injective (P : StendhalPicture lam ν) : Function.Injective fun s => P.curve s 1 :=
  fun s t h => by
    by_contra hst
    exact lt_irrefl _ (P.crosses hst h).2.1

theorem curve_zero_injective (P : StendhalPicture lam ν) :
    Function.Injective fun s => P.curve s 0 := fun s t h => by
    by_contra hst
    exact lt_irrefl _ (P.crosses hst h).1

theorem fits_row_one (P : StendhalPicture lam ν) : (P.row 1).Fits fun s => P.curve s 1 :=
  fits_row fun _ _ hst => P.curve_one_injective.ne hst

theorem fits_row_zero (P : StendhalPicture lam ν) : (P.row 0).Fits fun s => P.curve s 0 :=
  fits_row fun _ _ hst => P.curve_zero_injective.ne hst

/-- A picture is continued at the top by crossings of partners and by dots at one height. -/
theorem exists_extend (P : StendhalPicture lam ν) {r : StrandRow l ν}
    {q : Equiv.Perm (Strand l ν)} {D : Finset (Fin (Multiset.card ν))}
    (h : Pairing q (P.row 1).pos r.pos) (hD : ∀ a ∈ D, q (Sum.inr a) = Sum.inr a) :
    ∃ P' : StendhalPicture lam ν, P'.label = P.label ∧ P'.row 0 = P.row 0 ∧ P'.row 1 = r ∧
      ∀ y e, P'.HasEvent y e ↔ (∃ z, y = lower z ∧ P.HasEvent z e) ∨ (y = upper half ∧
        ((∃ s, q s ≠ s ∧ e = s(s, q s)) ∨ ∃ a ∈ D, e = s(Sum.inr a, Sum.inr a))) := by
  have hred (r : StrandRow l ν) (m m' : Fin l) : m < m' → r.pos (Sum.inl m) < r.pos (Sum.inl m') :=
    (r.pos_red_lt_red m m').2
  have hj : ∀ s t, P.curve s 1 < P.curve t 1 ↔
      Pairing.curve q (P.row 1).pos r.pos s 0 < Pairing.curve q (P.row 1).pos r.pos t 0 := by
    intro s t
    rw [Pairing.curve, Pairing.curve, bend_zero, bend_zero]
    exact P.fits_row_one.lt_iff_lt (P.row 1).fits_pos P.curve_one_injective (P.row 1).pos_injective
      (fun m m' hm => P.red_lt hm 1) (hred _) s t
  have hd := P.isDiagram.glue (h.isDiagram (hred _) hD) hj
  have h0 : ∀ s, glue (P.curve s) (Pairing.curve q (P.row 1).pos r.pos s) 0 = P.curve s 0 :=
    fun s => by
      have e : lower 0 = 0 := Subtype.ext (by show (0 : ℝ) / 3 = 0; norm_num)
      rw [← e, glue_lower, e]
  have h1 : ∀ s, glue (P.curve s) (Pairing.curve q (P.row 1).pos r.pos s) 1 = r.pos s :=
    fun s => by
      have e : upper 1 = 1 := Subtype.ext (by show ((1 : ℝ) + 2) / 3 = 1; norm_num)
      rw [← e, glue_upper, Pairing.curve, bend_one]
  let P' : StendhalPicture lam ν :=
    { label := P.label
      curve := fun s => glue (P.curve s) (Pairing.curve q (P.row 1).pos r.pos s)
      dots := glueDots P.dots (midDots D)
      red_lt := hd.red_lt
      black_lt := fun {a b} hab => by rw [h0, h0]; exact P.black_lt hab
      crosses := hd.crosses
      eq_or_eq := hd.eq_or_eq
      dot_free := hd.dot_free }
  refine ⟨P', rfl, ?_, ?_, fun y e => ?_⟩
  · refine P'.fits_row_zero.eq (P.fits_row_zero.congr fun s t => ?_)
    show _ ↔ glue _ _ 0 < glue _ _ 0
    rw [h0, h0]
  · refine P'.fits_row_one.eq (r.fits_pos.congr fun s t => ?_)
    show _ ↔ glue _ _ 1 < glue _ _ 1
    rw [h1, h1]
  · refine (P.isDiagram.event_glue hj).trans (or_congr Iff.rfl ?_)
    simp only [h.event_iff]
    constructor
    · rintro ⟨z, rfl, rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨half, rfl, rfl, h⟩

/-- The events in which the partners under `q` cross and the strands in `D` get a dot. -/
def eventsOf (q : Equiv.Perm (Strand l ν)) (D : Finset (Fin (Multiset.card ν))) :
    Set (Sym2 (Strand l ν)) :=
  {e | (∃ s, q s ≠ s ∧ e = s(s, q s)) ∨ ∃ a ∈ D, e = s(Sum.inr a, Sum.inr a)}

/-- The black strand that carries the dot of an event. -/
def dotted (e : Sym2 (Strand l ν)) : Finset (Fin (Multiset.card ν)) :=
  Finset.univ.filter fun a => e = s(Sum.inr a, Sum.inr a)

theorem swapOf_ne {e : Sym2 (Strand l ν)} {s : Strand l ν} (h : swapOf e s ≠ s) :
    s ∈ e ∧ e = s(s, swapOf e s) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [swapOf_mk] at h ⊢
    have hs : s = u ∨ s = v := by
      by_contra! hs
      exact h (Equiv.swap_apply_of_ne_of_ne hs.1 hs.2)
    rcases hs with rfl | rfl
    · exact ⟨Sym2.mem_mk_left _ _, by rw [Equiv.swap_apply_left]⟩
    · exact ⟨Sym2.mem_mk_right _ _, by rw [Equiv.swap_apply_right, Sym2.eq_swap]⟩

/-- The strands of a dot or crossing on a row. -/
theorem _root_.KLR.StrandRow.Draws.eventsOf {i : Seq ν} {r r' : StrandRow l ν}
    {e : Sym2 (Strand l ν)} {p : Piece lam ν} (h : Draws i r e p r') :
    eventsOf (swapOf e) (dotted e) = {e} := by
  have he : (∃ a, e = s(Sum.inr a, Sum.inr a)) ∨ ∃ s, swapOf e s ≠ s := by
    cases h with
    | dot _ j => exact Or.inl ⟨_, rfl⟩
    | cross _ j hn =>
      refine Or.inr ⟨Sum.inr (r.order (lo j)), ?_⟩
      rw [swapOf_mk, Equiv.swap_apply_left]
      simp [lo, hi, Fin.ext_iff]
    | left _ _ m ho h => exact Or.inr ⟨Sum.inl m, by rw [swapOf_mk, Equiv.swap_apply_left]; simp⟩
    | right _ _ m ho h => exact Or.inr ⟨Sum.inl m, by rw [swapOf_mk, Equiv.swap_apply_left]; simp⟩
  ext e'
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact (swapOf_ne hs).2.symm
    · exact (Finset.mem_filter.1 ha).2.symm
  · rintro rfl
    rcases he with ⟨a, ha⟩ | ⟨s, hs⟩
    · exact Or.inr ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, ha⟩
    · exact Or.inl ⟨s, hs, (swapOf_ne hs).2⟩

theorem swapOf_dotted {e : Sym2 (Strand l ν)} {a : Fin (Multiset.card ν)} (h : a ∈ dotted e) :
    e = s(Sum.inr a, Sum.inr a) ∧ swapOf e (Sum.inr a) = Sum.inr a := by
  have h' := (Finset.mem_filter.1 h).2
  exact ⟨h', by rw [h', swapOf_mk, Equiv.swap_self]; rfl⟩

/-- A picture is continued at the top by a crossing or dot. -/
theorem exists_extend_one (P : StendhalPicture lam ν) {r : StrandRow l ν} {e : Sym2 (Strand l ν)}
    {p : Piece lam ν} (h : Draws P.label (P.row 1) e p r) :
    ∃ P' : StendhalPicture lam ν, P'.label = P.label ∧ P'.row 0 = P.row 0 ∧ P'.row 1 = r ∧
      ∀ y e', P'.HasEvent y e' ↔
        (∃ z, y = lower z ∧ P.HasEvent z e') ∨ (y = upper half ∧ e' = e) := by
  obtain ⟨P', h1, h2, h3, h4⟩ := P.exists_extend h.pairing fun a ha => (swapOf_dotted ha).2
  refine ⟨P', h1, h2, h3, fun y e' => (h4 y e').trans (or_congr Iff.rfl (and_congr Iff.rfl ?_))⟩
  exact Set.ext_iff.1 h.eventsOf e'

/-- A picture is continued at the top by two events on different strands at the same height. -/
theorem exists_extend_two (P : StendhalPicture lam ν) {r r' : StrandRow l ν}
    {e e' : Sym2 (Strand l ν)} {p p' : Piece lam ν} (h : Draws P.label (P.row 1) e p r)
    (h' : Draws P.label r e' p' r') (he : ∀ s, ¬ (s ∈ e ∧ s ∈ e')) :
    ∃ P' : StendhalPicture lam ν, P'.label = P.label ∧ P'.row 0 = P.row 0 ∧ P'.row 1 = r' ∧
      ∀ y e'', P'.HasEvent y e'' ↔
        (∃ z, y = lower z ∧ P.HasEvent z e'') ∨ (y = upper half ∧ (e'' = e ∨ e'' = e')) := by
  have hq : ∀ s, swapOf e s = s ∨ swapOf e' s = s := fun s => by
    by_contra! hs
    exact he s ⟨(swapOf_ne hs.1).1, (swapOf_ne hs.2).1⟩
  have hD : ∀ a ∈ dotted e ∪ dotted e', (swapOf e * swapOf e') (Sum.inr a) = Sum.inr a := by
    intro a ha
    rw [Equiv.Perm.mul_apply]
    rcases Finset.mem_union.1 ha with ha | ha
    · have h1 : swapOf e' (Sum.inr a) = Sum.inr a := by
        by_contra hne
        exact he (Sum.inr a) ⟨by rw [(swapOf_dotted ha).1]; simp, (swapOf_ne hne).1⟩
      rw [h1, (swapOf_dotted ha).2]
    · have h1 : swapOf e (Sum.inr a) = Sum.inr a := by
        by_contra hne
        exact he (Sum.inr a) ⟨(swapOf_ne hne).1, by rw [(swapOf_dotted ha).1]; simp⟩
      rw [(swapOf_dotted ha).2, h1]
  obtain ⟨P', h1, h2, h3, h4⟩ := P.exists_extend (h.pairing.mul h'.pairing hq) hD
  refine ⟨P', h1, h2, h3, fun y f => (h4 y f).trans (or_congr Iff.rfl (and_congr Iff.rfl ?_))⟩
  have h5 := Set.ext_iff.1 h.eventsOf f
  have h6 := Set.ext_iff.1 h'.eventsOf f
  rw [Set.mem_singleton_iff] at h5 h6
  rw [← h5, ← h6]
  have hmul (s) : (swapOf e * swapOf e') s =
      if swapOf e' s = s then swapOf e s else swapOf e' s := by
    rw [Equiv.Perm.mul_apply]
    split_ifs with hs
    · rw [hs]
    · refine (hq _).resolve_right fun hs' => hs ?_
      exact (swapOf e').injective hs'
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨a, ha, rfl⟩)
    · rw [hmul] at hs ⊢
      split_ifs at hs ⊢ with h7
      · exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
      · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
    · rcases Finset.mem_union.1 ha with ha | ha
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
  · rintro ((⟨s, hs, rfl⟩ | ⟨a, ha, rfl⟩) | (⟨s, hs, rfl⟩ | ⟨a, ha, rfl⟩))
    · have h7 : swapOf e' s = s := (hq s).resolve_left hs
      exact Or.inl ⟨s, by rw [hmul, if_pos h7]; exact hs, by rw [hmul, if_pos h7]⟩
    · exact Or.inr ⟨a, Finset.mem_union_left _ ha, rfl⟩
    · exact Or.inl ⟨s, by rw [hmul, if_neg hs]; exact hs, by rw [hmul, if_neg hs]⟩
    · exact Or.inr ⟨a, Finset.mem_union_right _ ha, rfl⟩

theorem lower_lt_lower {y z : unitInterval} : lower y < lower z ↔ y < z := by
  show (y : ℝ) / 3 < z / 3 ↔ (y : ℝ) < z
  constructor <;> intro h <;> linarith

theorem lower_lt_upper (y z : unitInterval) (hz : 0 < z) : lower y < upper z := by
  have h1 := y.2.2
  have h2 : (0 : ℝ) < z := hz
  show (y : ℝ) / 3 < (z + 2) / 3
  linarith

variable {P P' : StendhalPicture lam ν} {L : List (unitInterval × Sym2 (Strand l ν))}
  {N : List (Sym2 (Strand l ν))}

/-- The crossings and dots of a continued picture. -/
theorem mem_extend (hL : ∀ y e, P.HasEvent y e ↔ (y, e) ∈ L)
    (h : ∀ y e, P'.HasEvent y e ↔
      (∃ z, y = lower z ∧ P.HasEvent z e) ∨ (y = upper half ∧ e ∈ N)) (y : unitInterval)
    (e : Sym2 (Strand l ν)) :
    P'.HasEvent y e ↔ (y, e) ∈ L.map (Prod.map lower id) ++ N.map (Prod.mk (upper half)) := by
  rw [h, List.mem_append, List.mem_map, List.mem_map]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨z, rfl, hz⟩; exact ⟨(z, e), (hL z e).1 hz, rfl⟩
  · rintro ⟨⟨z, e'⟩, hz, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨z, rfl, (hL z e').2 hz⟩
  · rintro ⟨rfl, he⟩; exact ⟨e, he, rfl⟩
  · rintro ⟨e', he, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨rfl, he⟩

theorem map_snd_extend (L : List (unitInterval × Sym2 (Strand l ν))) (N : List (Sym2 (Strand l ν)))
    (y : unitInterval) :
    (L.map (Prod.map lower id) ++ N.map (Prod.mk y)).map Prod.snd = L.map Prod.snd ++ N := by
  simp [Function.comp_def]

theorem half_pos : 0 < half := show (0 : ℝ) < 1 / 2 by norm_num

/-- Reading a continued picture, with the new events in any order. -/
theorem WeaklyReads.extend (hL : P.WeaklyReads L) (hN : N.Nodup)
    (h : ∀ y e, P'.HasEvent y e ↔
      (∃ z, y = lower z ∧ P.HasEvent z e) ∨ (y = upper half ∧ e ∈ N)) :
    P'.WeaklyReads (L.map (Prod.map lower id) ++ N.map (Prod.mk (upper half))) := by
  refine ⟨?_, ?_, mem_extend hL.2.2 h⟩
  · refine List.nodup_append.2 ⟨hL.1.map (lower_injective.prodMap Function.injective_id),
      hN.map (Prod.mk_right_injective _), ?_⟩
    rintro _ h1 _ h2 rfl
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨e, -, he⟩ := List.mem_map.1 h2
    exact (lower_lt_upper p.1 half half_pos).ne' (congrArg Prod.fst he)
  · refine List.pairwise_append.2 ⟨List.pairwise_map.2 (hL.2.1.imp fun {p q} hpq => ?_),
      List.pairwise_map.2 (hN.imp fun _ => le_rfl), ?_⟩
    · exact not_lt.1 fun hlt => hpq.not_gt (lower_lt_lower.1 hlt)
    · intro _ h1 _ h2
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 h2
      exact (lower_lt_upper p.1 half half_pos).le

/-- Reading a picture continued by one event. -/
theorem Reads.extend (hL : P.Reads L) {e : Sym2 (Strand l ν)}
    (h : ∀ y e', P'.HasEvent y e' ↔
      (∃ z, y = lower z ∧ P.HasEvent z e') ∨ (y = upper half ∧ e' = e)) :
    P'.Reads (L.map (Prod.map lower id) ++ [(upper half, e)]) := by
  refine ⟨List.pairwise_append.2 ⟨List.pairwise_map.2 (hL.1.imp fun {p q} hpq =>
    lower_lt_lower.2 hpq), List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro _ h1 _ h2
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 h1
    rw [List.mem_singleton.1 h2]
    exact lower_lt_upper p.1 half half_pos
  · exact mem_extend (N := [e]) hL.2 fun y e' => by rw [h, List.mem_singleton]

end StendhalPicture

namespace StrandRow.Run

variable {i : Seq ν} {r r'' : StrandRow l ν} {M : List (Sym2 (Strand l ν))}
  {w : List (Piece lam ν)}

/-- The last event of a run. -/
theorem of_concat {e : Sym2 (Strand l ν)} (h : Run i r (M ++ [e]) w r'') :
    ∃ (w' : List (Piece lam ν)) (r' : StrandRow l ν) (p : Piece lam ν),
      Run i r M w' r' ∧ Draws i r' e p r'' := by
  obtain ⟨r', w₁, w₂, h1, h2, -⟩ := h.exists_append
  cases h2 with
  | cons hd h => cases h; exact ⟨w₁, r', _, h1, hd⟩

end StrandRow.Run

namespace StendhalPicture

open StrandRow

/-- The picture without crossings and dots: vertical strands, arranged as in the triple `s`. -/
noncomputable def straight (s : StendhalTriple lam ν) : StendhalPicture lam ν :=
  let r : StrandRow l ν := ⟨1, s.kappa⟩
  have hne : ∀ {x y : Strand l ν}, x ≠ y → r.pos x ≠ r.pos y := fun h => r.pos_injective.ne h
  { label := s.seq
    curve := fun x => ContinuousMap.const _ (r.pos x)
    dots := fun _ => ∅
    red_lt := fun {m m'} h _ => (r.pos_red_lt_red m m').2 h
    black_lt := fun {a b} h => (r.pos_black_lt_black a b).2 h
    crosses := fun hst _ h => absurd h (hne hst)
    eq_or_eq := fun hst h _ => absurd h (hne hst)
    dot_free := fun h => absurd h (Finset.notMem_empty _) }

theorem row_straight (s : StendhalTriple lam ν) (y : unitInterval) :
    (straight s).row y = ⟨1, s.kappa⟩ :=
  (fits_row fun _ _ h => (StrandRow.pos_injective ⟨1, s.kappa⟩).ne h).eq (StrandRow.fits_pos _)

theorem triple_straight (s : StendhalTriple lam ν) (y : unitInterval) :
    (straight s).triple y = s := by
  rw [← triple_row, row_straight]
  rfl

theorem reads_straight (s : StendhalTriple lam ν) : (straight s).Reads [] := by
  refine ⟨List.Pairwise.nil, fun y e => iff_of_false ?_ List.not_mem_nil⟩
  rintro (⟨x, x', hx, h, -⟩ | ⟨a, h, -⟩)
  · exact (StrandRow.pos_injective ⟨1, s.kappa⟩).ne hx h
  · exact Finset.notMem_empty _ h

/-- **Every run is read off from a picture.** -/
theorem exists_reads {i : Seq ν} {r r' : StrandRow l ν} {M : List (Sym2 (Strand l ν))}
    {w : List (Piece lam ν)} (h : Run i r M w r') (hr : r.order = 1) :
    ∃ (P : StendhalPicture lam ν) (L : _), P.label = i ∧ P.row 0 = r ∧ P.row 1 = r' ∧ P.Reads L ∧
      L.map Prod.snd = M := by
  induction M using List.reverseRecOn generalizing r' w with
  | nil =>
    cases h
    have h (y) : (straight (lam := lam) ⟨i, r.kappa⟩).row y = r :=
      (row_straight _ y).trans (StrandRow.ext hr.symm rfl)
    exact ⟨straight ⟨i, r.kappa⟩, [], rfl, h 0, h 1, reads_straight _, rfl⟩
  | append_singleton M e ih =>
    obtain ⟨w', r₁, p, h1, h2⟩ := h.of_concat
    obtain ⟨P, L, rfl, rfl, rfl, hL, rfl⟩ := ih h1
    obtain ⟨P', h3, h4, h5, h6⟩ := P.exists_extend_one h2
    exact ⟨P', _, h3, h4, h5, hL.extend h6, by simp⟩

/-- **Two events on different strands at the same height.** Two successive events on different
strands are read off in both orders from one picture. -/
theorem exists_weaklyReads_swap {i : Seq ν} {r r' : StrandRow l ν} {u v : List (Sym2 (Strand l ν))}
    {e e' : Sym2 (Strand l ν)} {w : List (Piece lam ν)} (h : Run i r (u ++ e :: e' :: v) w r')
    (he : ∀ s, ¬ (s ∈ e ∧ s ∈ e')) (hr : r.order = 1) :
    ∃ (P : StendhalPicture lam ν) (L L' : _), P.label = i ∧ P.row 0 = r ∧ P.row 1 = r' ∧
      P.WeaklyReads L ∧ P.WeaklyReads L' ∧ L.map Prod.snd = u ++ e :: e' :: v ∧
      L'.map Prod.snd = u ++ e' :: e :: v := by
  induction v using List.reverseRecOn generalizing r' w with
  | nil =>
    obtain ⟨r₁, w₁, w₂, h1, h2, -⟩ := h.exists_append
    obtain ⟨P, L, rfl, rfl, rfl, hL, rfl⟩ := exists_reads h1 hr
    cases h2 with
    | cons hd h2 =>
      cases h2 with
      | cons hd' h2 =>
        cases h2
        obtain ⟨P', h3, h4, h5, h6⟩ := P.exists_extend_two hd hd' he
        have hne : e ≠ e' := fun hee => by
          subst hee
          induction e using Sym2.ind with
          | _ s t => exact he s ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        have hL' : P.WeaklyReads L :=
          ⟨hL.1.imp fun hpq e => hpq.ne (congrArg Prod.fst e), hL.1.imp fun hpq => hpq.le, hL.2⟩
        exact ⟨P', _, _, h3, h4, h5,
          hL'.extend (N := [e, e']) (by simpa using hne) fun y f => by simp [h6],
          hL'.extend (N := [e', e]) (by simpa using hne.symm) fun y f => by
            simp [h6, or_comm (a := f = e)], by simp, by simp⟩
  | append_singleton v f ih =>
    have h' : Run i r ((u ++ e :: e' :: v) ++ [f]) w r' := by simpa using h
    obtain ⟨w', r₁, p, h1, h2⟩ := h'.of_concat
    obtain ⟨P, L, L', rfl, rfl, rfl, hL, hL', h3, h4⟩ := ih h1
    obtain ⟨P', h5, h6, h7, h8⟩ := P.exists_extend_one h2
    exact ⟨P', _, _, h5, h6, h7, hL.extend (N := [f]) (by simp) fun y e' => by simp [h8],
      hL'.extend (N := [f]) (by simp) fun y e' => by simp [h8],
      (map_snd_extend _ _ _).trans (by rw [h3]; simp),
      (map_snd_extend _ _ _).trans (by rw [h4]; simp)⟩

end StendhalPicture

end KLR

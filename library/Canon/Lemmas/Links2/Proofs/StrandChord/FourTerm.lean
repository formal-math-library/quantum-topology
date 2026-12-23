import Canon.Lemmas.Links2.Proofs.StrandChord.Words

/-!
# The four-term relations among chord diagrams on strands

The chord diagrams with `n` chords on `m` strands of the proofs
(`Canon.FiniteType.ChordDiagram (Skeleton.strands m) n`) are the official diagrams on the strands
`Fin m` with `n` chords, and the four-term relations of the proofs are the official ones.

## Main statements

* `Published2.Links.StrandWords.ofOther`: the official diagram of a diagram of the proofs, with
  `ofOther_injective` and `exists_ofOther_eq`.
* `Published2.Links.StrandWords.satisfiesFourTerm_ofOther`: the classes in the official algebra of
  chord diagrams satisfy the four-term relations of the proofs.
* `Published2.Links.StrandWords.eq_of_isFourTermQuad`: a function on diagrams that satisfies the
  four-term relations of the proofs satisfies the official ones.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.Diagram
open Canon.FiniteType (Skeleton ChordWord FourTermData FramedChordSpace SatisfiesFourTerm)

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m n : ℕ}

/-- A sum over the components of a family of strands. -/
theorem sum_strands {M : Type*} [AddCommMonoid M] (f : (Skeleton.strands m).Component → M) :
    ∑ c, f c = ∑ s : Fin m, f (Sum.inr s) := by
  rw [Fintype.sum_sum_type]
  simp

theorem count_strandWord (w : ChordWord (Skeleton.strands m) α) (a : α) :
    ∑ s, (w.word (Sum.inr s)).count a = 2 :=
  (sum_strands _).symm.trans (w.count_eq_two a)

/-- The chord diagram on strands drawn by a chord diagram of the proofs, whose words list the
chord ends along each strand. -/
def ofOther (D : Canon.FiniteType.ChordDiagram (Skeleton.strands m) n) : Diagram (Fin m) :=
  Quotient.liftOn D (fun w => ofWords fun s => w.word (Sum.inr s)) fun w w' h => by
    obtain ⟨e, he⟩ := h
    have h : (fun s => w'.word (Sum.inr s)) = fun s => (w.word (Sum.inr s)).map e :=
      funext fun s => (he (Sum.inr s)).symm
    rw [h, ofWords_map e.injective]

theorem ofOther_mk (w : ChordWord (Skeleton.strands m) (Fin n)) :
    ofOther (.mk w) = ofWords fun s => w.word (Sum.inr s) := rfl

/-- The diagram of a chord word may be read with any names of the chords. -/
theorem ofOther_diagram [Fintype α] (w : ChordWord (Skeleton.strands m) α)
    (h : Fintype.card α = n) : ofOther (w.diagram h) = ofWords fun s => w.word (Sum.inr s) :=
  ofWords_map (Equiv.injective _) _

theorem degree_ofOther (D : Canon.FiniteType.ChordDiagram (Skeleton.strands m) n) :
    (ofOther D).degree = n := by
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  exact (degree_ofWords (count_strandWord w)).trans (Fintype.card_fin n)

theorem ofOther_injective : Function.Injective (ofOther (m := m) (n := n)) := by
  intro D D' h
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  obtain ⟨w', rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D'
  obtain ⟨e, he⟩ := exists_equiv_of_ofWords_eq (count_strandWord w) (count_strandWord w') h
  refine Canon.FiniteType.ChordDiagram.mk_eq_mk.2 ⟨e, ?_⟩
  rintro (c | c)
  · exact c.elim0
  · exact he c

theorem exists_ofOther_eq (D : Diagram (Fin m)) (hD : D.degree = n) :
    ∃ D' : Canon.FiniteType.ChordDiagram (Skeleton.strands m) n, ofOther D' = D := by
  obtain ⟨w, hw, rfl⟩ := exists_ofWords_eq D hD
  exact ⟨.mk ⟨Sum.elim (fun c => c.elim0) w, fun a => (sum_strands _).trans (hw a)⟩, rfl⟩

section FourTerm

variable {L : Fin m → List (ℕ × α)}

omit [DecidableEq α] in
theorem increasing_update (hL : Increasing L) {c : Fin m} {j k : ℕ} (hj : j ≤ (L c).length)
    (h1 : ∀ i (hi : i < (L c).length), i < j → (L c)[i].1 < k)
    (h2 : ∀ i (hi : i < (L c).length), j ≤ i → k < (L c)[i].1) (a : α) :
    Increasing (Function.update L c ((L c).insertIdx j (k, a))) := by
  intro s
  by_cases hs : s = c
  · subst hs
    rw [Function.update_self, List.pairwise_map, List.pairwise_iff_getElem]
    have hs := (List.pairwise_iff_getElem.1 (List.pairwise_map.1 (hL s)))
    intro i i' hi hi' hii
    rw [List.length_insertIdx_of_le_length hj] at hi hi'
    rw [List.getElem_insertIdx, List.getElem_insertIdx]
    split_ifs <;> first
      | omega
      | exact hs _ _ _ _ (by omega)
      | exact h1 _ _ (by omega)
      | exact h2 _ _ (by omega)
  · rw [Function.update_of_ne hs]
    exact hL s

theorem marks_update {c : Fin m} {j : ℕ} (hj : j ≤ (L c).length) (k : ℕ) (a : α) :
    marks (Function.update L c ((L c).insertIdx j (k, a))) = insert ((c, k), a) (marks L) := by
  ext ⟨⟨s, h⟩, b⟩
  rw [Finset.mem_insert, mem_marks, mem_marks]
  by_cases hs : s = c
  · subst hs
    simp only [Function.update_self, List.mem_insertIdx hj, Prod.mk.injEq, true_and]
  · simp only [Function.update_of_ne hs, Prod.mk.injEq, hs, false_and, false_or]

variable (T : FourTermData (Skeleton.strands m) n) {L : Fin m → List (ℕ × Fin n)}

theorem eq_of_mem_movingChord (hL : Increasing L)
    (hT : ∀ s, (L s).map Prod.snd = T.word (Sum.inr s)) {x y : Fin m × ℕ}
    (hx : (x, T.movingChord) ∈ marks L) (hy : (y, T.movingChord) ∈ marks L) : y = x := by
  have h : ((marks L).filter fun q => q.2 = T.movingChord).card = 1 := by
    rw [card_filter_marks hL]
    simp only [hT]
    rw [← sum_strands fun c => (T.word c).count T.movingChord, T.count_eq, if_pos rfl]
  exact congrArg Prod.fst (Finset.card_le_one.1 h.le _ (Finset.mem_filter.2 ⟨hy, rfl⟩) _
    (Finset.mem_filter.2 ⟨hx, rfl⟩))

/-- The diagram with the travelling end at a place, read with heights. -/
theorem ofOther_insertWord (hL : Increasing L)
    (hT : ∀ s, (L s).map Prod.snd = T.word (Sum.inr s)) {x : Fin m × ℕ}
    (hx : (x, T.movingChord) ∈ marks L) {c : Fin m} {j k : ℕ}
    (hj : j ≤ (T.word (Sum.inr c)).length)
    (h1 : ∀ i (hi : i < (L c).length), i < j → (L c)[i].1 < k)
    (h2 : ∀ i (hi : i < (L c).length), j ≤ i → k < (L c)[i].1) :
    ofOther (.mk (T.insertWord (Sum.inr c) j hj)) =
      ofRaw (insert s(x, (c, k)) (joined (marks L))) := by
  have hj' : j ≤ (L c).length := by rwa [← hT c, List.length_map] at hj
  have hw : ∀ s, (T.insertWord (Sum.inr c) j hj).word (Sum.inr s) =
      ((Function.update L c ((L c).insertIdx j (k, T.movingChord))) s).map Prod.snd := by
    intro s
    by_cases hs : s = c
    · subst hs
      simp [FourTermData.insertWord, ← hT, List.map_insertIdx]
    · simp [FourTermData.insertWord, ← hT, hs]
  have hne : x ≠ (c, k) := by
    rintro rfl
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (mem_marks.1 hx)
    rcases lt_or_ge i j with hij | hij
    · exact absurd (h1 i hi hij) (by rw [h]; exact lt_irrefl _)
    · exact absurd (h2 i hi hij) (by rw [h]; exact lt_irrefl _)
  rw [ofOther_mk, ← joined_insert hx (fun y hy => eq_of_mem_movingChord T hL hT hx hy) hne,
    ← marks_update hj' k T.movingChord,
    ofRaw_joined_marks (increasing_update hL hj' h1 h2 T.movingChord) fun a => ?_]
  · simp only [hw]
  · simp only [← hw]
    exact (count_strandWord _ a).le

/-- The two diagrams with the travelling end just after and just before an end of the fixed chord,
read with even heights. -/
theorem ofOther_insert_fixedEnd (hL : Increasing L)
    (hT : ∀ s, (L s).map Prod.snd = T.word (Sum.inr s)) {x : Fin m × ℕ}
    (hx : (x, T.movingChord) ∈ marks L)
    (heven : ∀ {y a}, (y, a) ∈ marks L → y.2 % 2 = 0)
    (hfix : ∀ {y}, (y, T.fixedChord) ∈ marks L → y.2 ≠ 0)
    {p : Σ c, Fin (T.word c).length} (hp : p ∈ T.fixedEnds) :
    ∃ P : Fin m × ℕ, p.1 = Sum.inr P.1 ∧ (L P.1)[p.2.1]? = some (P.2, T.fixedChord) ∧
      ofOther (T.insertAfter p) = ofRaw (insert s(x, (P.1, P.2 + 1)) (joined (marks L))) ∧
      ofOther (T.insertBefore p) = ofRaw (insert s(x, (P.1, P.2 - 1)) (joined (marks L))) := by
  obtain ⟨c | c, i⟩ := p
  · exact c.elim0
  have hi : i.1 < (L c).length :=
    i.2.trans_eq ((congrArg List.length (hT c)).symm.trans (List.length_map _))
  have hfx : (T.word (Sum.inr c)).get i = T.fixedChord := (Finset.mem_filter.1 hp).2
  have h0 : (L c)[i.1].2 = T.fixedChord := by
    rw [← hfx, List.get_eq_getElem]
    simp only [← hT c, List.getElem_map]
  have hmem : ∀ j (hj : j < (L c).length), (((c, (L c)[j].1) : Fin m × ℕ), (L c)[j].2) ∈ marks L :=
    fun j hj => mem_marks.2 (List.getElem_mem hj)
  have hlt : ∀ j k (hj : j < (L c).length) (hk : k < (L c).length), j < k →
      (L c)[j].1 < (L c)[k].1 :=
    List.pairwise_iff_getElem.1 (List.pairwise_map.1 (hL c))
  have hi0 : (L c)[i.1].1 ≠ 0 := hfix (y := (c, (L c)[i.1].1)) (h0 ▸ hmem i hi)
  have hi2 : (L c)[i.1].1 % 2 = 0 := heven (hmem i hi)
  refine ⟨(c, (L c)[i.1].1), rfl, ?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hi, ← h0]
  · refine ofOther_insertWord T hL hT hx _ (fun j hj hji => ?_) fun j hj hij => ?_
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hji with h | rfl
      · exact (hlt j i hj hi h).trans (Nat.lt_succ_self _)
      · exact Nat.lt_succ_self _
    · have h1 := hlt i j hi hj hij
      have h2 : (L c)[j].1 % 2 = 0 := heven (hmem j hj)
      simp only
      omega
  · refine ofOther_insertWord T hL hT hx _ (fun j hj hji => ?_) fun j hj hij => ?_
    · have h1 := hlt j i hj hi hji
      have h2 : (L c)[j].1 % 2 = 0 := heven (hmem j hj)
      simp only
      omega
    · rcases Nat.lt_or_eq_of_le hij with h | rfl
      · have h1 := hlt i j hi hj h
        simp only
        omega
      · simp only
        omega

/-- A sum over the two ends of the fixed chord of four-term data, read with even heights. -/
theorem exists_sum_fixedEnds (hL : Increasing L)
    (hT : ∀ s, (L s).map Prod.snd = T.word (Sum.inr s)) {x : Fin m × ℕ}
    (hx : (x, T.movingChord) ∈ marks L)
    (heven : ∀ {y a}, (y, a) ∈ marks L → y.2 % 2 = 0)
    (hfix : ∀ {y}, (y, T.fixedChord) ∈ marks L → y.2 ≠ 0)
    {M : Type*} [AddCommGroup M] (f : Diagram (Fin m) → M) :
    ∃ P Q : Fin m × ℕ, P ≠ Q ∧ (P, T.fixedChord) ∈ marks L ∧ (Q, T.fixedChord) ∈ marks L ∧
      ∑ p ∈ T.fixedEnds, (f (ofOther (T.insertAfter p)) - f (ofOther (T.insertBefore p))) =
        f (rawFourTerm (joined (marks L)) P Q x 1) + f (rawFourTerm (joined (marks L)) P Q x 3) -
          (f (rawFourTerm (joined (marks L)) P Q x 0) +
            f (rawFourTerm (joined (marks L)) P Q x 2)) := by
  obtain ⟨p, q, hpq, hends⟩ := Finset.card_eq_two.1 T.card_fixedEnds
  obtain ⟨P, hP, hPL, hPa, hPb⟩ := ofOther_insert_fixedEnd T hL hT hx heven hfix
    (p := p) (by simp [hends])
  obtain ⟨Q, hQ, hQL, hQa, hQb⟩ := ofOther_insert_fixedEnd T hL hT hx heven hfix
    (p := q) (by simp [hends])
  refine ⟨P, Q, ?_, mem_marks.2 (List.mem_of_getElem? hPL), mem_marks.2 (List.mem_of_getElem? hQL),
    ?_⟩
  · rintro rfl
    obtain ⟨c, i⟩ := p
    obtain ⟨d, j⟩ := q
    simp only at hP hQ hPL hQL
    subst hP hQ
    refine hpq (congrArg _ (Fin.ext ?_))
    by_contra hij
    obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.1 hPL
    obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.1 hQL
    have hlt := List.pairwise_iff_getElem.1 (List.pairwise_map.1 (hL P.1))
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd (hlt _ _ hi hj h) (by rw [ei, ej]; exact lt_irrefl _)
    · exact absurd (hlt _ _ hj hi h) (by rw [ei, ej]; exact lt_irrefl _)
  · rw [hends, Finset.sum_pair hpq, hPa, hPb, hQa, hQb, sub_add_sub_comm]
    rfl

/-- Heights for the letters of four-term data: those of the moving chord are divisible by four,
the others are not. -/
def fourTermHeights (s : Fin m) : List (ℕ × Fin n) :=
  (places (fun s => T.word (Sum.inr s)) s).map fun p =>
    (if p.2 = T.movingChord then 4 * p.1 else 4 * p.1 + 2, p.2)

theorem mem_fourTermHeights {s : Fin m} {h : ℕ} {a : Fin n} (hm : (h, a) ∈ fourTermHeights T s) :
    h % 4 = if a = T.movingChord then 0 else 2 := by
  obtain ⟨⟨i, b⟩, -, hp⟩ := List.mem_map.1 hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  simp only
  split_ifs <;> omega

theorem map_snd_fourTermHeights (s : Fin m) :
    (fourTermHeights T s).map Prod.snd = T.word (Sum.inr s) := by
  rw [fourTermHeights, List.map_map]
  exact map_snd_places _ s

theorem increasing_fourTermHeights : Increasing (fourTermHeights T) := by
  intro s
  rw [fourTermHeights, List.map_map, List.pairwise_map]
  refine (List.pairwise_map.1 (increasing_places (fun s => T.word (Sum.inr s)) s)).imp ?_
  intro p q hpq
  simp only [Function.comp_apply]
  split_ifs <;> omega

/-- The classes of the diagrams of the proofs satisfy the four-term relations of the proofs in the
algebra of chord diagrams. -/
theorem satisfiesFourTerm_ofOther (R : Type*) [CommRing R] :
    SatisfiesFourTerm fun D => ChordAlgebra.of R (Fin m) (ofOther (n := n) D) := by
  intro T
  have hL := increasing_fourTermHeights T
  have hT := map_snd_fourTermHeights T
  have hcount : ∀ a, ∑ s, ((fourTermHeights T s).map Prod.snd).count a =
      if a = T.movingChord then 1 else 2 := fun a => by
    simp only [hT]
    rw [← sum_strands fun c => (T.word c).count a, T.count_eq]
  have hmod : ∀ {y a}, (y, a) ∈ marks (fourTermHeights T) →
      y.2 % 4 = if a = T.movingChord then 0 else 2 := fun h =>
    mem_fourTermHeights T (mem_marks.1 h)
  obtain ⟨⟨x, a⟩, hx⟩ :
      ((marks (fourTermHeights T)).filter fun q => q.2 = T.movingChord).Nonempty := by
    rw [← Finset.card_pos, card_filter_marks hL, hcount, if_pos rfl]
    exact Nat.one_pos
  obtain ⟨hx, rfl⟩ := Finset.mem_filter.1 hx
  obtain ⟨P, Q, hPQ, hP, hQ, key⟩ := exists_sum_fixedEnds T hL hT hx
    (fun h => by have := hmod h; split_ifs at this <;> omega)
    (fun h => by
      have := hmod h
      rw [if_neg T.fixedChord_ne_movingChord] at this
      omega) (ChordAlgebra.of R (Fin m))
  have hv : IsPaired (marks (fourTermHeights T)) := isPaired_marks hL fun a => by
    rw [hcount]
    split_ifs <;> omega
  refine key.trans (sub_eq_zero.2 (ChordAlgebra.of_isFourTermQuad R
    ⟨_, P, Q, x, hv.isValid, fun z hz => ?_, mk_mem_joined.2 ⟨hPQ, _, hP, hQ⟩, ?_, rfl⟩).symm)
  · obtain ⟨c, hc, y, rfl⟩ := Raw.mem_points.1 hz
    obtain ⟨hzy, a, ha, hy⟩ := mk_mem_joined.1 hc
    have h := hmod ha
    rwa [if_neg] at h
    rintro rfl
    exact hzy (eq_of_mem_movingChord T hL hT hy ha)
  · simpa using hmod hx

/-- A function on diagrams that satisfies the four-term relations of the proofs respects the
four-term relations among diagrams on strands. -/
theorem eq_of_isFourTermQuad {M : Type*} [AddCommGroup M] (f : Diagram (Fin m) → M)
    (hf : ∀ n, SatisfiesFourTerm fun D => f (ofOther (n := n) D)) {q : Fin 4 → Diagram (Fin m)}
    (hq : IsFourTermQuad q) : f (q 0) + f (q 2) = f (q 1) + f (q 3) := by
  obtain ⟨S, P, Q, x, hS, hmod, hPQ, hx, rfl⟩ := hq
  let e : Option {c // c ∈ S} ≃ Fin (S.card + 1) := Fintype.equivFinOfCardEq (by simp)
  have he : Function.Injective fun c => e (some c) := e.injective.comp (Option.some_injective _)
  set E := (chordMarks S).image (Prod.map id fun c => e (some c)) with hE
  have hmem : ∀ {y a}, (y, a) ∈ E ↔ ∃ c, y ∈ c.1 ∧ e (some c) = a := by
    intro y a
    rw [hE, mem_rename]
    simp only [mem_chordMarks]
  have hnone : ∀ y, (y, e none) ∉ E := fun y hy => by
    obtain ⟨c, -, hc⟩ := hmem.1 hy
    exact Option.some_ne_none c (e.injective hc)
  have hxS : ∀ c : {c // c ∈ S}, x ∉ c.1 := fun c hc => by
    have := hmod x (Raw.mem_points.2 ⟨c.1, c.2, hc⟩)
    omega
  obtain ⟨L, hL, hm⟩ := exists_marks_eq (E := insert (x, e none) E) <| by
    intro y a b ha hb
    rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
    · exact (Prod.mk.inj ha).2.trans (Prod.mk.inj hb).2.symm
    · obtain ⟨c, hc, -⟩ := hmem.1 hb
      exact absurd ((Prod.mk.inj ha).1 ▸ hc) (hxS c)
    · obtain ⟨c, hc, -⟩ := hmem.1 ha
      exact absurd ((Prod.mk.inj hb).1 ▸ hc) (hxS c)
    · obtain ⟨c, hc, rfl⟩ := hmem.1 ha
      obtain ⟨d, hd, rfl⟩ := hmem.1 hb
      rw [chordMarks_letter_eq hS (mem_chordMarks.2 hc) (mem_chordMarks.2 hd)]
  have hcount : ∀ a, ∑ s, ((L s).map Prod.snd).count a = if a = e none then 1 else 2 := by
    intro a
    rw [← card_filter_marks hL, hm, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · rw [Finset.filter_false_of_mem fun q hq hqa => hnone q.1 (h2 ▸ hqa ▸ hq)]
      rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · obtain ⟨_ | c, rfl⟩ := e.surjective a
      · exact absurd rfl h1
      · exact (card_filter_rename he c).trans (card_filter_chordMarks hS c)
  let T : FourTermData (Skeleton.strands m) (S.card + 1) :=
    { word := Sum.elim (fun c => c.elim0) fun s => (L s).map Prod.snd
      fixedChord := e (some ⟨s(P, Q), hPQ⟩)
      movingChord := e none
      fixedChord_ne_movingChord := e.injective.ne (Option.some_ne_none _)
      count_eq := fun a => (sum_strands _).trans (hcount a) }
  have hT : joined (marks L) = S := by
    rw [hm, joined_insert_new hnone, hE, joined_rename he, joined_chordMarks hS]
  have hcase : ∀ {y a}, (y, a) ∈ marks L → (y = x ∧ a = e none) ∨
      ∃ c : {c // c ∈ S}, y ∈ c.1 ∧ e (some c) = a := by
    intro y a h
    rw [hm, Finset.mem_insert, hmem, Prod.mk.injEq] at h
    exact h
  have heven : ∀ {y a}, (y, a) ∈ marks L → y.2 % 2 = 0 := by
    intro y a h
    rcases hcase h with ⟨rfl, -⟩ | ⟨c, hc, -⟩
    · omega
    · have := hmod y (Raw.mem_points.2 ⟨c.1, c.2, hc⟩)
      omega
  have hfix : ∀ {y}, (y, T.fixedChord) ∈ marks L → y ∈ s(P, Q) := by
    intro y h
    rcases hcase h with ⟨-, h⟩ | ⟨c, hc, h⟩
    · exact absurd h T.fixedChord_ne_movingChord
    · rwa [Option.some_injective _ (e.injective h)] at hc
  have hfix0 : ∀ {y}, (y, T.fixedChord) ∈ marks L → y.2 ≠ 0 := by
    intro y h
    have := hmod y (Raw.mem_points.2 ⟨_, hPQ, hfix h⟩)
    omega
  obtain ⟨P', Q', hne, hP', hQ', key⟩ := exists_sum_fixedEnds T hL (fun _ => rfl) (x := x)
    (by rw [hm]; exact Finset.mem_insert_self _ _) heven hfix0 f
  rw [show ∑ p ∈ T.fixedEnds, (f (ofOther (T.insertAfter p)) - f (ofOther (T.insertBefore p))) = 0
    from hf _ T, hT] at key
  have key' := (sub_eq_zero.1 key.symm).symm
  have hPQ' : s(P, Q) = s(P', Q') := (Sym2.mem_and_mem_iff hne).1 ⟨hfix hP', hfix hQ'⟩
  rcases Sym2.eq_iff.1 hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key'
  · exact (add_comm _ _).trans (key'.trans (add_comm _ _))

end FourTerm

end Published2.Links.StrandWords

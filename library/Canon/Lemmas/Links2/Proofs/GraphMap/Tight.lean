/-
The immersed fat maps of the proofs and the official tight maps of graphs.
-/
import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.UnmarkedRepresents
import Canon.Published2.GraphMap.Tight

/-!
# The immersed fat maps of the proofs and the official tight maps of graphs

A fat map of the proofs may turn back inside an edge if it thereby goes round a puncture, that is,
round a marked vertex of the target.  If the marked vertices are blown up into circles, it is
immersed in the sense of the proofs exactly if the map of the blown up graphs is tight.  Without
marked vertices it is immersed exactly if it is tight itself.

## Main statements

* `Published2.Links.FatGraphMap.isTight_blowUp_iff`: immersed maps, in general.
* `Published2.Links.FatGraphMap.isTight_iff_isImmersed`: immersed maps, without marked vertices.
-/

open Surface.FatGraph Surface.FatGraph.FatMap

namespace Published2.Links.FatGraphMap

variable {G H : Surface.FatGraph} (g : Surface.FatGraph.FatMap G H) {x y m : g.Strands}

/-- A path round a circle of the blown up graph is empty only if it has no steps. -/
theorem circleArc_eq_nil_iff {h : H.Dart} (hm : h ∈ H.marked) {k : ℕ} :
    H.circleArc k h = [] ↔ k = 0 := by
  cases k with
  | zero => exact iff_of_true rfl rfl
  | succ k => simp [circleArc, hm]

/-- A path round a circle of the blown up graph runs in the positive direction. -/
theorem exists_of_mem_circleArc {k : ℕ} {h : H.Dart} {a : H.blowUp.Dart}
    (ha : a ∈ H.circleArc k h) : ∃ d, a = .inr (d, true) := by
  induction k generalizing h with
  | zero => simp [circleArc] at ha
  | succ k ih =>
    unfold circleArc at ha
    split_ifs at ha with hm
    · rcases List.mem_cons.1 ha with rfl | ha
      exacts [⟨_, rfl⟩, ih ha]
    · simp at ha

/-- A junction runs round a circle in one direction. -/
theorem exists_direction (x y : g.Strands) :
    ∃ b, ∀ a ∈ g.junction x y, ∃ d, a = .inr (d, b) := by
  have h : ∀ x y, ∀ a ∈ g.forwardArc x y, ∃ d, a = .inr (d, true) := fun x y a ha =>
    exists_of_mem_circleArc (g.forwardArc_eq x y ▸ ha)
  unfold junction
  split_ifs
  · exact ⟨true, by simp⟩
  · exact ⟨true, h x y⟩
  · refine ⟨false, fun a ha => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d, rfl⟩ := h y x c (List.mem_reverse.1 hc)
    exact ⟨d, rfl⟩

/-- A path round a circle in one direction does not turn back. -/
theorem isReduced_of_direction {l : List H.blowUp.Dart} {b : Bool}
    (h : ∀ a ∈ l, ∃ d, a = .inr (d, b)) : H.blowUp.IsReduced l := by
  refine (List.pairwise_of_forall_mem_list fun a ha c hc => ?_).isChain
  obtain ⟨d, rfl⟩ := h a ha
  obtain ⟨e, rfl⟩ := h c hc
  intro he
  have := congrArg Prod.snd (Sum.inr_injective he)
  simp at this

/-- Two strands of one vertex that run over one dart, seen from a marked strand in front of them:
nothing lies between them exactly if they are pinched. -/
theorem junction_eq_nil_iff_of_cycBtw (hxy : x.SameVertex y) (hx : ¬ x.IsMarked)
    (hx' : x.over ∈ H.marked) (hm : m.IsMarked) (h : CycBtw g.lt m x y) :
    g.junction x y = [] ↔ g.Pinched x y ∨ g.Pinched y x := by
  have hlt : g.junction x y = [] ↔ g.lt x y := by
    rw [g.junction_eq_forwardArc hxy hx hm h, g.forwardArc_eq, circleArc_eq_nil_iff hx']
    refine ⟨fun h0 => by_contra fun hn => ?_, g.arcLen_of_lt⟩
    rw [g.arcLen_of_not_lt hn] at h0
    exact (steps_pos (g.sameVertex_over hxy)).ne' h0
  rw [hlt]
  refine ⟨fun h' => .inl ⟨hxy, h', fun u hu h₁ h₂ => ?_⟩, ?_⟩
  · exact g.isFree_of_cycBtw hxy hx hm h u hu (cycBtw_of_lt_of_lt h₁ h₂)
  · rintro (h' | h')
    · exact h'.2.1
    · have hu := lt_lt_of_cycBtw h'.2.1 (g.cycBtw_rotate (g.cycBtw_rotate h))
      exact (h'.2.2 m hm hu.1 hu.2).elim

/-- **Pinched strands**: two strands that start at one unmarked vertex and run over one dart of the
target are joined without going round a puncture exactly if they are pinched. -/
theorem junction_eq_nil_iff (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) (hne : x ≠ y)
    (ho : x.over = y.over) : g.junction x y = [] ↔ g.Pinched x y ∨ g.Pinched y x := by
  have hyx := strandSameVertex_symm hxy
  by_cases hx' : x.over ∈ H.marked
  · obtain ⟨m, hm, hmx⟩ := g.exists_isMarked_over hx'
    have hy : ¬ y.IsMarked := fun h => hx ((g.isMarked_iff_of_sameVertex hxy).2 h)
    rcases g.cycBtw_or_cycBtw_of_isMarked hxy hx hne hm hmx with h | h
    · exact junction_eq_nil_iff_of_cycBtw g hxy hx hx' hm h
    · rw [← g.revWalk_junction hyx hy, or_comm,
        ← junction_eq_nil_iff_of_cycBtw g hyx hy (ho ▸ hx') hm h]
      simp [revWalk]
  · refine iff_of_true (g.junction_of_notMem hxy hx') ?_
    have h : ∀ {s t u : g.Strands}, s.over = x.over → u.IsMarked → g.lt s u → ¬ g.lt u t :=
      fun hs hu hsu _ => hx' (hs ▸ g.lt_over _ _ hsu ▸ g.over_mem_marked hu)
    rcases g.lt_total x y ho hne with h' | h'
    · exact .inl ⟨hxy, h', fun _ => h rfl⟩
    · exact .inr ⟨hyx, h', fun _ => h ho.symm⟩

/-- The strand that arrives where a strand inside an edge starts, read backwards, runs over the
reverse of the dart before. -/
theorem over_strandCross {d : G.Dart} {k : ℕ} (h : k + 1 < (g.word d).length) :
    Surface.FatGraph.Strand.over (g.strandCross ⟨d, ⟨k + 1, h⟩⟩ k.succ_ne_zero) =
      H.τ ((g.word d)[k]) := by
  have hl := g.length_word_reverse d
  simp only [Surface.FatGraph.Strand.over, strandCross, Fin.getElem_fin, g.word_τ, revWalk,
    List.getElem_map, List.getElem_reverse]
  congr 2
  omega

/-- The blown up map turns back at an interior point of an edge exactly if the two strands that
start there are pinched. -/
theorem junctionAt_eq_nil_and_iff {d : G.Dart} {k : ℕ} (h : k + 1 < (g.word d).length) :
    g.junctionAt d (k + 1) = [] ∧ (g.word d)[k + 1] = H.τ ((g.word d)[k]) ↔
      g.Pinched (g.strandCross ⟨d, ⟨k + 1, h⟩⟩ k.succ_ne_zero) ⟨d, ⟨k + 1, h⟩⟩ ∨
        g.Pinched ⟨d, ⟨k + 1, h⟩⟩ (g.strandCross ⟨d, ⟨k + 1, h⟩⟩ k.succ_ne_zero) := by
  have hs := g.sameVertex_strandCross (s := ⟨d, ⟨k + 1, h⟩⟩) k.succ_ne_zero
  have hne : g.strandCross ⟨d, ⟨k + 1, h⟩⟩ k.succ_ne_zero ≠ ⟨d, ⟨k + 1, h⟩⟩ :=
    fun e => G.τ_ne d (congrArg Sigma.fst e)
  have hm : ¬ (g.strandCross ⟨d, ⟨k + 1, h⟩⟩ k.succ_ne_zero).IsMarked := by
    refine g.not_isMarked_of_ne_zero ?_
    simp only [strandCross]
    omega
  rw [g.junctionAt_of_pos k.succ_pos h]
  refine ⟨fun h' => (junction_eq_nil_iff g hs hm hne ?_).1 h'.1, fun h' => ?_⟩
  · exact (over_strandCross g h).trans h'.2.symm
  · have ho : (g.strandCross ⟨d, ⟨k + 1, h⟩⟩ k.succ_ne_zero).over =
        Surface.FatGraph.Strand.over (word := g.word) ⟨d, ⟨k + 1, h⟩⟩ :=
      h'.elim (fun h' => g.lt_over _ _ h'.2.1) fun h' => (g.lt_over _ _ h'.2.1).symm
    exact ⟨(junction_eq_nil_iff g hs hm hne ho).2 h', ho.symm.trans (over_strandCross g h)⟩

/-! ### The edges of the blown up graph -/

/-- A path round a circle can be put before a path that starts with a dart of the old graph. -/
theorem isReduced_append_iff_right {l l' : List H.blowUp.Dart} {b : Bool}
    (h : ∀ a ∈ l, ∃ d, a = .inr (d, b)) (h' : ∀ a ∈ l'.head?, ∃ c, a = .inl c) :
    H.blowUp.IsReduced (l ++ l') ↔ H.blowUp.IsReduced l' := by
  refine ⟨fun hl => hl.right_of_append, fun hl => (isReduced_of_direction h).append hl ?_⟩
  intro a ha c hc
  obtain ⟨d, rfl⟩ := h a (List.mem_of_getLast? ha)
  obtain ⟨e, rfl⟩ := h' c hc
  exact Sum.inl_ne_inr

/-- A path round a circle can be put after a path that ends with a dart of the old graph. -/
theorem isReduced_append_iff_left {l l' : List H.blowUp.Dart} {b : Bool}
    (h : ∀ a ∈ l', ∃ d, a = .inr (d, b)) (h' : ∀ a ∈ l.getLast?, ∃ c, a = .inl c) :
    H.blowUp.IsReduced (l ++ l') ↔ H.blowUp.IsReduced l := by
  refine ⟨fun hl => hl.left_of_append, fun hl => hl.append (isReduced_of_direction h) ?_⟩
  intro a ha c hc
  obtain ⟨d, rfl⟩ := h c (List.mem_of_head? hc)
  obtain ⟨e, rfl⟩ := h' a ha
  exact Sum.inr_ne_inl

/-- The image of the first strands of a dart ends with the dart under the last of them. -/
theorem getLast?_innerWord {d : G.Dart} {k : ℕ} (h : k < (g.word d).length) :
    (g.innerWord d (k + 1)).getLast? = some (.inl (g.word d)[k]) := by
  rw [g.innerWord_succ h, ← List.append_assoc]
  exact List.getLast?_concat

/-- The image of the first strands of a dart starts with the dart under the first of them. -/
theorem head?_innerWord {d : G.Dart} {k : ℕ} (h : k < (g.word d).length) :
    (g.innerWord d (k + 1)).head? = some (.inl ((g.word d)[0]'(by omega))) := by
  induction k with
  | zero => rw [g.innerWord_succ h, junctionAt_zero]; rfl
  | succ k ih => rw [g.innerWord_succ h, List.head?_append, ih (by omega)]; rfl

/-- The blown up map turns back inside an edge exactly if two strands that start at one of its
interior points are pinched. -/
theorem isReduced_innerWord_iff {d : G.Dart} {k : ℕ} (h : k < (g.word d).length) :
    H.blowUp.IsReduced (g.innerWord d (k + 1)) ↔ ∀ i (hi : i < k),
      ¬ (g.junctionAt d (i + 1) = [] ∧ (g.word d)[i + 1] = H.τ ((g.word d)[i])) := by
  induction k with
  | zero =>
    rw [g.innerWord_succ h, junctionAt_zero]
    exact iff_of_true (.singleton _) fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    have hk : k < (g.word d).length := by omega
    have hlast := getLast?_innerWord g hk
    obtain ⟨b, hb⟩ := exists_direction g
      (g.strandCross ⟨d, ⟨k + 1, h⟩⟩ k.succ_ne_zero) ⟨d, ⟨k + 1, h⟩⟩
    rw [← g.junctionAt_of_pos k.succ_pos h] at hb
    rw [Nat.forall_lt_succ_right', ← ih hk, g.innerWord_succ h, ← List.append_assoc]
    have hA : H.blowUp.IsReduced (g.innerWord d (k + 1) ++ g.junctionAt d (k + 1)) ↔
        H.blowUp.IsReduced (g.innerWord d (k + 1)) :=
      isReduced_append_iff_left hb fun a ha =>
        ⟨_, (Option.some_injective _ (hlast.symm.trans ha)).symm⟩
    refine List.isChain_append.trans (and_congr hA ?_)
    refine (and_iff_right (List.IsChain.singleton _)).trans ?_
    rcases eq_or_ne (g.junctionAt d (k + 1)) [] with hJ | hJ
    · rw [hJ, List.append_nil, hlast]
      refine ⟨fun h' he => h' _ rfl _ rfl (congrArg Sum.inl he.2), fun h' a ha c hc he => ?_⟩
      obtain rfl := Option.some_injective _ ha
      obtain rfl := Option.some_injective _ hc
      exact h' ⟨rfl, Sum.inl_injective he⟩
    · refine iff_of_true (fun a ha c hc => ?_) fun h' => hJ h'.1
      obtain rfl := Option.some_injective _ hc
      rw [List.getLast?_append_of_ne_nil _ hJ] at ha
      obtain ⟨d, rfl⟩ := hb a (List.mem_of_getLast? ha)
      exact Sum.inl_ne_inr

/-- The blown up map turns back on the image of a dart exactly if two strands that start at one of
its interior points are pinched. -/
theorem isReduced_edgeWord_iff (d : G.Dart) :
    H.blowUp.IsReduced (g.edgeWord d) ↔ ∀ i (hi : i + 1 < (g.word d).length),
      ¬ (g.junctionAt d (i + 1) = [] ∧ (g.word d)[i + 1] = H.τ ((g.word d)[i])) := by
  obtain ⟨k, hk⟩ : ∃ k, (g.word d).length = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil (g.word_ne_nil d)).ne'
  obtain ⟨b, hb⟩ := exists_direction g (g.first (rep G d)) (g.first d)
  obtain ⟨b', hb'⟩ := exists_direction g (g.first (G.τ d)) (g.first (rep G (G.τ d)))
  have hhead := head?_innerWord g (d := d) (k := k) (by omega)
  have hlast := getLast?_innerWord g (d := d) (k := k) (by omega)
  have he := g.edgeWord_eq d
  rw [hk] at he
  rw [he, List.append_assoc, isReduced_append_iff_right hb, isReduced_append_iff_left hb',
    isReduced_innerWord_iff g (by omega)]
  · exact forall_congr' fun i => ⟨fun h hi => h (by omega), fun h hi => h (by omega)⟩
  · exact fun a ha => ⟨_, (Option.some_injective _ (hlast.symm.trans ha)).symm⟩
  · intro a ha
    rw [List.head?_append, hhead] at ha
    exact ⟨_, (Option.some_injective _ ha).symm⟩

/-- A fat map of the proofs is immersed exactly if the map of the blown up graphs turns back on no
image of an old dart. -/
theorem forall_isReduced_edgeWord_iff :
    (∀ d, H.blowUp.IsReduced (g.edgeWord d)) ↔ g.IsImmersed := by
  simp only [isReduced_edgeWord_iff, junctionAt_eq_nil_and_iff]
  constructor
  · rintro h ⟨d, ⟨i, hi⟩⟩ t hs hp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    refine h d i hi (.inr ?_)
    convert hp
    rcases hp.1 with h' | ⟨-, h' | h'⟩
    · exact absurd h'.1 hs
    · exact absurd (h' ▸ hp.2.1) (g.lt_irrefl _)
    · have ht : i + 1 + (t.2 : ℕ) = (g.word d).length := h'.2
      refine (strand_ext h'.1 ?_).symm
      simp only [strandCross]
      omega
  · rintro h d i hi (h' | h')
    · refine h _ _ ?_ h'
      simp only [strandCross]
      omega
    · exact h _ _ i.succ_ne_zero h'

/-- **Immersed maps**: a fat map of the proofs is immersed exactly if the map of the blown up graphs
that it induces is tight. -/
theorem isTight_blowUp_iff {gb : Surface.FatGraph.WalkMap G.blowUp H.blowUp}
    (hgb : gb.word = g.blowUpWord) : (graphMap gb).IsTight ↔ g.IsImmersed := by
  rw [← forall_isReduced_edgeWord_iff]
  change (∀ e, H.blowUp.IsReduced (gb.word e)) ↔ _
  rw [hgb]
  refine ⟨fun h d => h (.inl d), fun h => ?_⟩
  have hc : ∀ x y : g.Strands, ∀ a ∈ g.forwardArc x y, ∃ d, a = .inr (d, true) :=
    fun x y a ha => exists_of_mem_circleArc (g.forwardArc_eq x y ▸ ha)
  rintro (d | ⟨d, _ | _⟩)
  · exact h d
  · refine isReduced_of_direction (b := false) fun a ha => ?_
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 ha
    obtain ⟨d, rfl⟩ := hc _ _ c (List.mem_reverse.1 hc')
    exact ⟨d, rfl⟩
  · exact isReduced_of_direction (hc _ _)

/-- **Immersed maps without marked vertices**: a fat map of the proofs into a graph without marked
vertices is immersed exactly if it is tight as a map of graphs. -/
theorem isTight_iff_isImmersed (hH : H.marked = ∅) :
    (graphMap g.toWalkMap).IsTight ↔ g.IsImmersed := by
  rw [← forall_isReduced_edgeWord_iff]
  refine forall_congr' fun d => ?_
  have hd : g.edgeWord d = (g.word d).map Sum.inl := g.blowUpWord_inl hH d
  rw [hd]
  refine Iff.trans (List.IsChain.iff fun a b => ?_) (List.isChain_map _).symm
  exact not_congr Sum.inl_injective.eq_iff.symm

end Published2.Links.FatGraphMap

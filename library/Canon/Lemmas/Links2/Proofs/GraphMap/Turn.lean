/-
The turns of the images of edges in the proofs and the official turns and efficient maps.
-/
import Canon.Lemmas.Links2.Graph.Turn
import Canon.Lemmas.Links2.Proofs.GraphMap.Tight
import Canon.Lemmas.Surface.FatGraph.Efficient.Legal

/-!
# Turns and efficient maps of graphs in the proofs

The proofs record a turn by a dart and a number: the number of steps of the rotation to the other
dart and, at a marked vertex, the way round the puncture.  Up to this way, the turns that a fat map
of the proofs takes are the official turns.  A fat map whose turns never degenerate is an efficient
map of graphs if there are no marked vertices; in general it is a map for which the blown up maps
of all powers are tight.

## Main statements

* `Published2.Links.FatGraphMap.takenTurns_graphMap`: the turns taken by a map, in general.
* `Published2.Links.FatGraphMap.mem_takenEnds_iff`: the turns taken, without marked vertices.
* `Published2.Links.FatGraphMap.isEfficient_iff_isLegal`: efficient maps, without marked vertices.
* `Published2.Links.FatGraphMap.isLegal_iff_isTight_blowUp`: efficient maps, in general.
-/

open Surface.FatGraph Surface.FatGraph.FatMap

namespace Published2.Links.FatGraphMap

variable {G H K : Surface.FatGraph}

section Turn

variable (g : Surface.FatGraph.FatMap G H) {x y : g.Strands}

/-- The number of darts passed from one strand to another leads to the dart under the latter. -/
theorem mateDart_arcLen (h : H.SameVertex x.over y.over) :
    H.mateDart (x.over, g.arcLen x y) = y.over := by
  rw [mateDart_of_le (g.arcLen_le_valence h), g.pow_arcLen h]

/-- The number for the way back round a puncture leads to the dart under the other strand, too. -/
theorem mateDart_sub_arcLen (h : H.SameVertex x.over y.over) :
    H.mateDart (x.over, if g.arcLen y x = 0 then 0 else H.keyBound x.over - g.arcLen y x) =
      y.over := by
  have hy := mateDart_arcLen g h.symm
  have hb : H.keyBound y.over = H.keyBound x.over := keyBound_eq_of_sameVertex h
  have h0 : ∀ d, H.mateDart (d, 0) = d := fun d => mateDart_of_le (Nat.zero_le _)
  split_ifs with hl
  · rw [hl, h0] at hy
    rw [h0, hy]
  by_cases hlt : g.arcLen y x < H.keyBound x.over
  · have hc : H.IsChordEnd (y.over, g.arcLen y x) := ⟨Nat.pos_of_ne_zero hl, hb ▸ hlt⟩
    have := congrArg Prod.fst (mate_mate hc)
    rwa [mate_fst, show H.mate (y.over, g.arcLen y x) =
      (x.over, H.keyBound x.over - g.arcLen y x) from Prod.ext hy (by rw [mate_snd, hb])] at this
  · have hv := g.arcLen_le_valence h.symm
    have hm : y.over ∉ H.marked := fun hm => by
      have := keyBound_of_mem hm
      omega
    have := keyBound_of_notMem hm
    rw [show g.arcLen y x = H.valence y.over by omega, mateDart_of_le le_rfl, σ_pow_valence] at hy
    rw [Nat.sub_eq_zero_of_le (not_lt.1 hlt), h0, hy]

/-- The number of a turn leads from the dart under the one strand to that under the other. -/
theorem mateDart_turnKey (h : H.SameVertex x.over y.over) :
    H.mateDart (x.over, g.turnKey x y) = y.over := by
  unfold turnKey
  split_ifs with h₁ h₂ h₃
  · exact (mateDart_of_le (Nat.zero_le _)).trans h₁.2
  · exact mateDart_arcLen g h
  · simpa [h₃] using mateDart_sub_arcLen g h
  · simpa [h₃] using mateDart_sub_arcLen g h

/-- The image of a turn: both darts go to the first darts of their images. -/
theorem mateDart_endImage (e : G.Dart × ℕ) :
    H.mateDart (g.endImage e) = (g.first (G.mateDart e)).over := by
  have h := g.sameVertex_over (g.first_sameVertex (sameVertex_mateDart e))
  unfold endImage imageKey
  dsimp only
  split_ifs with h₁ h₂ h₃
  · exact mateDart_arcLen g h
  · simpa [h₃] using mateDart_sub_arcLen g h
  · simpa [h₃] using mateDart_sub_arcLen g h
  · exact mateDart_turnKey g h

/-- The official derivative takes a dart to the dart under its first strand. -/
theorem derivative_graphMap (d : G.Dart) :
    (graphMap g.toWalkMap).derivative g.word_ne_nil d = (g.first d).over := by
  rw [g.over_first, g.base_eq]
  rfl

/-- The official turns of the image of a dart are formed by the darts under the two strands that
start at an interior point. -/
theorem mem_turns_iff {d : G.Dart} {t : Sym2 H.Dart} :
    t ∈ Graph.turns (graph H) (g.word d) ↔
      ∃ s : g.Strands, s.1 = d ∧ (s.2 : ℕ) ≠ 0 ∧ t = s(s.over, (g.nextStrand s).over) := by
  have hn : ∀ (s : g.Strands) (h : (s.2 : ℕ) ≠ 0), g.nextStrand s = g.strandCross s h :=
    fun s h => dif_neg h
  have key : ∀ {d} k (h : k + 1 < (g.word d).length),
      (g.nextStrand ⟨d, ⟨k + 1, h⟩⟩).over = H.τ ((g.word d)[k]) := fun k h => by
    rw [← over_strandCross g h, hn _ k.succ_ne_zero]
  constructor
  · rintro ⟨q, a, b, r, h, rfl⟩
    have hq : q.length + 1 < (g.word d).length := by simp [h]
    refine ⟨⟨d, ⟨q.length + 1, hq⟩⟩, rfl, q.length.succ_ne_zero, ?_⟩
    rw [key, Sym2.eq_swap]
    simp [Surface.FatGraph.Strand.over, h, graph]
  · rintro ⟨⟨d, ⟨k, hk⟩⟩, rfl, h0, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨(g.word d).take k, (g.word d)[k], (g.word d)[k + 1], (g.word d).drop (k + 2), ?_, ?_⟩
    · rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
    · rw [key, Sym2.eq_swap]
      rfl

end Turn

/-! ### The turns taken -/

section Taken

variable (g : Surface.FatGraph.FatMap G G)

/-- The dart of a chord end goes to the dart of its image. -/
theorem iterate_endImage_fst (k : ℕ) (e : G.Dart × ℕ) :
    (g.endImage^[k] e).1 = ((graphMap g.toWalkMap).derivative g.word_ne_nil)^[k] e.1 := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply,
      derivative_graphMap]; rfl

/-- The dart at the other end of a chord goes to that at the other end of its image. -/
theorem mateDart_iterate_endImage (k : ℕ) (e : G.Dart × ℕ) :
    G.mateDart (g.endImage^[k] e) =
      ((graphMap g.toWalkMap).derivative g.word_ne_nil)^[k] (G.mateDart e) := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply,
      derivative_graphMap, mateDart_endImage]

/-- The two darts of a turn inside the image of an edge. -/
theorem mateDart_turnEnd {s : g.Strands} (hs : (s.2 : ℕ) ≠ 0) :
    G.mateDart (g.turnEnd s) = (g.nextStrand s).over :=
  mateDart_turnKey g (g.sameVertex_over (g.nextStrand_spec hs).1)

/-- **The turns taken**: up to the way in which they go round a puncture, the turns that a fat map
of the proofs takes are the official ones. -/
theorem takenTurns_graphMap :
    (graphMap g.toWalkMap).takenTurns = (fun e => s(e.1, G.mateDart e)) '' g.takenEnds := by
  ext t
  rw [GraphMap.mem_takenTurns_iff _ g.word_ne_nil]
  have key : ∀ (s : g.Strands) (k : ℕ), (s.2 : ℕ) ≠ 0 →
      s((g.endImage^[k] (g.turnEnd s)).1, G.mateDart (g.endImage^[k] (g.turnEnd s))) =
        Sym2.map ((graphMap g.toWalkMap).derivative g.word_ne_nil)^[k]
          s(s.over, (g.nextStrand s).over) := fun s k hs => by
    rw [iterate_endImage_fst, mateDart_iterate_endImage, mateDart_turnEnd g hs]
    rfl
  constructor
  · rintro ⟨k, d, t', ht', rfl⟩
    obtain ⟨s, -, hs, rfl⟩ := (mem_turns_iff g).1 ht'
    exact ⟨_, ⟨s, hs, k, rfl⟩, key s k hs⟩
  · rintro ⟨_, ⟨s, hs, k, rfl⟩, rfl⟩
    exact ⟨k, s.1, _, (mem_turns_iff g).2 ⟨s, rfl, hs, rfl⟩, key s k hs⟩

/-- The map of graphs given by a fat map of the proofs is efficient exactly if the two darts of
every turn taken are different. -/
theorem isEfficient_iff_mateDart_ne :
    (graphMap g.toWalkMap).IsEfficient ↔ ∀ e ∈ g.takenEnds, G.mateDart e ≠ e.1 := by
  rw [GraphMap.isEfficient_iff_takenTurns, takenTurns_graphMap]
  exact Set.forall_mem_image.trans (forall₂_congr fun e _ => not_congr eq_comm)

/-- The other end of a taken turn is one as well. -/
theorem exists_mem_takenEnds {e : G.Dart × ℕ} (he : e ∈ g.takenEnds) :
    ∃ e' ∈ g.takenEnds, e'.1 = G.mateDart e ∧ G.mateDart e' = e.1 := by
  obtain ⟨s, hs, k, rfl⟩ := he
  obtain ⟨-, -, hs', -, h⟩ := g.nextStrand_spec hs
  refine ⟨_, ⟨g.nextStrand s, hs', k, rfl⟩, ?_, ?_⟩
  · rw [iterate_endImage_fst, mateDart_iterate_endImage, mateDart_turnEnd g hs]
    rfl
  · rw [iterate_endImage_fst, mateDart_iterate_endImage, mateDart_turnEnd g hs', h]
    rfl

/-! ### Without marked vertices -/

variable {g} in
/-- Without marked vertices the number of a taken turn is less than the valence. -/
theorem snd_lt_valence (hG : G.marked = ∅) {e : G.Dart × ℕ} (he : e ∈ g.takenEnds) :
    e.2 < G.valence e.1 := by
  have hm : ∀ d, d ∉ G.marked := by simp [hG]
  have key : ∀ x y : g.Strands, x.SameVertex y → g.turnKey x y < G.valence x.over := by
    intro x y h
    rw [g.turnKey_of_notMem (hm _)]
    split_ifs with ho
    exacts [valence_pos _, steps_lt_self (g.sameVertex_over h) ho]
  obtain ⟨s, hs, k, rfl⟩ := he
  cases k with
  | zero => exact key _ _ (g.nextStrand_spec hs).1
  | succ k =>
    rw [Function.iterate_succ_apply', endImage, g.imageKey_of_notMem (hm _)]
    exact key _ _ (g.first_sameVertex (sameVertex_mateDart _))

/-- **The turns taken, without marked vertices**: they are the official ones. -/
theorem mem_takenEnds_iff (hG : G.marked = ∅) {a : G.Dart} {r : ℕ} :
    (a, r) ∈ g.takenEnds ↔
      r < G.valence a ∧ s(a, (G.σ ^ r) a) ∈ (graphMap g.toWalkMap).takenTurns := by
  rw [takenTurns_graphMap]
  refine ⟨fun h => ?_, fun ⟨hr, e, he, h⟩ => ?_⟩
  · have hr := snd_lt_valence hG h
    exact ⟨hr, _, h, congrArg (fun b => s(a, b)) (mateDart_of_le hr.le)⟩
  · obtain ⟨⟨b, q⟩, he, rfl, h⟩ : ∃ e ∈ g.takenEnds, e.1 = a ∧ G.mateDart e = (G.σ ^ r) a := by
      rcases Sym2.eq_iff.1 h with h | h
      · exact ⟨e, he, h⟩
      · obtain ⟨e', he', h₁, h₂⟩ := exists_mem_takenEnds g he
        exact ⟨e', he', h₁.trans h.2, h₂.trans h.1⟩
    have hq := snd_lt_valence hG he
    rw [mateDart_of_le hq.le] at h
    rcases lt_trichotomy q r with hqr | rfl | hqr
    · exact absurd h (pow_ne_pow hqr (by unfold valence at hr; omega))
    · exact he
    · exact absurd h.symm (pow_ne_pow hqr (by unfold valence at hq; omega))

/-- **Efficient maps, without marked vertices**: no turn of a fat map of the proofs degenerates
exactly if the map of graphs is efficient. -/
theorem isEfficient_iff_isLegal (hG : G.marked = ∅) :
    (graphMap g.toWalkMap).IsEfficient ↔ g.IsLegal := by
  rw [isEfficient_iff_mateDart_ne]
  have key : ∀ e ∈ g.takenEnds, G.mateDart e ≠ e.1 ↔ e.2 ≠ 0 := fun e he => by
    have h := snd_lt_valence hG he
    rw [mateDart_of_le (r := e.2) h.le]
    refine ⟨fun h' h0 => h' (by rw [h0]; rfl), fun h0 => ?_⟩
    exact (pow_ne_pow (i := 0) (Nat.pos_of_ne_zero h0) (by unfold valence at h; omega)).symm
  refine (forall₂_congr key).trans ⟨fun h s hs k => h _ ⟨s, hs, k, rfl⟩, ?_⟩
  rintro h _ ⟨s, hs, k, rfl⟩
  exact h s hs k

end Taken

/-! ### With marked vertices -/

/-- The turn of two strands that are pinched degenerates. -/
theorem turnKey_eq_zero (g : Surface.FatGraph.FatMap G H) {x y : g.Strands} (h : g.Pinched x y) :
    g.turnKey x y = 0 := by
  by_cases hm : x.over ∈ H.marked
  · rw [g.turnKey_of_isFree hm fun u hu hb => ?_, g.arcLen_of_lt h.2.1]
    have := lt_lt_of_cycBtw h.2.1 hb
    exact h.2.2 u hu this.1 this.2
  · rw [g.turnKey_of_notMem hm, if_pos (g.lt_over _ _ h.2.1)]

/-- At an interior point of an edge only two strands start. -/
theorem nextStrand_eq (g : Surface.FatGraph.FatMap G H) {x y : g.Strands} (h : x.SameVertex y)
    (hne : x ≠ y) (hx : (x.2 : ℕ) ≠ 0) : g.nextStrand x = y := by
  refine (show g.nextStrand x = g.strandCross x hx from dif_neg hx).trans
    (g.eq_strandCross (strandSameVertex_symm h) (fun he => ?_) hx).symm
  rcases h with h | ⟨-, h | h⟩
  exacts [hx h.1, hne h, G.τ_ne _ (h.1.symm.trans he)]

/-- A fat map of the proofs is immersed exactly if no turn inside the image of an edge
degenerates. -/
theorem isImmersed_iff_turnKey (g : Surface.FatGraph.FatMap G H) :
    g.IsImmersed ↔ ∀ s : g.Strands, (s.2 : ℕ) ≠ 0 → g.turnKey s (g.nextStrand s) ≠ 0 := by
  constructor
  · intro h s hs h0
    obtain ⟨h₁, h₂, h₃, -⟩ := g.nextStrand_spec hs
    rcases g.pinched_of_turnKey_eq_zero h₁ (fun hm => hs hm.1) h₂ h0 with h' | h'
    exacts [h _ _ hs h', h _ _ h₃ h']
  · intro h s t hs hp
    refine h s hs ?_
    rw [nextStrand_eq g hp.1 (g.ne_of_lt hp.2.1) hs, turnKey_eq_zero g hp]

/-- A turn of a composite that lies inside the image of a dart under the second map. -/
theorem turnKey_lift_of_ne {f : Surface.FatGraph.FatMap G H} {g : Surface.FatGraph.FatMap H K}
    {p : Surface.FatGraph.FatMap G K} (hp : p.IsLexComp g f) {s s' : f.Strands} {t t' : g.Strands}
    {ht : t.1 = s.over} {ht' : t'.1 = s'.over} (htt : t.SameVertex t') (h0 : (t.2 : ℕ) ≠ 0)
    (hne : t ≠ t') (hxy : (hp.lift s t ht).SameVertex (hp.lift s' t' ht')) :
    p.turnKey (hp.lift s t ht) (hp.lift s' t' ht') = g.turnKey t t' := by
  have htu : ¬ t.IsMarked := fun h => h0 h.1
  have hx : ¬ (hp.lift s t ht).IsMarked := fun h => h0 (IsLexComp.isMarked_lift.1 h).2
  have hto : (hp.lift s t ht).over = t.over := IsLexComp.over_lift
  by_cases hm : t.over ∈ K.marked
  swap
  · rw [g.turnKey_of_notMem hm, p.turnKey_of_notMem (hto ▸ hm), IsLexComp.over_lift,
      IsLexComp.over_lift]
  obtain ⟨m, hm', hmv⟩ := p.exists_isMarked_over hm
  obtain ⟨sm, tm, htm, rfl⟩ : ∃ (sm : f.Strands) (tm : g.Strands) (htm : tm.1 = sm.over),
      hp.lift sm tm htm = m :=
    ⟨f.first m.1, g.first (f.base m.1), (f.over_first m.1).symm, strand_ext rfl hm'.1.symm⟩
  obtain ⟨hsm, htm0⟩ := IsLexComp.isMarked_lift.1 hm'
  have htmm : tm.IsMarked := ⟨htm0, htm ▸ f.over_mem_marked hsm⟩
  rw [IsLexComp.over_lift] at hmv
  rcases g.cycBtw_or_cycBtw_of_isMarked htt htu hne htmm hmv with h | h
  · rw [g.turnKey_of_isFree hm (g.isFree_of_cycBtw htt htu htmm h),
      p.turnKey_of_isFree (hto ▸ hm) (p.isFree_of_cycBtw hxy hx hm' (IsLexComp.cycBtw_lift h))]
    exact IsLexComp.arcLen_lift fun e => hne e.1
  · rw [g.turnKey_of_not_isFree hm (g.not_isFree_of_cycBtw htmm h),
      p.turnKey_of_not_isFree (hto ▸ hm) (p.not_isFree_of_cycBtw hm' (IsLexComp.cycBtw_lift h)),
      hto, IsLexComp.arcLen_lift fun e => hne e.1.symm]

/-- The turns inside the images of edges under a power of a map whose turns never degenerate are
turns that the map takes. -/
theorem mem_takenEnds_iter {g : Surface.FatGraph.FatMap G G} (hg : g.IsLegal) {k : ℕ}
    {x : (g.iter k).Strands} (hx : (x.2 : ℕ) ≠ 0) :
    (x.over, (g.iter k).turnKey x ((g.iter k).nextStrand x)) ∈ g.takenEnds := by
  induction k with
  | zero =>
    have : (x.2 : ℕ) < 1 := x.2.2
    omega
  | succ k ih =>
    have hp : (g.iter (k + 1)).IsLexComp g (g.iter k) := isLexComp_comp _ _
    obtain ⟨s, t, ht, rfl⟩ : ∃ (s : (g.iter k).Strands) (t : g.Strands) (ht : t.1 = s.over),
        hp.lift s t ht = x :=
      ⟨_, _, g.inner_fst _ x, strand_ext (g.outer_fst _ x) (g.val_eq _ x).symm⟩
    by_cases h0 : (t.2 : ℕ) = 0
    · obtain rfl : t = g.first s.over := strand_ext ht h0
      have hs : (s.2 : ℕ) ≠ 0 := fun h => hx (by simp [IsLexComp.lift, h, first])
      obtain ⟨h₁, h₂, -, h₄, -⟩ := (g.iter k).nextStrand_spec hs
      have hm := ih hs
      rw [nextStrand_eq _ (IsLexComp.sameVertex_lift (hp := hp) (ht := rfl) (ht' := rfl)
        (t' := g.first ((g.iter k).nextStrand s).over) h₁ rfl rfl)
          (fun h => G.τ_ne _ (h₄.symm.trans (congrArg Sigma.fst h).symm)) hx,
        turnKey_lift hp h₁ (fun h => hs h.1) h₂ (hg.isChordEnd hm).1.ne', IsLexComp.over_lift]
      exact endImage_mem_takenEnds hm
    · have he : (g.strandCross t h0).1 = ((g.iter k).strandRev s).over :=
        (congrArg G.τ ht).trans ((g.iter k).over_strandRev s).symm
      have hv := strandSameVertex_symm
        (IsLexComp.sameVertex_lift_cross (hp := hp) (s := s) (ht := ht) h0 he)
      have hn : g.nextStrand t = g.strandCross t h0 := dif_neg h0
      obtain ⟨h₁, h₂, -⟩ := g.nextStrand_spec h0
      rw [nextStrand_eq _ hv (fun h => G.τ_ne _ (congrArg Sigma.fst h).symm) hx,
        turnKey_lift_of_ne hp (hn ▸ h₁) h0 (hn ▸ h₂) hv, IsLexComp.over_lift, ← hn]
      exact ⟨t, h0, 0, rfl⟩

/-- The turns of a fat map never degenerate exactly if all its powers are immersed. -/
theorem isLegal_iff_isImmersed_iter (g : Surface.FatGraph.FatMap G G) :
    g.IsLegal ↔ ∀ k, (g.iter k).IsImmersed := by
  refine ⟨fun hg k => (isImmersed_iff_turnKey _).2 fun s hs => ?_, isLegal_of_isImmersed_iter⟩
  exact (hg.isChordEnd (mem_takenEnds_iter hg hs)).1.ne'

/-- **Efficient maps, in general**: the turns of a fat map never degenerate exactly if all its
powers give tight maps of the graph in which the marked vertices are blown up. -/
theorem isLegal_iff_isTight_blowUp (g : Surface.FatGraph.FatMap G G)
    {gb : ℕ → Surface.FatGraph.WalkMap G.blowUp G.blowUp}
    (hgb : ∀ k, (gb k).word = (g.iter k).blowUpWord) :
    g.IsLegal ↔ ∀ k, (graphMap (gb k)).IsTight := by
  simp only [isLegal_iff_isImmersed_iter, isTight_blowUp_iff _ (hgb _)]

end Published2.Links.FatGraphMap

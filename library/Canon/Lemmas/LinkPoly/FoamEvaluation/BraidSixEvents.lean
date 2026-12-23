/-
The events at the two ends of a six-valent frame and the parities of their circles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkJoins
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylJoins
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylWindow

/-!
# Events at a six-valent frame

The events of two colours at the thick edges of a frame are those of their roles, in the strand of
the rank counted from the strands before the window, and none for other colours.  They are joined
along the contracted arcs of the chain of the roles, and the events outside go through.  So along
the history of a coloured six-valent foam the circles with the references and the change of the
gauge are odd exactly where `GlFoam.BraidSix.parity` is, and even for pairs not of the roles.

* `GlFoam.BraidDrawing.IsSixFrame.rankEvents_six`: the events at the frame.
* `GlFoam.BraidDrawing.IsSixFrame.even_circles_roles`,
  `GlFoam.BraidDrawing.IsSixFrame.even_circles_other`: the parities.
-/

namespace GlFoam

open Triangulation Vinyl LocalStep ChainStep

set_option maxSynthPendingDepth 3

namespace BraidDrawing

namespace IsSixFrame

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r r' : (diagram w).State}
  {c : Fin 4 → Fin w.length} {a p : ℕ} {back : Bool} (h : IsSixFrame w c a p back r r')
  (α : LevelColouring w N r)

include h

/-- The rank of the window is a rank. -/
theorem windowRank_lt (i : Fin N) : windowRank i a (α.1 (c 0).castSucc) < m := by
  have := windowRank_le i a (α.1 (c 0).castSucc)
  have := h.lt
  omega

/-- **The events of two roles at the frame.** -/
theorem rankEvents_six (top : Bool) (e : Fin 3 → Bool) (hf : Function.Injective (h.roles α))
    (u v : Fin 3) (s : ℕ) :
    rankEvents (h.roles α u) (h.roles α v) s
        ((BraidSix.labelled top).map fun x => (a + x.1, c x.2)) (α.1 (c 0).castSucc) (List.ofFn e) =
      if s = windowRank (h.roles α u) a (α.1 (c 0).castSucc) then
        mapEvents (Prod.map c id) (BraidSix.events top e u v) else [] := by
  rw [rankEvents_window c (win := h.strand) (fun _ => rfl) hf u v s _ (BraidSix.labelled_lt top)
    id _ rfl]
  obtain ⟨B, hB⟩ : ∃ B, windowRank (h.roles α u) a (α.1 (c 0).castSucc) = B := ⟨_, rfl⟩
  rw [hB]
  by_cases hs : s = B
  · subst hs
    simp [BraidSix.events]
  · rw [if_neg hs]
    split_ifs with hle
    · obtain ⟨n, hn⟩ : ∃ n, s - B = n + 1 := ⟨s - B - 1, by omega⟩
      rw [hn, rankEvents_succ_of_injective u v n _ _ _ Function.injective_id]
      rfl
    · rfl

variable {α} {β : LevelColouring w N r'}
  {W : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r')}
  {y : Colouring N W.toFoam} {A : List (Fin N)}
  {κ : ℕ → (diagram w).Piece → Finset (Fin N)}
  (hκ : DrawnDiagram.IsPigmentHistory c ((diagram w).pieceThickness r) (BraidSix.program back) A κ)
  (h₀ : κ 0 = pieceColour w N r α.1) (h₅ : κ 5 = pieceColour w N r' β.1)

/-- The arcs of a history in the slab. -/
abbrev sixArcs (c : Fin 4 → Fin w.length) (back : Bool) (A : List (Fin N))
    (κ : ℕ → (diagram w).Piece → Finset (Fin N)) (i j : Fin N) :
    (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop :=
  Relation.Map
    (SlabFoam.LevelArc (DrawnDiagram.IsPartedPoint κ i j)
      (DrawnDiagram.IsPartedSide c (BraidSix.program back) A κ i j) 5)
    (SlabFoam.levelPoint 4) (SlabFoam.levelPoint 4)

include hκ h₀ h₅

/-- The contracted arcs are those of the roles. -/
theorem isContraction_six (i j : Fin N) :
    SlabFoam.IsContraction (DrawnDiagram.IsPartedPoint κ i j)
      (DrawnDiagram.IsPartedSide c (BraidSix.program back) A κ i j) 5
      ((diagram w).anchorPoint c) ((diagram w).anchorOf c BraidSix.next BraidSix.inner)
      (tableParted (BraidSix.program back)
        ((BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β)).map (h.roles α))
        (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) i j)
      (tableJoined BraidSix.next (BraidSix.program back)
        ((BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β)).map (h.roles α))
        (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) i j) := by
  have hc := hκ.isContraction h.isArcFrame (BraidSix.isProgram back)
    ((diagram w).isThinning_pieceThickness r) h.pieceThickness_inr i j
  rw [BraidSix.length_program, h₀, h.pieceColour_table, (h.history_roles hκ h₀ h₅).2] at hc
  rw [(h.history_roles hκ h₀ h₅).2]
  exact hc

variable {i j : Fin N}
  (hb : W.bottomPigments y = (levelColouringEquiv w N r α).1)
  (ht : W.topPigments y = (levelColouringEquiv w N r' β).1)
  (hbf : FoamBetween.IsFillable (levelColouringEquiv w N r α).1)
  (htf : FoamBetween.IsFillable (levelColouringEquiv w N r' β).1)
  (hR : SlabFoam.HasArcs y i j (sixArcs c back A κ i j))

include hb ht hbf htf hR

/-- The parity from joins at the frame and paths that lead out. -/
theorem even_circles_of_segment (hij : i ≠ j)
    (hexit : ∀ u v, sixArcs c back A κ i j u v →
      ∃ z, (z.2 = 0 ∨ z.2 = 1) ∧ Relation.EqvGen (sixArcs c back A κ i j) u z)
    {δ : ℤ} {cr : ℕ → ℤ}
    (hloc : ∀ s < m, IsEventJoin (Relation.EqvGen (sixArcs c back A κ i j))
      ((rankEvents i j s ((BraidSix.labelled (!back)).map fun x => (a + x.1, c x.2))
          (α.1 (c 0).castSucc) (List.ofFn (sixChoice c (!back) β))).map
            (fun e => (e.1, eventPoint w e.2, (1 : ℝ))) ++
        turnEvents ((rankEvents i j s ((BraidSix.labelled back).map fun x => (a + x.1, c x.2))
          (α.1 (c 0).castSucc) (List.ofFn (sixChoice c back α))).map
            fun e => (e.1, eventPoint w e.2, (0 : ℝ)))) (cr s))
    (hsum : Even (((List.range m).map fun s => cr s + ((eventPoints false
        (rankEvents i j s ((BraidSix.labelled back).map fun x => (a + x.1, c x.2))
          (α.1 (c 0).castSucc) (List.ofFn (sixChoice c back α)))).length : ℤ)).sum + δ)) :
    Even ((y.openCircleCount i j (levelRefs w N r α i j) (levelRefs w N r' β i j) : ℤ) +
      (levelRefs w N r α i j).card +
      (choiceGauge i j (labelledWord w r') (β.1 0) (choicesOf (wide w r') β.1) -
        choiceGauge i j (labelledWord w r) (α.1 0) (choicesOf (wide w r) α.1)) + δ) := by
  have hm := h.isMatched_of_history hκ h₀ h₅
  obtain ⟨hl, -⟩ := h.history_roles hκ h₀ h₅
  have hc := h.isContraction_six hκ h₀ h₅ i j
  obtain ⟨e₀', eA, eB⟩ := (h.matched_iff α β).1 hm
  set A₀ := (before w r p).map fun d => ((w.get d).1.1, d) with hA₀
  set B₀ := (after w r p).map fun d => ((w.get d).1.1, d) with hB₀
  set bA := (before w r p).map fun d => decide (α.1 d.succ ≠ α.1 d.castSucc) with hbA
  set bB := (after w r p).map fun d => decide (α.1 d.succ ≠ α.1 d.castSucc) with hbB
  set S := (BraidSix.labelled back).map fun x => (a + x.1, c x.2) with hS
  set S' := (BraidSix.labelled (!back)).map fun x => (a + x.1, c x.2) with hS'
  have ev₀ : colouringEvents w N r α i j =
      levelEvents i j (A₀ ++ (S ++ B₀)) (α.1 0) (bA ++ (List.ofFn (sixChoice c back α) ++ bB)) := by
    rw [colouringEvents, h.labelledWord_eq, h.choicesOf_eq]
  have ev₁ : colouringEvents w N r' β i j = levelEvents i j (A₀ ++ (S' ++ B₀)) (α.1 0)
      (bA ++ (List.ofFn (sixChoice c (!back) β) ++ bB)) := by
    rw [colouringEvents, h.symm.labelledWord_eq, h.symm.choicesOf_eq, h.before_after.1,
      h.before_after.2, ← e₀', ← eA, ← eB]
  have htop : bottomLevel (A₀.map Prod.fst) (α.1 0) bA = α.1 (c 0).castSucc := by
    rw [hA₀, List.map_map]
    exact h.bottomLevel_before α
  have hlen : ∀ (top : Bool) (e : Fin 3 → Bool),
      (List.ofFn e).length = ((BraidSix.labelled top).map fun x => (a + x.1, c x.2)).length :=
    fun top _ => by cases top <;> simp [BraidSix.labelled] <;> rfl
  have hlevel : bottomLevel (S'.map Prod.fst) (bottomLevel (A₀.map Prod.fst) (α.1 0) bA)
      (List.ofFn (sixChoice c (!back) β)) = bottomLevel (S.map Prod.fst)
      (bottomLevel (A₀.map Prod.fst) (α.1 0) bA) (List.ofFn (sixChoice c back α)) := by
    have hfst : ∀ top, ((BraidSix.labelled top).map fun x => (a + x.1, c x.2)).map Prod.fst =
        ((BraidSix.labelled top).map Prod.fst).map (a + ·) := fun top => by
      simp [Function.comp_def]
    rw [hS, hS', hfst, hfst, htop]
    obtain ⟨e₁, o₁⟩ := bottomLevel_window (win := h.strand) (fun _ => rfl) _
      (BraidSix.labelled_lt (!back)) (α.1 (c 0).castSucc) (List.ofFn (sixChoice c (!back) β))
    obtain ⟨e₂, o₂⟩ := bottomLevel_window (win := h.strand) (fun _ => rfl) _
      (BraidSix.labelled_lt back) (α.1 (c 0).castSucc) (List.ofFn (sixChoice c back α))
    funext q
    by_cases hq : ∃ t, h.strand t = q
    · obtain ⟨t, rfl⟩ := hq
      have hroles : α.1 (c 0).castSucc ∘ h.strand = h.roles α ∘ id := rfl
      refine (congrFun e₁ t).trans ((congrFun ?_ t).trans (congrFun e₂ t).symm)
      rw [hroles, comp_bottomLevel, comp_bottomLevel, BraidSix.bottomLevel_labelled,
        BraidSix.bottomLevel_labelled, hl]
    · rw [not_exists] at hq
      rw [o₁ q hq, o₂ q hq]
  have hmem : ∀ {s : ℕ} {L : List (ℕ × Fin w.length)} {z : Fin m → Fin N} {bs : List Bool}
      {e : Bool × Fin w.length × Bool},
      e ∈ rankEvents i j s L z bs → s < m ∧ ∃ l ∈ L, e.2.1 = l.2 := by
    intro s L
    induction L with
    | nil => intro z bs e he; simp [rankEvents] at he
    | cons l L ih =>
      intro z bs e he
      simp only [rankEvents, letterEvents, List.mem_append] at he
      rcases he with (he | he) | he
      any_goals
        split_ifs at he with hp
        · obtain rfl := List.mem_singleton.1 he
          exact ⟨hp.2 ▸ strandRank_lt i j hp.1 hij, l, List.mem_cons_self .., rfl⟩
        · exact absurd he List.not_mem_nil
      obtain ⟨hs, l', hl', he⟩ := ih he
      exact ⟨hs, l', List.mem_cons_of_mem l hl', he⟩
  have hthru : ∀ s, ∀ e ∈ rankEvents i j s A₀ (α.1 0) bA ++ rankEvents i j s B₀
      (bottomLevel (S.map Prod.fst) (bottomLevel (A₀.map Prod.fst) (α.1 0) bA)
        (List.ofFn (sixChoice c back α))) bB,
      Relation.EqvGen (sixArcs c back A κ i j) (eventPoint w e.2, 1) (eventPoint w e.2, 0) := by
    intro s e hes
    obtain ⟨hs, hd⟩ : s < m ∧ e.2.1 ∉ Set.range c := by
      have key : ∀ l : List (Fin w.length), (∀ d ∈ l, d ∉ Set.range c) →
          ∀ {z : Fin m → Fin N} {bs : List Bool},
            e ∈ rankEvents i j s (l.map fun d => ((w.get d).1.1, d)) z bs →
              s < m ∧ e.2.1 ∉ Set.range c := fun l hl z bs he => by
        obtain ⟨hs, x, hx, e'⟩ := hmem he
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
        exact ⟨hs, e' ▸ hl d hd⟩
      have out : ∀ d ∈ before w r p ++ after w r p, d ∉ Set.range c := by
        rintro d hd ⟨x, rfl⟩
        have := x.isLt
        have hi := h.index x
        rcases List.mem_append.1 hd with hd | hd <;>
          obtain ⟨n, hn, e'⟩ := List.getElem_of_mem (List.mem_filter.1 hd).1 <;>
          simp [Fin.ext_iff, hi] at e' <;> simp at hn <;> omega
      rcases List.mem_append.1 hes with he | he
      exacts [key _ (fun d hd => out d (List.mem_append_left _ hd)) he,
        key _ (fun d hd => out d (List.mem_append_right _ hd)) he]
    have hev : e ∈ colouringEvents w N r α i j := by
      rw [ev₀, levelEvents, List.mem_flatMap]
      refine ⟨s, List.mem_range.2 hs, ?_⟩
      rw [rankEvents_append i j s _ _ _ bA _ (by simp [bA, A₀]),
        rankEvents_append i j s _ _ _ _ _ (hlen back _)]
      rcases List.mem_append.1 hes with he | he
      exacts [List.mem_append_left _ he, List.mem_append_right _ (List.mem_append_right _ he)]
    refine (hc.eqvGen_through ?_ ?_).symm _ _
    · rw [show eventPoint w e.2 = (diagram w).node e.2.1 (if e.2.2 then 7 else 4) by
        obtain ⟨-, d, b⟩ := e
        cases b
        exacts [ptPos_ladderPt w d 4, ptPos_ladderPt w d 7]]
      exact DrawnDiagram.anchorOf_node_of_notMem hd (by split_ifs <;> decide)
    · rw [DrawnDiagram.IsPartedPoint, h₀]
      exact parted_of_mem_colouringEvents α hij hev
  obtain ⟨n, hn, hpar⟩ := isEventJoin_levelEvents i j (A := A₀) (B := B₀) (S := S) (S' := S')
    (y := α.1 0) (bA := bA) (bB := bB) (by simp [bA, A₀]) (hlen back _) (hlen (!back) _) hlevel
    (J := Relation.EqvGen (sixArcs c back A κ i j)) (fun _ _ h => h.symm _ _)
    (f := fun q => (eventPoint w q, 1)) (g := fun q => (eventPoint w q, 0)) hthru (c := cr)
    (by rw [htop]; exact hloc)
  rw [← ev₀] at hn hpar
  rw [← ev₁] at hn
  rw [htop] at hpar
  have he₀ := isEventLevel_bottom (W := W) hb hij
  have := SlabFoam.even_openCircleCount_of_join ((congrArg FoamBetween.IsFillable hb).mpr hbf)
    ((congrArg FoamBetween.IsFillable ht).mpr htf) he₀ (isEventLevel_top (W := W) ht hij) hR hexit
    (e := n) (δ := δ) (by simpa [colouringPoints, eventsAt, Function.comp_def] using hn) (by
      have hbal := he₀.balanced
      simp only [colouringPoints, eventPoints_map, List.length_map] at hbal ⊢
      rw [hbal]
      obtain ⟨k, hk⟩ := hpar
      obtain ⟨l, hl⟩ := hsum
      obtain ⟨t, ht⟩ : ∃ t, ((List.range m).map fun s => cr s + ((eventPoints false
          (rankEvents i j s S (α.1 (c 0).castSucc)
            (List.ofFn (sixChoice c back α)))).length : ℤ)).sum = t := ⟨_, rfl⟩
      rw [ht] at hk hl
      exact ⟨k + l - t, by omega⟩)
  simpa only [eventRefs_colouringPoints, eventGauge_colouringPoints] using this

omit hR

/-- **The parity of two roles.** -/
theorem even_circles_roles {u v : Fin 3} (huv : u ≠ v)
    (hex : ¬ BraidSix.IsExceptional (sixChoice c back α) (sixChoice c (!back) β) u v)
    (hR : SlabFoam.HasArcs y (h.roles α u) (h.roles α v)
      (sixArcs c back A κ (h.roles α u) (h.roles α v))) :
    Even ((y.openCircleCount (h.roles α u) (h.roles α v)
        (levelRefs w N r α (h.roles α u) (h.roles α v))
        (levelRefs w N r' β (h.roles α u) (h.roles α v)) : ℤ) +
      (levelRefs w N r α (h.roles α u) (h.roles α v)).card +
      (choiceGauge (h.roles α u) (h.roles α v) (labelledWord w r') (β.1 0)
          (choicesOf (wide w r') β.1) -
        choiceGauge (h.roles α u) (h.roles α v) (labelledWord w r) (α.1 0)
          (choicesOf (wide w r) α.1)) +
      BraidSix.parity back (sixChoice c back α) (sixChoice c (!back) β) u v) := by
  obtain ⟨hl, -⟩ := h.history_roles hκ h₀ h₅
  have hf := h.injective_of_history hκ h₀ h₅
  have hc := h.isContraction_six hκ h₀ h₅ (h.roles α u) (h.roles α v)
  rw [tableParted_image hf, tableJoined_image hf] at hc
  obtain ⟨hsome, hexits, -⟩ := (BraidSix.parity_exponent back _ _ hl u v huv).2 hex
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hsome
  set base := windowRank (h.roles α u) a (α.1 (c 0).castSucc) with hbase
  refine h.even_circles_of_segment hκ h₀ h₅ hb ht hbf htf hR (fun e => huv (hf e))
    (fun x z hxz => SlabFoam.exists_plane_of_contraction hc
      (BraidSix.leadsOut_of_exitsOut hexits) hxz)
    (cr := fun s => if s = base then n else 0) (fun s _ => ?_) ?_
  · rw [h.rankEvents_six α _ _ hf, h.rankEvents_six α _ _ hf, ← hbase]
    by_cases hs : s = base
    · rw [if_pos hs, if_pos hs, if_pos hs]
      let g : Anchor (Fin 4) × ℕ → (ℝ × ℝ) × ℝ := fun q =>
        ((diagram w).anchorPoint c q.1, if q.2 = 0 then 0 else 1)
      have := isEventJoin_map (g := g)
        (J' := Relation.EqvGen (sixArcs c back A κ (h.roles α u) (h.roles α v)))
        (BraidSix.isEventJoin_eventList hn) fun q hq q' hq' hqq' => by
          have lev : ∀ q ∈ BraidSix.eventList back (sixChoice c back α) (sixChoice c (!back) β) u v,
              ∃ (v₀ : Anchor (Fin 4)) (t : Bool), q.2 = (v₀, SlabFoam.endLevel 4 t) := by
            intro q hq
            simp only [BraidSix.eventList, turnEvents, List.mem_append, List.mem_reverse,
              List.mem_map] at hq
            rcases hq with ⟨_, -, rfl⟩ | ⟨_, ⟨_, -, rfl⟩, rfl⟩
            exacts [⟨_, true, rfl⟩, ⟨_, false, rfl⟩]
          obtain ⟨v₀, t₀, e₀⟩ := lev q hq
          obtain ⟨v₁, t₁, e₁⟩ := lev q' hq'
          rw [e₀, e₁] at hqq' ⊢
          convert hc.eqvGen_ends hqq' using 2
          · cases t₀ <;> rfl
          · cases t₁ <;> rfl
      have hpt : ∀ (d : Fin w.length) (b : Bool),
          eventPoint w (d, b) = (diagram w).node d (if b then 7 else 4) := fun d b => by
        cases b
        exacts [ptPos_ladderPt w d 4, ptPos_ladderPt w d 7]
      simpa [g, BraidSix.eventList, BraidSix.eventAnchor, mapEvents, turnEvents, Function.comp_def,
        Prod.map, DrawnDiagram.anchorPoint, hpt] using this
    · rw [if_neg hs, if_neg hs, if_neg hs]
      exact .nil
  · have hval : ∀ s, (if s = base then n else 0) + ((eventPoints false
        (rankEvents (h.roles α u) (h.roles α v) s
          ((BraidSix.labelled back).map fun x => (a + x.1, c x.2)) (α.1 (c 0).castSucc)
          (List.ofFn (sixChoice c back α)))).length : ℤ) = if s = base then
          n + (eventPoints false (BraidSix.events back (sixChoice c back α) u v)).length
          else 0 := fun s => by
      rw [h.rankEvents_six α _ _ hf, ← hbase]
      split_ifs
      · rw [mapEvents, eventPoints_map, List.length_map]
      · rfl
    rw [List.map_congr_left fun s _ => hval s, List.sum_map_ite_eq, List.count_eq_one_of_mem
      List.nodup_range (List.mem_range.2 (h.windowRank_lt α _)), one_nsmul, BraidSix.parity,
      hn]
    rw [Int.even_iff]
    simp
    omega

/-- **The parity of other colours.** -/
theorem even_circles_other (hij : i ≠ j)
    (hout : i ∉ Set.range (h.roles α) ∨ j ∉ Set.range (h.roles α))
    (hR : SlabFoam.HasArcs y i j (sixArcs c back A κ i j)) :
    Even ((y.openCircleCount i j (levelRefs w N r α i j) (levelRefs w N r' β i j) : ℤ) +
      (levelRefs w N r α i j).card +
      (choiceGauge i j (labelledWord w r') (β.1 0) (choicesOf (wide w r') β.1) -
        choiceGauge i j (labelledWord w r) (α.1 0) (choicesOf (wide w r) α.1))) := by
  have hf := h.injective_of_history hκ h₀ h₅
  have hc := h.isContraction_six hκ h₀ h₅ i j
  have hnil : ∀ (top : Bool) (e : Fin 3 → Bool) (s : ℕ), rankEvents i j s
      ((BraidSix.labelled top).map fun x => (a + x.1, c x.2)) (α.1 (c 0).castSucc)
      (List.ofFn e) = [] :=
    fun top e s => rankEvents_window_eq_nil c (win := h.strand) (fun _ => rfl) hout s _
      (BraidSix.labelled_lt top) id _ rfl _
  have := h.even_circles_of_segment hκ h₀ h₅ hb ht hbf htf hR hij
    (fun x z hxz => SlabFoam.exists_plane_of_contraction hc (fun v z hvz => by
      cases hvz with
      | lower l v _ hv => exact absurd hv (not_tableParted_of_notMem hf hout l v)
      | upper l v _ hv => exact absurd hv (not_tableParted_of_notMem hf hout (l + 1) v)
      | side l v z _ hv => exact absurd hv (not_tableJoined_of_notMem hf hout l v z)) hxz)
    (δ := 0) (cr := fun _ => 0) (fun s _ => by rw [hnil, hnil]; exact .nil)
    (by simp only [hnil]; simp [eventPoints])
  simpa using this

end IsSixFrame

end BraidDrawing

end GlFoam

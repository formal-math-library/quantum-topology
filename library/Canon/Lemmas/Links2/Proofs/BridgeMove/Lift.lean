import Canon.Lemmas.FoamCategories.Sl2.SmoothedStrands
import Canon.Lemmas.Links2.Proofs.BridgeMove.Colours

/-!
# Words of pieces are diagrams

A word of pieces that leads from the empty line to a line of two opposite directions and has no
closed circles is the word of a marked sliced diagram: together with the marked minimum it has one
component.

## Main results

* `Published2.Links.BridgeMove.exists_diagram`: the diagram of a word.
-/

open BorderedKnot Diagram Diagram.Sliced BorderedKnot.StateSum FoamCat Finset

namespace Published2.Links.BridgeMove

variable {W : List (List Elementary)} {O : List (List Bool)} {g h z : ℕ × Bool × ℕ}

/-- The strand followed from `g` passes the end `z`, in one of the two directions. -/
def Passes (W : List (List Elementary)) (g z : ℕ × Bool × ℕ) : Prop :=
  Leads W g z ∨ Leads W g (Sliced.cross z)

/-- The same point of the picture seen from the neighbouring row. -/
theorem passes_cross (hw : IsSliced W 0 0) (hz : IsEnd W z) :
    Passes W g (Sliced.cross z) ↔ Passes W g z := by
  rw [Passes, hz.cross_cross hw, or_comm, Passes]

/-- The other end of a piece. -/
theorem passes_exit (hw : IsSliced W 0 0) (hz : IsEnd W z) :
    Passes W g (exit W z) ↔ Passes W g z := by
  have key : ∀ {z}, IsEnd W z → Passes W g z → Passes W g (exit W z) := fun {z} hz h =>
    h.elim (fun h => .inr (h.trans ⟨1, rfl⟩))
      fun h => .inl (h.trans ((leads_exit_cross hw hz).symm hw hz.exit))
  exact ⟨fun h => hz.exit_exit ▸ key hz.exit h, key hz⟩

/-- Two strands that pass one end are the same. -/
theorem leads_of_passes (hw : IsSliced W 0 0) (hh : IsEnd W h) (hz : IsEnd W z)
    (h1 : Passes W g z) (h2 : Passes W h z) : Leads W g h ∨ Leads W g (exit W h) := by
  have hex := (leads_exit_cross hw hh).symm hw hh.exit
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact .inl (h1.trans (h2.symm hw hh))
  · have := h2.cross hw hh
    rw [hz.cross_cross hw] at this
    exact .inr ((h1.trans this).trans hex)
  · exact .inr ((h1.trans (h2.cross hw hh)).trans hex)
  · exact .inl (h1.trans (h2.symm hw hh))

open Classical in
/-- The points of the lines on the strand followed from `g`. -/
noncomputable def strandColour (W : List (List Elementary)) (g : ℕ × Bool × ℕ) (i t : ℕ) : Bool :=
  decide (∃ z, IsEnd W z ∧ levelOf z = i ∧ z.2.2 + 1 = t ∧ Passes W g z)

/-- The colour of an end. -/
theorem strandColour_eq_true_iff (hw : IsSliced W 0 0) (hz : IsEnd W z) :
    strandColour W g (levelOf z) (z.2.2 + 1) = true ↔ Passes W g z := by
  simp only [strandColour, decide_eq_true_eq]
  refine ⟨?_, fun h => ⟨z, hz, rfl, rfl, h⟩⟩
  rintro ⟨y, hy, hl, ha, h⟩
  suffices y = z ∨ Sliced.cross y = z by
    rcases this with rfl | rfl
    exacts [h, (passes_cross hw hy).2 h]
  have ho := hy.isOuter hw
  obtain ⟨j, b, a⟩ := y
  obtain ⟨j', b', a'⟩ := z
  simp only [Nat.add_right_cancel_iff] at ha
  subst ha
  cases b <;> cases b' <;> simp [levelOf, Sliced.cross, isOuter] at hl ho ⊢ <;> omega

/-- The colour is constant along the strands. -/
theorem strandColour_exit (hw : IsSliced W 0 0) (hz : IsEnd W z) :
    strandColour W g (levelOf (exit W z)) ((exit W z).2.2 + 1) =
      strandColour W g (levelOf z) (z.2.2 + 1) := by
  rw [Bool.eq_iff_iff, strandColour_eq_true_iff hw hz.exit, strandColour_eq_true_iff hw hz,
    passes_exit hw hz]

/-- The colours of a strand above and below the piece of a row. -/
theorem isColoured_strandColour (hw : IsSliced W 0 0) {i p q : ℕ} {e : Elementary}
    (h : RowShape W O i p e q) (u : Bool) :
    IsColoured (e, p + 1, u) (p + e.ends true + q) (strandColour W g i)
      (strandColour W g (i + 1)) := by
  have hbot := h.bottom_eq.trans h.bottom
  have key : ∀ (side : Bool) (a : ℕ), a < p + e.ends side + q → ∀ y, exit W (i, side, a) = y →
      strandColour W g (levelOf (i, side, a)) (a + 1) =
        strandColour W g (levelOf y) (y.2.2 + 1) := by
    rintro side a ha y rfl
    refine (strandColour_exit hw (z := (i, side, a)) ?_).symm
    cases side
    · exact ha.trans_eq hbot.symm
    · exact ha.trans_eq h.top.symm
  have hl : ∀ s < p, strandColour W g i (s + 1) = strandColour W g (i + 1) (s + 1) :=
    fun s hs => key true s (by omega) _ (h.exit_side.1 s hs).1
  have hr : ∀ s < q, strandColour W g i (p + e.ends true + s + 1) =
      strandColour W g (i + 1) (p + e.ends false + s + 1) :=
    fun s hs => key true _ (by omega) _ (h.exit_side.2 s hs).1
  have ht : ∀ side a, a < e.ends side → strandColour W g (levelOf (i, side, p + a)) (p + a + 1) =
      strandColour W g (levelOf (i, (e.through (side, a)).1, p + (e.through (side, a)).2))
        (p + (e.through (side, a)).2 + 1) :=
    fun side a ha => key side _ (by omega) _ (h.exit_turn ha)
  have hne := h.ne_id
  have hcase : ∀ t ∈ Icc 1 (p + e.ends true + q), (∃ s < p, t = s + 1) ∨
      (∃ s < e.ends true, t = p + s + 1) ∨ ∃ s < q, t = p + e.ends true + s + 1 := by
    intro t ht
    rw [mem_Icc] at ht
    by_cases h1 : t ≤ p
    · exact .inl ⟨t - 1, by omega, by omega⟩
    by_cases h2 : t ≤ p + e.ends true
    · exact .inr (.inl ⟨t - p - 1, by omega, by omega⟩)
    · exact .inr (.inr ⟨t - p - e.ends true - 1, by omega, by omega⟩)
  cases e with
  | id => exact absurd rfl hne
  | max =>
    refine ⟨ht false 0 (by simp [Elementary.ends]), fun t h => ?_⟩
    rcases hcase t h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [hl s hs, shiftUp, if_pos (by omega)]
    · simp [Elementary.ends] at hs
    · rw [hr s hs, shiftUp, if_neg (by omega)]
      simp only [Elementary.ends]
      congr 1
      omega
  | min =>
    intro t h
    rcases hcase t h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [hl s hs, fillEnds, if_neg (by omega), if_neg (by omega), dropEnds, if_pos (by omega)]
    · rcases (show s = 0 ∨ s = 1 by simp [Elementary.ends] at hs; omega) with rfl | rfl
      · simp [fillEnds]
      · rw [fillEnds, if_neg (by omega), if_pos rfl]
        exact ht true 1 (by simp [Elementary.ends])
    · rw [hr s hs]
      simp only [Elementary.ends]
      rw [fillEnds, if_neg (by omega), if_neg (by omega), dropEnds, if_neg (by omega)]
      congr 1
      omega
  | crossPos | crossNeg =>
    intro t h
    rcases hcase t h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [hl s hs, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rcases (show s = 0 ∨ s = 1 by simp [Elementary.ends] at hs; omega) with rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact ht true 0 (by simp [Elementary.ends])
      · rw [Equiv.swap_apply_right]
        exact ht true 1 (by simp [Elementary.ends])
    · rw [hr s hs]
      simp only [Elementary.ends]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- The rows of a word. -/
theorem getElem?_rowsBelow : ∀ {w : List Piece} {l k : List Bool} {i : ℕ} {x : Piece},
    w[i]? = some x → (linesBelow w l)[i]? = some k →
      (rowsBelow w l)[i]? = some (pieceRow x k.length)
  | _ :: _, _, _, 0, _, hx, hk => by
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hk
    rfl
  | _ :: w, _, _, i + 1, _, hx, hk => getElem?_rowsBelow (w := w) (i := i) hx hk

variable {w : List Piece}

/-- The last row holds the marked minimum. -/
theorem lineAfter_append_lastPiece (hw : IsMarkedWord w) :
    lineAfter (w ++ [lastPiece]) [] = some [] := by
  obtain ⟨a, ha⟩ := hw
  rw [lineAfter_append, ha]
  cases a <;> rfl

/-- The rows of a word of pieces are an oriented row diagram. -/
theorem isRowDiagram_rowsBelow (hw : IsMarkedWord w) :
    IsRowDiagram (rowsBelow (w ++ [lastPiece]) []) (linesBelow (w ++ [lastPiece]) []) := by
  obtain ⟨h1, h2, h3, -⟩ := rowsBelow_spec (lineAfter_append_lastPiece hw)
  exact ⟨h2, h3, h1, fun h => by simpa using congrArg List.length h⟩

/-- The pieces of a word have places. -/
theorem one_le_of_mem : ∀ {w : List Piece} {l m : List Bool} {x : Piece}, lineAfter w l = some m →
    x ∈ w → 1 ≤ x.2.1
  | y :: w, l, m, x, h, hx => by
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [(Piece.nextLine_spec hn).2.1, one_le_of_mem h hx]

/-- **Every strand of a word without circles passes the marked minimum.** -/
theorem passes_last (hw : IsMarkedWord w) (hf : IsCircleFree id w)
    (hg : IsEnd (rowsBelow (w ++ [lastPiece]) []) g) :
    Passes (rowsBelow (w ++ [lastPiece]) []) g (w.length, true, 0) := by
  have hd := isRowDiagram_rowsBelow hw
  obtain ⟨a, ha⟩ := hw
  have hlen : (rowsBelow (w ++ [lastPiece]) []).length = w.length + 1 := by simp
  have hrow : ∀ i x (k : List Bool), (w ++ [lastPiece])[i]? = some x →
      (linesBelow (w ++ [lastPiece]) [])[i]? = some k →
        (rowsBelow (w ++ [lastPiece]) [])[i]? = some (pieceRow x k.length) :=
    fun _ _ _ => getElem?_rowsBelow
  have hline := take_linesBelow (w := [lastPiece]) ha
  generalize rowsBelow (w ++ [lastPiece]) [] = W at *
  generalize linesBelow (w ++ [lastPiece]) [] = O at *
  have hO : ∀ i < w.length + 1, ∃ k, O[i]? = some k ∧ (linesBelow w [])[i]? = some k ∧
      k.length = simpleEnds (layer W i) true := by
    intro i hi
    have hl := length_eq_of_isOrientation hd.oriented
    have h := List.getElem?_eq_getElem (show i < O.length by omega)
    refine ⟨_, h, by rw [← hline, List.getElem?_take_of_lt hi, h], ?_⟩
    have := (length_of_orientedRow (IsOrientation.orientedRow_layer hd.oriented
      (show i < W.length by omega))).1
    rwa [List.getD_eq_getElem?_getD, h] at this
  have hsl := hd.sliced
  by_contra hne
  have hcol : ∀ i x (k : List Bool), w[i]? = some x → (linesBelow w [])[i]? = some k →
      IsColoured x k.length (strandColour W g i) (strandColour W g (i + 1)) := by
    intro i x k hx hk
    have hi : i < w.length := (List.getElem?_eq_some_iff.1 hx).1
    obtain ⟨k', h1, h2, h3⟩ := hO i (by omega)
    obtain rfl : k' = k := by rw [hk] at h2; exact (Option.some.inj h2).symm
    have hW := hrow i x k' (by rw [List.getElem?_append_left hi, hx]) h1
    obtain ⟨q, hs⟩ := hd.shape (show i < W.length by omega)
    have hc := one_le_of_mem ha (List.mem_of_getElem? hx)
    have hlay : layer W i = pieceRow x k'.length := layer_eq_of_getElem? hW
    have he : turnPiece (layer W i) = x.1 := by
      rw [← pieceKind_eq_turnPiece, hlay, pieceRow, pieceKind_pad]
    rw [he] at hs
    have hp : turnAt (layer W i) = x.2.1 - 1 := by
      rw [← Nat.add_right_cancel_iff (n := 1), ← pieceIndex_eq_turnAt, hlay, pieceRow,
        pieceIndex_pad _ _ hs.ne_id]
    rw [hp] at hs
    have := isColoured_strandColour (g := g) hsl hs x.2.2
    rwa [Nat.sub_add_cancel hc, ← hs.top, ← h3] at this
  have hlast : ∀ t ∈ Icc 1 [a, !a].length, strandColour W g w.length t = false := by
    obtain ⟨h1, h2, h3⟩ := Regions.last_row hd
    obtain ⟨q, hs⟩ := hd.shape (show W.length - 1 < W.length by omega)
    rw [Regions.piece] at h1
    rw [Regions.place] at h2
    rw [h1, h2, show W.length - 1 = w.length by omega] at hs
    rw [show W.length - 1 = w.length by omega] at h3
    have hz : IsEnd W (w.length, true, 0) := show 0 < simpleEnds (layer W w.length) true by
      rw [show simpleEnds (layer W w.length) true = 2 from h3]
      omega
    have h4 : strandColour W g w.length 1 = false := by
      rw [← Bool.not_eq_true]
      exact fun h => hne ((strandColour_eq_true_iff hsl hz).1 h)
    have h5 := strandColour_exit (g := g) hsl hz
    rw [show exit W (w.length, true, 0) = (w.length, true, 1) from
      hs.exit_turn (side := true) (a := 0) (by simp [Elementary.ends])] at h5
    intro t ht
    rw [List.length_cons, List.length_singleton, mem_Icc] at ht
    obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
    exacts [h4, h5.trans h4]
  have hzero := eq_false_of_isCircleFree (Z := strandColour W g) ha (f := id)
    (fun t ht => by simp at ht) (fun t ht => by simp at ht) hf hcol hlast
  obtain ⟨i, t, hz, hp⟩ : ∃ i t, IsEnd W (i, true, t) ∧ Passes W g (i, true, t) := by
    have h0 : Passes W g g := .inl (.refl g)
    have h1 := hg.cross hsl
    have h2 := (passes_cross (g := g) hsl hg).2 h0
    obtain ⟨j, b, t⟩ := g
    cases b
    exacts [⟨j + 1, t, h1, h2⟩, ⟨j, t, hg, h0⟩]
  have hi : i < W.length := lt_length_of_lt_simpleEnds hz
  obtain ⟨k, -, hk, hkl⟩ := hO i (by omega)
  have h1 := hzero i k hk (t + 1) (by
    have : t < simpleEnds (layer W i) true := hz
    rw [mem_Icc]
    omega)
  exact absurd ((strandColour_eq_true_iff hsl hz).2 hp) (by simp [levelOf, h1])

/-- A word without circles has one component. -/
theorem length_leaders (hw : IsMarkedWord w) (hf : IsCircleFree id w) :
    (leaders (rowsBelow (w ++ [lastPiece]) [])).length = 1 := by
  have hd := isRowDiagram_rowsBelow hw
  have hpass : ∀ g, IsEnd (rowsBelow (w ++ [lastPiece]) []) g →
      Passes (rowsBelow (w ++ [lastPiece]) []) g (w.length, true, 0) := fun g => passes_last hw hf
  have hlen : (rowsBelow (w ++ [lastPiece]) []).length = w.length + 1 := by simp
  generalize rowsBelow (w ++ [lastPiece]) [] = W at *
  have hsl := hd.sliced
  have hcount := (Regions.last_row hd).2.2
  rw [hlen, Nat.add_sub_cancel] at hcount
  obtain ⟨g, hg, -⟩ := hd.exists_entering (i := w.length) (t := 1) le_rfl (by omega)
  obtain ⟨g', hg', -⟩ := hd.exists_leader g hg
  have hz : IsEnd W (w.length, true, 0) := show 0 < simpleEnds (layer W w.length) true by
    rw [show simpleEnds (layer W w.length) true = 2 from hcount]
    omega
  obtain ⟨h1, -, h2, -⟩ := leadersAux_spec (w := W) ((allEnds W).filter (isMaxEnd W)) [] .nil
  change (leaders W).Pairwise _ at h1
  change leaders W ⊆ _ at h2
  match h : leaders W with
  | [] => simp [h] at hg'
  | [_] => rfl
  | a :: b :: L =>
    exfalso
    rw [h] at h1 h2
    have hab := List.rel_of_pairwise_cons h1 (List.mem_cons_self (a := b))
    have hmem : ∀ y ∈ a :: b :: L, IsEnd W y ∧ isMaxEnd W y = true := fun y hy => by
      have := h2 hy
      rwa [List.nil_append, List.mem_filter, mem_allEnds_iff_isEnd] at this
    obtain ⟨ha, -⟩ := hmem a (by simp)
    obtain ⟨hb, hmax⟩ := hmem b (by simp)
    simp only [onOrbit, ← exit_of_isMaxEnd hb hmax, mem_orbit_iff_leads hsl ha,
      Bool.or_eq_false_iff, decide_eq_false_iff_not] at hab
    exact (leads_of_passes hsl hb hz (hpass a ha) (hpass b hb)).elim hab.1 hab.2

/-- **The diagram of a word**: a word of pieces that leads to a line of two opposite directions and
has no circles is the word of a marked sliced diagram. -/
theorem exists_diagram (hw : IsMarkedWord w) (hf : IsCircleFree id w) (hp : IsPlain w) :
    ∃ D : MarkedSlicedDiagram, D.pieces = w := by
  have hd := isRowDiagram_rowsBelow hw
  refine ⟨⟨_, _, ⟨hd.sliced, hd.one_turn⟩, hd.oriented, length_leaders hw hf⟩, ?_⟩
  have h := (rowsBelow_spec (lineAfter_append_lastPiece hw)).2.2.2 fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hp x hx
    · rw [List.mem_singleton.1 hx]
      exact fun _ => rfl
  exact (List.append_inj' ((map_pieceOfRow_eq _).symm.trans h) rfl).1

end Published2.Links.BridgeMove

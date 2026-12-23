/-
The steps of the movie of an annulus keep the old crossings.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedMoveSound
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedSlides
import Canon.Lemmas.FoamCategories.Kirby.Moves.MarkedWindows
import Canon.Lemmas.FoamCategories.Kirby.TurnRowParts

/-!
# Windows with marked crossings

In each step of the movie of an annulus the words of three consecutive stages change by moves.  The
crossings of old parallels are marked, and the complexes before and after the step are homotopy
equivalent by maps that keep them and the points at their corners: before and after the step all
turnbacks can be brought below the same crossings, which then cancel.

## Main definitions

* `FoamCat.markedLayer`, `FoamCat.annulusWindow`: the words of a layer and of a window.

## Main results

* `FoamCat.markedLayer_slide`: the junction above a cabled crossing goes below it.
* `FoamCat.WordMove.cancel`: crossings on top of two words cancel.
* `FoamCat.markedMove_window`, `FoamCat.exists_spotEquiv_window`: the steps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece
open MarkedWord (plain)

variable {r a : ℕ}

/-- A cabled layer whose segments have the multiplicities `μ`.  The crossings of old parallels are
marked, of which there are `b` for each component. -/
def markedLayer (a : ℕ) (b : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (l : TangleLayer r) (j : ℕ) :
    MarkedWord :=
  match l with
  | (pw, .inr (.inr (.inr (x, y, o))), _) =>
    (markedGrid o (strandMarks a x (b x.1) (μ (j, pw.length)))
      (strandMarks a y (b y.1) (μ (j, pw.length + 1)))).move
        ((List.range pw.length).map fun s => μ (j, s)).sum
  | _ => plain (layerStage μ l j).word

/-! ### Cancelling crossings -/

/-- Moves of marked words are moves of the words without the marks. -/
theorem MarkedMove.wordMove {n : ℕ} {W W' : MarkedWord} (h : MarkedMove n W W') :
    WordMove n W.word W'.word := by
  induction h with
  | plain h => rwa [MarkedWord.word_plain, MarkedWord.word_plain]
  | right t i o ht h => exact .exchange t (.cross i o) h
  | @left n t i o ht h h' =>
    obtain ⟨t', rfl⟩ : ∃ t' : PlanarPiece, t = t'.move (i + 2) := by
      rcases t with a | a | ⟨a, o'⟩
      · exact ⟨.cup (a - (i + 2)), congrArg PlanarPiece.cup (Nat.add_sub_of_le h).symm⟩
      · exact ⟨.cap (a - (i + 2)), congrArg PlanarPiece.cap (Nat.add_sub_of_le h).symm⟩
      · exact absurd ht (by simp [PlanarPiece.crossings])
    rw [place_move, ins_move, Nat.add_assoc] at h'
    exact (WordMove.exchange (.cross i o) t' h').symm
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cons p hp _ ih => exact .cons p.1 hp ih
  | append V _ ih => simpa using ih.append V.word

/-- A word of crossings is undone by a word above it. -/
theorem exists_wordMove_nil {n : ℕ} : ∀ {w : List PlanarPiece}, IsCrossingWord n w →
    ∃ w', WordMove n (w ++ w') []
  | [], _ => ⟨[], .refl _ _⟩
  | p :: w, h => by
    obtain ⟨i, o, hi, rfl⟩ := h p List.mem_cons_self
    obtain ⟨w', hw'⟩ := exists_wordMove_nil fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨w' ++ [.cup (i + 2), .cross (i + 1) o, .cap i], ?_⟩
    have h₁ := (WordMove.cons (.cross i o) (by simp only [place, ins]; omega) hw').append
      [.cup (i + 2), .cross (i + 1) o, .cap i]
    have h₂ := (WordMove.exchange (n := n) (.cross i o) (.cup 0)
      (by simp only [place, ins]; omega)).append [.cross (i + 1) o, .cap i]
    have h₃ := WordMove.cons (n := n) (.cup (i + 2)) (by simp only [place, ins]; omega)
      (WordMove.pairCap (i := i) (j := i + 1) o (Or.inr rfl)
        (by simp only [PlanarPiece.after]; omega) (by simp only [PlanarPiece.after]; omega))
    have h₄ := WordMove.zigzag (n := n) (i := i + 1) (j := i + 2) (Or.inr rfl) (by omega) (by omega)
    simpa using h₁.trans (h₂.trans (h₃.trans h₄))

/-- **Crossings on top of two words cancel.** -/
theorem WordMove.cancel {n : ℕ} {S S' w : List PlanarPiece} (hS : Fits n S) (hS' : Fits n S')
    (hw : IsCrossingWord (wordAfter n S) w) (hw' : wordAfter n S' = wordAfter n S)
    (h : WordMove n (S ++ w) (S' ++ w)) : WordMove n S S' := by
  obtain ⟨w', hw''⟩ := exists_wordMove_nil hw
  have h₁ := WordMove.append_left hS hw''
  have h₂ := WordMove.append_left hS' (hw'.symm ▸ hw'')
  simp only [List.append_nil, ← List.append_assoc] at h₁ h₂
  exact h₁.symm.trans ((h.append w').trans h₂)

/-! ### Layers -/

/-- The segments of a layer have the multiplicities of their components, or two more on the
component `i`. -/
abbrev IsGrownLayer (b : Option (Fin r) → ℕ) (i : Fin r) (l : TangleLayer r) (j : ℕ)
    (μ : ℕ × ℕ → ℕ) : Prop :=
  ∀ t σ, (layerSegments l j)[t]? = some σ → IsGrown b i σ.strand.1 (μ (j, t))

/-- The junction below a layer whose segments have the multiplicities `ν`, from those of `μ`. -/
abbrev lowerRow (a : ℕ) (l : TangleLayer r) (j : ℕ) (μ ν : ℕ × ℕ → ℕ) : List PlanarPiece :=
  rowWord a (l.dom TangleStrand.reverse PEmpty.elim) ((bottomSlots l).map fun t => μ (j, t))
    ((bottomSlots l).map fun t => ν (j, t))

/-- The junction above a layer whose segments have the multiplicities `μ`, to those of `ν`. -/
abbrev upperRow (a : ℕ) (l : TangleLayer r) (j : ℕ) (μ ν : ℕ × ℕ → ℕ) : List PlanarPiece :=
  rowWord a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map fun t => μ (j, t))
    ((topSlots l).map fun t => ν (j, t))

section Layer

variable {pw qw : List (TangleStrand r)} {x y : TangleStrand r} {o : Bool}
  {b : Option (Fin r) → ℕ} {i : Fin r} {μ ν : ℕ × ℕ → ℕ} {j : ℕ} {l : TangleLayer r}

theorem IsGrownLayer.forall₂ (hμ : IsGrownLayer b i l j μ) :
    List.Forall₂ (fun x A => IsGrown b i x.1 A) (l.dom TangleStrand.reverse PEmpty.elim)
        ((bottomSlots l).map fun t => μ (j, t)) ∧
      List.Forall₂ (fun x A => IsGrown b i x.1 A) (l.cod TangleStrand.reverse PEmpty.elim)
        ((topSlots l).map fun t => μ (j, t)) := by
  have h : ∀ t c, ((layerSegments l j)[t]?).map (fun σ => σ.strand.1) = some c →
      IsGrown b i c (μ (j, t)) := fun t c ht => by
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact hμ t σ hσ
  exact ⟨forall₂_slots h (map_bottomSlots l j), forall₂_slots h (map_topSlots l j)⟩

/-- A row above a crossing gives the multiplicities of the layer. -/
theorem exists_isGrownLayer (hl : l = (pw, .inr (.inr (.inr (x, y, o))), qw)) (j : ℕ) {C : List ℕ}
    (hC : List.Forall₂ (fun x A => IsGrown b i x.1 A) (l.cod TangleStrand.reverse PEmpty.elim) C) :
    ∃ ν : ℕ × ℕ → ℕ, IsGrownLayer b i l j ν ∧ (topSlots l).map (fun t => ν (j, t)) = C := by
  have hS : (topSlots l).Nodup := by
    simp only [hl, topSlots, List.nodup_append]
    refine ⟨⟨List.nodup_range, by simp, ?_⟩, List.nodup_range', ?_⟩
    all_goals
      intro a ha b hb
      simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_range'_1] at ha hb
      omega
  have hlen : C.length = (topSlots l).length := by
    have := congrArg List.length (map_topSlots l j)
    rw [List.length_map, List.length_map] at this
    rw [this, hC.length_eq]
  refine ⟨fun s => (C[(topSlots l).idxOf s.2]?).getD 0, fun t σ hσ => ?_, ?_⟩
  · have ht : t ∈ topSlots l := by
      have h := (List.getElem?_eq_some_iff.1 hσ).1
      rw [← List.length_map (f := Segment.strand), map_strand_layerSegments, hl] at h
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      simp only [hl, topSlots, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_range'_1]
      omega
    have hP : (topSlots l)[(topSlots l).idxOf t]? = some t := List.getElem?_idxOf ht
    obtain ⟨x', hx', e⟩ := map_slot_eq (map_topSlots l j) hP
    have hc := List.getElem?_eq_getElem (hlen ▸ List.idxOf_lt_length_of_mem ht :
      (topSlots l).idxOf t < C.length)
    obtain ⟨x'', hx'', hg⟩ := exists_getElem?_of_forall₂ hC hc
    obtain rfl : x' = x'' := Option.some_injective _ (hx'.symm.trans hx'')
    rw [hσ, Option.map_some, Option.some.injEq] at e
    simpa [e, hc] using hg
  · refine List.ext_getElem (by simp [hlen]) fun P h h' => ?_
    simp [hS.idxOf_getElem, h']

/-- The multiplicity of a segment, for junctions at the place `a`. -/
theorem IsGrownLayer.eq_or_eq (hμ : IsGrownLayer b i l j μ) (ha : a ≤ b (some i)) {t : ℕ}
    {z : TangleStrand r} (ht : ((layerSegments l j).map Segment.strand)[t]? = some z) :
    μ (j, t) = b z.1 ∨ μ (j, t) = b z.1 + 2 ∧ a ≤ b z.1 := by
  rw [List.getElem?_map] at ht
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 ht
  exact (hμ t σ hσ).imp_right fun ⟨h, h'⟩ => ⟨h', h ▸ ha⟩

/-- The crossings of a cabled crossing, without the marks. -/
theorem word_markedLayer_cross (hl : l = (pw, .inr (.inr (.inr (x, y, o))), qw))
    (hμ : IsGrownLayer b i l j μ) : (markedLayer a b μ l j).word =
      (grid o (μ (j, pw.length)) (μ (j, pw.length + 1))).map
        (PlanarPiece.move ((List.range pw.length).map fun s => μ (j, s)).sum) := by
  have hs : (layerSegments l j).map Segment.strand = pw ++ [x, y] ++ qw := by
    rw [map_strand_layerSegments, hl]
  have hx := hμ.eq_or_eq (Nat.zero_le _) (t := pw.length) (z := x) (by simp [hs])
  have hy := hμ.eq_or_eq (Nat.zero_le _) (t := pw.length + 1) (z := y) (by simp [hs])
  rw [hl, markedLayer, MarkedWord.word_move, word_markedGrid,
    length_strandMarks _ _ (hx.imp_right And.left), length_strandMarks _ _ (hy.imp_right And.left)]

theorem word_markedLayer (hμ : IsGrownLayer b i l j μ) :
    (markedLayer a b μ l j).word = (layerStage μ l j).word := by
  by_cases hl : ∃ pw x y o qw, l = (pw, .inr (.inr (.inr (x, y, o))), qw)
  · obtain ⟨pw, x, y, o, qw, hl⟩ := hl
    have hlen : ∀ t < pw.length + 2, (((layerSegments l j)[t]?).elim [] fun σ =>
        parallelStrands (μ (j, t)) σ.strand).length = μ (j, t) := fun t ht =>
      length_layerParallels (by
        rw [← List.length_map (f := Segment.strand), map_strand_layerSegments, hl]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega)
    rw [word_markedLayer_cross hl hμ]
    subst hl
    show _ = (cableLayer _ _).map PlanarPiece.ofLayer
    have hr : ∀ t ∈ List.range pw.length, t < pw.length + 2 := fun t ht =>
      (List.mem_range.1 ht).trans_le (Nat.le_add_right _ 2)
    rw [map_ofLayer_cableLayer_cross, hlen _ (by omega), hlen _ (by omega), leftCount,
      List.map_congr_left fun t ht => hlen t (hr t ht)]
  · obtain ⟨pw, piece, qw⟩ := l
    rcases piece with f | x | x | ⟨x, y, o⟩
    exacts [f.elim, MarkedWord.word_plain _, MarkedWord.word_plain _,
      absurd ⟨pw, x, y, o, qw, rfl⟩ hl]

theorem isCrossingWord_markedLayer (hl : l = (pw, .inr (.inr (.inr (x, y, o))), qw))
    (hμ : IsGrownLayer b i l j μ) :
    IsCrossingWord ((bottomSlots l).map fun t => μ (j, t)).sum (markedLayer a b μ l j).word := by
  rw [word_markedLayer_cross hl hμ, hl]
  convert (isCrossingWord_grid o (μ (j, pw.length)) (μ (j, pw.length + 1))).move
    ((List.range pw.length).map fun s => μ (j, s)).sum
      ((List.range' (pw.length + 2) qw.length).map fun s => μ (j, s)).sum using 1
  simp [bottomSlots, Nat.add_assoc]

/-- **The junction above a cabled crossing goes below it**, and the old crossings only pass
turnbacks. -/
theorem markedLayer_slide (hl : l = (pw, .inr (.inr (.inr (x, y, o))), qw)) (ha : a ≤ b (some i))
    (hμ : IsGrownLayer b i l j μ) (hν : IsGrownLayer b i l j ν) :
    MarkedMove ((bottomSlots l).map fun t => μ (j, t)).sum
      (markedLayer a b μ l j ++ plain (upperRow a l j μ ν))
      (plain (lowerRow a l j μ ν) ++ markedLayer a b ν l j) := by
  have hrow := isRow_of_isGrown ha hμ.forall₂.1 hν.forall₂.1
  have hs : (layerSegments l j).map Segment.strand = pw ++ [x, y] ++ qw := by
    rw [map_strand_layerSegments, hl]
  have hx : ((layerSegments l j).map Segment.strand)[pw.length]? = some x := by simp [hs]
  have hy : ((layerSegments l j).map Segment.strand)[pw.length + 1]? = some y := by simp [hs]
  have hb : ∀ ν : ℕ × ℕ → ℕ, (bottomSlots l).map (fun t => ν (j, t)) =
      (List.range pw.length).map (fun t => ν (j, t)) ++ [ν (j, pw.length), ν (j, pw.length + 1)] ++
        (List.range' (pw.length + 2) qw.length).map fun t => ν (j, t) := fun ν => by
    simp [hl, bottomSlots]
  have ht : ∀ ν : ℕ × ℕ → ℕ, (topSlots l).map (fun t => ν (j, t)) =
      (List.range pw.length).map (fun t => ν (j, t)) ++ [ν (j, pw.length + 1), ν (j, pw.length)] ++
        (List.range' (pw.length + 2) qw.length).map fun t => ν (j, t) := fun ν => by
    simp [hl, topSlots]
  rw [hb, hb] at hrow
  rw [lowerRow, upperRow, hb, hb, ht, ht]
  have hx₁ := hμ.eq_or_eq ha hx
  have hx₂ := hν.eq_or_eq ha hx
  have hy₁ := hμ.eq_or_eq ha hy
  have hy₂ := hν.eq_or_eq ha hy
  subst hl
  have h₁ := IsTurnRow.of_append (w := pw ++ [x, y]) (w' := qw) hrow (by simp) (by simp)
  have h₂ := IsTurnRow.of_append (w := pw) (w' := [x, y]) h₁.1 (by simp) (by simp)
  have h := marked_crossing_slide (a := a) o h₂.1 h₁.2 hx₁ hx₂ hy₁ hy₂ x y
  rw [List.sum_append, List.sum_append, List.sum_cons, List.sum_singleton]
  exact h

end Layer

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r)

/-- The word of the window around the layer `l` when the annulus has reached on to `q` segments. -/
def annulusWindow (a q : ℕ) (l : TangleLayer r) (j : ℕ) : MarkedWord :=
  plain (annulusRow M m i a q j) ++ markedLayer a (cableBase m) (M.reachedMultiplicity m i q) l j ++
    plain (annulusRow M m i a q (j + 1))

theorem isGrownLayer_reached (q : ℕ) {j : ℕ} {l : TangleLayer r} (hl : T.layers[j]? = some l) :
    IsGrownLayer (cableBase m) i l j (M.reachedMultiplicity m i q) := fun t σ hσ =>
  M.isGrown_reached m i q (j, t) σ (segmentAt_eq_some.2 ⟨l, hl, hσ⟩)

/-- It is the word of three stages of the movie. -/
theorem word_annulusWindow {q j : ℕ} {l : TangleLayer r} (hl : T.layers[j]? = some l) :
    (annulusWindow M m i a q l j).word = annulusRow M m i a q j ++
      (layerStage (M.reachedMultiplicity m i q) l j).word ++ annulusRow M m i a q (j + 1) := by
  rw [← word_markedLayer (isGrownLayer_reached M m i q hl), annulusWindow, MarkedWord.word,
    List.map_append, List.map_append, ← MarkedWord.word, ← MarkedWord.word, ← MarkedWord.word,
    MarkedWord.word_plain, MarkedWord.word_plain]

/-- A junction of the movie consists of two rows. -/
theorem exists_annulusRow {q j : ℕ} (hq : q ≤ (M.path i).length) (hj : j ≤ T.layers.length) :
    ∃ B, List.Forall₂ (fun x A => IsGrown (cableBase m) i x.1 A) (levelWord u T.layers j) B ∧
      annulusRow M m i a q j = rowWord a (levelWord u T.layers j)
        (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j) B ++
          rowWord a (levelWord u T.layers j) B
            (aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j) := by
  have hD := forall₂_below (u := u) (M.isGrown_reached m i q) hj
  have h2 := M.one_lt_length_path i
  obtain ⟨-, d, hx⟩ := M.exists_point_strand i
  by_cases h : j = (M.point i).1 ∧ (q = 0 ∨ q = (M.path i).length)
  · obtain ⟨rfl, hq'⟩ := h
    have hA := (rows_reached M m i hq' hj).1
    have hU := marked_rows_eq M m i hq'
    rcases hq' with rfl | rfl
    · refine ⟨_, forall₂_set hD hx (y := m i + 2) (Or.inr ⟨rfl, rfl⟩), ?_⟩
      rw [← hU, rowWord_circle M (by simpa using hA)]
      simp [annulusRow, markedWord]
    · refine ⟨_, forall₂_set hD hx (y := m i) (Or.inl rfl), ?_⟩
      rw [if_neg (by omega)] at hA
      rw [← hU, rowWord_gap M hA]
      simp [annulusRow, markedWord, show M.path i ≠ [] by rintro h; simp [h] at h2]
  · refine ⟨_, hD, ?_⟩
    rw [rowWord_self, List.nil_append, annulusRow]
    split_ifs with h'
    · rw [markedWord, if_neg fun h₀ => h ⟨h', Or.inl h₀⟩,
        if_neg fun h₀ => h ⟨h', Or.inr (le_antisymm hq h₀)⟩]
    · rfl

/-- The junctions of a window around a crossing go below it. -/
theorem exists_markedMove_window (ha : a ≤ m i) {q j : ℕ} (hq : q ≤ (M.path i).length)
    {l : TangleLayer r} (hl : T.layers[j]? = some l) {pw qw : List (TangleStrand r)}
    {x y : TangleStrand r} {o : Bool} (hc : l = (pw, .inr (.inr (.inr (x, y, o))), qw))
    {γ : ℕ × ℕ → ℕ} (hγ : IsGrownLayer (cableBase m) i l j γ)
    (hC : (topSlots l).map (fun t => γ (j, t)) =
      aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) (j + 1)) {n : ℕ}
    (hn : n = (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j).sum) :
    ∃ S, Fits n S ∧ wordAfter n S = ((bottomSlots l).map fun t => γ (j, t)).sum ∧
      MarkedMove n (annulusWindow M m i a q l j)
        (plain S ++ markedLayer a (cableBase m) γ l j) := by
  have hjl := (List.getElem?_eq_some_iff.1 hl).1
  have hμ := isGrownLayer_reached M m i q hl
  have eW : levelWord u T.layers j = l.dom TangleStrand.reverse PEmpty.elim :=
    (levelWord_eq T.isPath).1 j l hl
  have eW' : levelWord u T.layers (j + 1) = l.cod TangleStrand.reverse PEmpty.elim := by
    simp [levelWord, hl]
  have eU : aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j =
      (bottomSlots l).map fun t => M.reachedMultiplicity m i q (j, t) := by
    simp [aboveMultiplicities, hl]
  have eD : belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) (j + 1) =
      (topSlots l).map fun t => M.reachedMultiplicity m i q (j, t) := by
    simp [belowMultiplicities, hl]
  have hD := forall₂_below (u := u) (M.isGrown_reached m i q) hjl.le
  obtain ⟨B, hB, e⟩ := exists_annulusRow M m i (a := a) hq hjl.le
  obtain ⟨B', hB', e'⟩ := exists_annulusRow M m i (a := a) hq (Nat.succ_le_of_lt hjl)
  rw [eW] at hD hB
  rw [eW'] at hB'
  obtain ⟨β, hβ, rfl⟩ := exists_isGrownLayer hc j hB'
  rw [eW, eU] at e
  rw [eW', eD, ← hC] at e'
  obtain ⟨f₁, g₁⟩ := hn ▸ fits_rowWord (isRow_of_isGrown ha hD hB)
  obtain ⟨f₂, g₂⟩ := fits_rowWord (isRow_of_isGrown ha hB hμ.forall₂.1)
  obtain ⟨f₃, g₃⟩ := fits_rowWord (isRow_of_isGrown ha hμ.forall₂.1 hβ.forall₂.1)
  obtain ⟨f₄, g₄⟩ := fits_rowWord (isRow_of_isGrown ha hβ.forall₂.1 hγ.forall₂.1)
  have f : Fits n (annulusRow M m i a q j) := by
    rw [e, fits_append, g₁]
    exact ⟨f₁, f₂⟩
  have g : wordAfter n (annulusRow M m i a q j) =
      ((bottomSlots l).map fun t => M.reachedMultiplicity m i q (j, t)).sum := by
    rw [e, wordAfter_append, g₁, g₂]
  have h₁ := (markedLayer_slide hc ha hμ hβ).append (plain (upperRow a l j β γ))
  have h₂ := MarkedMove.append_left (n := ((bottomSlots l).map fun t =>
    M.reachedMultiplicity m i q (j, t)).sum)
      (U := plain (lowerRow a l j (M.reachedMultiplicity m i q) β))
      (by rwa [MarkedWord.word_plain]) (by
        rw [MarkedWord.word_plain, g₃]
        exact markedLayer_slide hc ha hβ hγ)
  refine ⟨annulusRow M m i a q j ++ (lowerRow a l j (M.reachedMultiplicity m i q) β ++
    lowerRow a l j β γ), ?_, ?_, ?_⟩
  · rw [fits_append, fits_append, g, g₃]
    exact ⟨f, f₃, f₄⟩
  · rw [wordAfter_append, wordAfter_append, g, g₃, g₄]
  · rw [List.append_assoc, List.append_assoc] at h₁
    have h := MarkedMove.append_left (U := plain (annulusRow M m i a q j))
      (by rwa [MarkedWord.word_plain]) (by
        rw [MarkedWord.word_plain, g]
        exact h₁.trans h₂)
    simpa only [annulusWindow, e', plain, List.map_append, List.append_assoc] using h

/-- **In each step of the movie** no old crossing takes part in a move. -/
theorem markedMove_window (ha : a ≤ m i) {p : ℕ} (hp : p < (M.path i).length)
    {l : TangleLayer r} {j : ℕ} (hj : j = ((M.path i)[p]).1) (hl : T.layers[j]? = some l) {n : ℕ}
    (hn : n = (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i p) j).sum) :
    MarkedMove n (annulusWindow M m i a p l j) (annulusWindow M m i a (p + 1) l j) := by
  have h := hn ▸ wordMove_window M m i ha hp hj hl
  by_cases hc : ∃ pw x y o qw, l = (pw, .inr (.inr (.inr (x, y, o))), qw)
  · obtain ⟨pw, x, y, o, qw, hc⟩ := hc
    obtain ⟨hA, hC, -⟩ := M.isStepWord_level m i ℤ ha hp hj hl
    have hU := forall₂_above (j := j + 1) T.isPath (M.isGrown_reached m i p)
    rw [show levelWord u T.layers (j + 1) = l.cod TangleStrand.reverse PEmpty.elim by
      simp [levelWord, hl]] at hU
    obtain ⟨γ, hγ, e⟩ := exists_isGrownLayer hc j hU
    obtain ⟨S, f, g, hS⟩ := exists_markedMove_window M m i ha hp.le hl hc hγ e hn
    obtain ⟨S', f', g', hS'⟩ := exists_markedMove_window M m i (q := p + 1) ha hp hl hc hγ
      (e.trans hC.symm) (hn.trans (congrArg List.sum hA.symm))
    rw [← word_annulusWindow M m i hl, ← word_annulusWindow M m i hl] at h
    have h₁ := hS.wordMove.symm.trans (h.trans hS'.wordMove)
    rw [MarkedWord.word, MarkedWord.word, List.map_append, List.map_append, ← MarkedWord.word,
      ← MarkedWord.word, ← MarkedWord.word, MarkedWord.word_plain, MarkedWord.word_plain] at h₁
    exact hS.trans (((MarkedMove.plain (WordMove.cancel f f'
      (g.symm ▸ isCrossingWord_markedLayer hc hγ) (g'.trans g.symm) h₁)).append _).trans hS'.symm)
  · have e : ∀ μ, markedLayer a (cableBase m) μ l j = plain (layerStage μ l j).word := by
      obtain ⟨pw, piece, qw⟩ := l
      rcases piece with f | x | x | ⟨x, y, o⟩
      exacts [f.elim, fun _ => rfl, fun _ => rfl, absurd ⟨pw, x, y, o, qw, rfl⟩ hc]
    have h' := MarkedMove.plain h
    simpa only [annulusWindow, e, plain, List.map_append] using h'

variable (k : Type) [CommRing k]

/-- **Each step of the movie keeps the old crossings** and the points at their corners. -/
theorem exists_spotEquiv_window (ha : a ≤ m i) {p : ℕ} (hp : p < (M.path i).length)
    {l : TangleLayer r} {j : ℕ} (hj : j = ((M.path i)[p]).1) (hl : T.layers[j]? = some l)
    {n : ℕ} (hn : n = (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i p)
      j).sum) :
    ∃ d : ℤ, (wordCrossings (annulusWindow M m i a p l j).word : ℤ) =
        wordCrossings (annulusWindow M m i a (p + 1) l j).word + 2 * d ∧ ∀ h q : ℤ,
      SpotEquiv False
        (fun s => (markSpot k n (annulusWindow M m i a p l j).word
          (annulusWindow M m i a p l j).marks s).shift h q)
        fun s => (markSpot k n (annulusWindow M m i a (p + 1) l j).word
          (annulusWindow M m i a (p + 1) l j).marks s).shift (h + d) (q + d) :=
  ((markedMove_window M m i ha hp hj hl hn).exists_spotEquiv k).2

end FoamCat

end

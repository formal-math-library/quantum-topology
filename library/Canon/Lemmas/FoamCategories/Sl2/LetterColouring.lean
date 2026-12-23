/-
The colourings of the resolutions of one factor of a link diagram, read on uprights.
-/
import Canon.FoamCategories.Sl2.LinkDiagram
import Canon.Lemmas.FoamCategories.Sl2.Resolution
import Canon.Lemmas.FoamCategories.Sl2.LadderMoveColouring
import Canon.Lemmas.FoamCategories.Sl2.SmoothedLines

/-!
# Colourings of the resolutions of a letter

A block of a composite is a ladder of at most one rung or one of the two webs of a crossing of
uprights labelled `1`.  With given colourings of its two ends such a web has at most one
colouring, and it has one exactly when the ends agree away from its node and the pigments on the
uprights labelled `1` alternate along the smoothed piece of the letter.

## Main definitions

* `FoamCat.Sl2.lineBits`: the pigments on the uprights labelled `1`, as a list.

## Main results

* `FoamCat.Sl2.nonempty_ladderBlock_iff`, `FoamCat.Sl2.nonempty_crossingBlock_iff`: the colourings
  of the two kinds of blocks.
* `FoamCat.Sl2.subsingleton_blockPaths`: there is at most one.
-/

open Diagram PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The uprights labelled `1`, from the left. -/
def oneUprights (μ : Labels m) : List (Fin m) :=
  (List.finRange m).filter fun s => μ s = 1

/-- The second pigment on the uprights labelled `1`, from the left. -/
def lineBits (μ : Labels m) (R : Colouring m) : List Bool :=
  (oneUprights μ).map (R true)

/-- The uprights at a node in their order, with those to the left and to the right. -/
theorem finRange_split (i : Fin (m - 1)) :
    List.finRange m = (List.finRange m).take i ++
      [lo i, hi i] ++ (List.finRange m).drop ((i : ℕ) + 2) := by
  conv_lhs => rw [← List.take_append_drop i (List.finRange m)]
  rw [List.append_assoc]
  congr 1
  have h₁ : (i : ℕ) < (List.finRange m).length := by simp; omega
  have h₂ : (i : ℕ) + 1 < (List.finRange m).length := by simp; omega
  rw [List.drop_eq_getElem_cons h₁, List.drop_eq_getElem_cons h₂]
  simp [lo, hi]

/-- An upright to the left or to the right of a node is none of its two. -/
theorem ne_of_mem_side {i : Fin (m - 1)} {s : Fin m}
    (h : s ∈ (List.finRange m).take i ∨ s ∈ (List.finRange m).drop ((i : ℕ) + 2)) :
    s ≠ lo i ∧ s ≠ hi i := by
  have hnd : ((List.finRange m).take i ++ [lo i, hi i] ++
      (List.finRange m).drop ((i : ℕ) + 2)).Nodup := finRange_split i ▸ List.nodup_finRange m
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨-, -, h₁⟩, -, h₂⟩ := hnd
  rcases h with h | h
  · exact ⟨h₁ s h _ (by simp), h₁ s h _ (by simp)⟩
  · exact ⟨fun e => h₂ (lo i) (by simp) s h e.symm, fun e => h₂ (hi i) (by simp) s h e.symm⟩

/-- The uprights labelled `1` to the left of a node. -/
def onesLeft (i : Fin (m - 1)) (μ : Labels m) : List (Fin m) :=
  ((List.finRange m).take i).filter fun s => μ s = 1

/-- The uprights labelled `1` to the right of a node. -/
def onesRight (i : Fin (m - 1)) (μ : Labels m) : List (Fin m) :=
  ((List.finRange m).drop ((i : ℕ) + 2)).filter fun s => μ s = 1

/-- The uprights labelled `1` at a node. -/
def onesMid (i : Fin (m - 1)) (μ : Labels m) : List (Fin m) :=
  [lo i, hi i].filter fun s => μ s = 1

/-- The uprights labelled `1`, cut at a node. -/
theorem ones_split (i : Fin (m - 1)) (μ : Labels m) :
    oneUprights μ = onesLeft i μ ++ onesMid i μ ++ onesRight i μ := by
  conv_lhs => rw [oneUprights, finRange_split i]
  simp only [List.filter_append, onesLeft, onesMid, onesRight]

/-- The pigments on the uprights labelled `1`, cut at a node. -/
theorem lineBits_split (i : Fin (m - 1)) (μ : Labels m) (R : Colouring m) :
    lineBits μ R = (onesLeft i μ).map (R true) ++ (onesMid i μ).map (R true) ++
      (onesRight i μ).map (R true) := by
  rw [lineBits, ones_split i, List.map_append, List.map_append]

variable {L : Letter m} {μ μ' : Labels m}

/-- A letter changes only the labels of its two uprights. -/
theorem labels_away (hL : L.act (some μ) = some μ') {s : Fin m} (h₁ : s ≠ L.step.left)
    (h₂ : s ≠ L.step.right) : μ' s = μ s := by
  cases L with
  | rung l =>
    simp only [Letter.act, Rung.act] at hL
    split_ifs at hL
    obtain rfl := Option.some.inj hL
    simp only [Letter.step] at h₁ h₂
    have hst : (s ≠ l.step.source) ∧ s ≠ l.step.target := by
      unfold Step.source Step.target
      split_ifs <;> exact ⟨by assumption, by assumption⟩
    rw [Function.update_of_ne hst.2, Function.update_of_ne hst.1]
  | crossing a =>
    simp only [Letter.act, Option.map_some, Option.some.injEq] at hL
    subst hL
    simp only [Letter.step] at h₁ h₂
    simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Away from a letter the uprights labelled `1` are kept. -/
theorem ones_away (hL : L.act (some μ) = some μ') :
    onesLeft L.step.2 μ' = onesLeft L.step.2 μ ∧
      onesRight L.step.2 μ' = onesRight L.step.2 μ := by
  constructor <;> refine List.filter_congr fun s hs => ?_
  · rw [labels_away hL (ne_of_mem_side (Or.inl hs)).1 (ne_of_mem_side (Or.inl hs)).2]
  · rw [labels_away hL (ne_of_mem_side (Or.inr hs)).1 (ne_of_mem_side (Or.inr hs)).2]

/-- The row of a letter, by the uprights labelled `1`. -/
theorem row_eq : L.row μ μ' = List.replicate (onesLeft L.step.2 μ).length .id ++ L.piece μ μ' ++
    List.replicate (onesRight L.step.2 μ).length .id := by
  simp only [Letter.row, onesLeft, onesRight, List.ofFn_eq_map, ← List.map_take, ← List.map_drop,
    List.count_eq_countP, List.countP_map, Step.left, Step.right]
  simp only [List.countP_eq_length_filter, Function.comp_def]
  congr!

/-- The bits of the pigments on the uprights labelled `1` at a node. -/
def midBits (p : Colouring.Local) : List Bool :=
  ([false, true].filter fun h => Colouring.localCount p h = 1).map (p true)

/-- The piece of a letter without crossing, from the bits above and below. -/
def plainPiece (p q : Colouring.Local) : List Elementary :=
  match (midBits q).length, (midBits p).length with
  | 2, 0 => [.max]
  | 0, 2 => [.min]
  | 1, 1 => [.id]
  | _, _ => []

/-- Whether bits alternate along a row is decidable, piece by piece. -/
instance instDecidableRowFlips : ∀ (s : List Elementary) (σ : ℕ → Bool) (t b : List Bool),
    Decidable (RowFlips s σ t b)
  | [], _, t, b => inferInstanceAs (Decidable (t = [] ∧ b = []))
  | e :: s, σ, t, b =>
    haveI := instDecidableRowFlips s (fun n => σ ((if e.isCross then 1 else 0) + n))
      (t.drop (e.ends true)) (b.drop (e.ends false))
    inferInstanceAs (Decidable (_ ∧ _))

/-- One rung on the bits of its two uprights. -/
theorem localRung_iff_rowFlips : ∀ (b : Bool) (r : Fin 3) (p q : Colouring.Local), r ≠ 0 →
    Colouring.localCount p (!b) = Colouring.localCount q (!b) + r →
    Colouring.localCount p b + r = Colouring.localCount q b → ∀ t,
    (Colouring.LocalRung b r p q ↔
      RowFlips (plainPiece p q) (fun _ => t) (midBits p) (midBits q)) := by decide +kernel

/-- Two uprights with equal labels `0` or `2`. -/
theorem eq_iff_rowFlips : ∀ (p q : Colouring.Local),
    (∀ h, Colouring.localCount p h = Colouring.localCount q h ∧
      Colouring.localCount p h = Colouring.localCount p false ∧ Colouring.localCount p h ≠ 1) →
    ∀ t : Bool,
    (p = q ↔ RowFlips (plainPiece p q) (fun _ => t) (midBits p) (midBits q)) := by decide +kernel

/-- The colouring between the two rungs of a horizontally smoothed crossing. -/
def fullLeft : Colouring.Local := fun _ h => !h

/-- A smoothed crossing on the bits of its two uprights. -/
theorem cross_iff_rowFlips : ∀ (pos t : Bool) (p q : Colouring.Local),
    (∀ h, Colouring.localCount p h = 1) → (∀ h, Colouring.localCount q h = 1) →
    ((if t = pos then Colouring.LocalRung false 1 p fullLeft ∧
        Colouring.LocalRung true 1 fullLeft q else p = q) ↔
      RowFlips [if pos = true then .crossPos else .crossNeg] (fun _ => t) (midBits p)
        (midBits q)) := by decide +kernel

/-- Between the two rungs of a smoothed crossing both pigments are on the left. -/
theorem eq_fullLeft : ∀ (x q : Colouring.Local), (∀ h, Colouring.localCount q h = 1) →
    Colouring.LocalRung true 1 x q → x = fullLeft := by decide +kernel

/-- Bits at a node with given labels. -/
theorem map_onesMid {R : Colouring m} (hR : HasLabels R μ) (i : Fin (m - 1)) :
    (onesMid i μ).map (R true) = midBits (Colouring.localPart i R) := by
  have h : ∀ b, Colouring.localCount (Colouring.localPart i R) b =
      (μ (if b = true then hi i else lo i) : ℕ) := fun b => Colouring.localCount_of_count (hR _)
  have h₀ := h false
  have h₁ := h true
  simp only [Bool.false_eq_true, if_false, if_true] at h₀ h₁
  simp only [onesMid, midBits, List.filter_cons, List.filter_nil, h₀, h₁, Fin.ext_iff]
  by_cases e₀ : (μ (lo i) : ℕ) = 1 <;> by_cases e₁ : (μ (hi i) : ℕ) = 1 <;>
    simp [e₀, e₁, Colouring.localPart]

variable {A B : Colouring m}

/-- Colourings with equal labels at an upright agree there when their bits do. -/
theorem apply_eq_of_hasLabels {ν ν' : Labels m} (hA : HasLabels A ν) (hB : HasLabels B ν')
    {s : Fin m} (hs : ν s = ν' s) (h : ν s = 1 → A true s = B true s) (a : Bool) :
    A a s = B a s := by
  have h₁ := hA s
  have h₂ := hB s
  rw [← hs] at h₂
  revert h h₁ h₂
  simp only [Colouring.count, Colouring.occ]
  generalize ν s = x
  fin_cases x <;> cases a <;> cases A false s <;> cases A true s <;> cases B false s <;>
    cases B true s <;> simp

/-- Agreement away from a letter, in bits. -/
theorem agreeAway_iff (hL : L.act (some μ) = some μ') (hA : HasLabels A μ')
    (hB : HasLabels B μ) :
    Colouring.AgreeAway L.step.2 A B ↔
      (onesLeft L.step.2 μ).map (A true) = (onesLeft L.step.2 μ).map (B true) ∧
        (onesRight L.step.2 μ).map (A true) = (onesRight L.step.2 μ).map (B true) := by
  constructor
  · intro h
    constructor <;> refine List.map_congr_left fun s hs => ?_
    · have := ne_of_mem_side (Or.inl (List.mem_of_mem_filter hs))
      exact h true s this.1 this.2
    · have := ne_of_mem_side (Or.inr (List.mem_of_mem_filter hs))
      exact h true s this.1 this.2
  · rintro ⟨h₁, h₂⟩ a s hlo hhi
    refine apply_eq_of_hasLabels hA hB (labels_away hL hlo hhi) (fun hs => ?_) a
    rw [labels_away hL hlo hhi] at hs
    have hmem : s ∈ oneUprights μ := by simp [oneUprights, hs]
    rw [ones_split L.step.2, List.mem_append, List.mem_append] at hmem
    rcases hmem with (hmem | hmem) | hmem
    · exact List.map_inj_left.1 h₁ s hmem
    · simp only [onesMid, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem.1 with e | e
      · exact absurd e hlo
      · exact absurd e hhi
    · exact List.map_inj_left.1 h₂ s hmem

/-- The bits along a letter, cut at its node. -/
theorem rowFlips_row (hL : L.act (some μ) = some μ') {σ : ℕ → Bool} (hA : HasLabels A μ')
    (hB : HasLabels B μ) (hP : simpleEnds (L.piece μ μ') true = (onesMid L.step.2 μ').length ∧
      simpleEnds (L.piece μ μ') false = (onesMid L.step.2 μ).length) :
    RowFlips (L.row μ μ') σ (lineBits μ' A) (lineBits μ B) ↔
      Colouring.AgreeAway L.step.2 A B ∧ RowFlips (L.piece μ μ') σ
        (midBits (Colouring.localPart L.step.2 A)) (midBits (Colouring.localPart L.step.2 B)) := by
  obtain ⟨e₁, e₂⟩ := ones_away hL
  have hid : ∀ k b, simpleEnds (List.replicate k Elementary.id) b = k := fun k b => by
    simp [simpleEnds, Elementary.ends]
  have h0 : (List.replicate (onesLeft L.step.2 μ).length Elementary.id).countP Elementary.isCross =
      0 := by simp [List.countP_replicate, Elementary.isCross]
  rw [row_eq, lineBits_split L.step.2 μ' A, lineBits_split L.step.2 μ B, e₁, e₂,
    map_onesMid hA, map_onesMid hB, List.append_assoc, List.append_assoc, List.append_assoc,
    rowFlips_append (by simp [hid]) (by simp [hid]),
    rowFlips_append (by rw [hP.1, ← map_onesMid hA, List.length_map])
      (by rw [hP.2, ← map_onesMid hB, List.length_map]),
    rowFlips_replicate, rowFlips_replicate, agreeAway_iff hL hA hB, h0]
  simp only [List.length_map, Nat.zero_add, true_and]
  tauto

/-- The piece of a letter has the uprights labelled `1` at its node as ends. -/
theorem simpleEnds_piece (hL : L.act (some μ) = some μ') :
    simpleEnds (L.piece μ μ') true = (onesMid L.step.2 μ').length ∧
      simpleEnds (L.piece μ μ') false = (onesMid L.step.2 μ).length := by
  have hmid : ∀ ν : Labels m, (onesMid L.step.2 ν).length =
      [ν L.step.left, ν L.step.right].count 1 := fun ν => by
    simp only [onesMid, ← List.countP_eq_length_filter, List.count_eq_countP]
    simp [List.countP_cons, Step.left, Step.right, lo, hi]
  rw [hmid, hmid]
  cases L with
  | rung l =>
    obtain ⟨hsum, hch⟩ : (μ' l.step.left : ℕ) + μ' l.step.right = μ l.step.left + μ l.step.right ∧
        μ' l.step.left ≠ μ l.step.left := by
      have hne : l.step.left ≠ l.step.right := lo_ne_hi l.step.2
      have hpos : 0 < l.label := by cases l <;> simp [Rung.label]
      simp only [Letter.act, Rung.act] at hL
      split_ifs at hL with hc
      obtain rfl := Option.some.inj hL
      rcases Int.units_eq_one_or l.step.1 with e | e <;>
        simp [Step.source, Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide, hne, hne.symm,
          Fin.ext_iff] at hc ⊢ <;> omega
    simp only [Letter.piece, Letter.step]
    revert hsum hch
    generalize μ l.step.left = x, μ l.step.right = y, μ' l.step.left = x', μ' l.step.right = y'
    intro hsum hch
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      simp_all [simpleEnds, Elementary.ends]
  | crossing a =>
    simp only [Letter.act, Option.map_some, Option.some.injEq] at hL
    subst hL
    simp only [Letter.piece, Letter.step, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    generalize μ a.left = x, μ a.right = y
    fin_cases x <;> fin_cases y <;> by_cases e : a.1 = 1 <;>
      simp [simpleEnds, Elementary.ends, e]

/-- The piece of a letter without crossing, in bits. -/
theorem piece_eq_plainPiece (hL : ∀ a, L = .crossing a → ¬(μ a.left = 1 ∧ μ a.right = 1))
    (hA : HasLabels A μ')
    (hB : HasLabels B μ) :
    L.piece μ μ' = plainPiece (Colouring.localPart L.step.2 A)
      (Colouring.localPart L.step.2 B) := by
  have hmid : ∀ (ν : Labels m) (R : Colouring m), HasLabels R ν →
      (midBits (Colouring.localPart L.step.2 R)).length =
        [ν L.step.left, ν L.step.right].count 1 := fun ν R hR => by
    rw [← map_onesMid hR, List.length_map, onesMid, ← List.countP_eq_length_filter,
      List.count_eq_countP]
    simp [List.countP_cons, Step.left, Step.right, lo, hi]
  rw [plainPiece, hmid μ B hB, hmid μ' A hA]
  cases L with
  | rung l =>
    simp only [Letter.piece]
    split <;> simp_all
  | crossing a =>
    have hc := hL a rfl
    simp only [Letter.piece, Letter.step]
    generalize μ a.left = x, μ a.right = y at hc ⊢
    generalize List.count 1 [μ' a.left, μ' a.right] = n
    fin_cases x <;> fin_cases y <;> rcases n with _ | _ | _ | n <;>
      first | exact absurd ⟨rfl, rfl⟩ hc | rfl

variable {t : Bool} {σ : ℕ → Bool}

/-- A single piece reads its smoothing at `0`. -/
theorem rowFlips_congr {s : List Elementary} (hs : s.length ≤ 1) {σ' : ℕ → Bool}
    (h : σ 0 = σ' 0) {x y : List Bool} : RowFlips s σ x y ↔ RowFlips s σ' x y := by
  match s, hs with
  | [], _ => exact Iff.rfl
  | [e], _ => rw [rowFlips_singleton, rowFlips_singleton, h]

/-- The piece of a letter is at most one. -/
theorem length_piece_le : (L.piece μ μ').length ≤ 1 := by
  unfold Letter.piece
  split <;> (try split_ifs) <;> simp

/-- The colourings of one rung. -/
theorem nonempty_single_iff (l : Rung m) :
    Nonempty (ColouredPaths [l] A B) ↔ Colouring.AgreeAway l.step.2 A B ∧
      Colouring.LocalRung (decide (l.step.1 = 1)) l.label (Colouring.localPart l.step.2 A)
        (Colouring.localPart l.step.2 B) :=
  ⟨fun ⟨x⟩ => (Between.oneEquiv x).down, fun h => ⟨Between.oneEquiv.symm ⟨h⟩⟩⟩

/-- The colourings of no rung. -/
theorem nonempty_nil_iff (i : Fin (m - 1)) :
    Nonempty (ColouredPaths ([] : List (Rung m)) A B) ↔
      Colouring.AgreeAway i A B ∧ Colouring.localPart i A = Colouring.localPart i B :=
  ⟨fun ⟨x⟩ => Colouring.eq_iff_localPart.1 (Between.nilEquiv x).down,
    fun h => ⟨Between.nilEquiv.symm ⟨Colouring.eq_iff_localPart.2 h⟩⟩⟩

/-- One rung, read on the lines. -/
theorem nonempty_rung_iff (l : Rung m) (hl : l.act (some μ) = some μ') (hA : HasLabels A μ')
    (hB : HasLabels B μ) :
    Nonempty (ColouredPaths [l] A B) ↔ Colouring.AgreeAway l.step.2 A B ∧
      RowFlips (plainPiece (Colouring.localPart l.step.2 A) (Colouring.localPart l.step.2 B))
        (fun _ => t) (midBits (Colouring.localPart l.step.2 A))
        (midBits (Colouring.localPart l.step.2 B)) := by
  rw [nonempty_single_iff]
  refine and_congr_right fun _ => ?_
  obtain ⟨a₁, a₂⟩ := localCount_eq (l := l) hA
  obtain ⟨b₁, b₂⟩ := localCount_eq (l := l) hB
  simp only [Rung.act] at hl
  split_ifs at hl with hc
  obtain rfl := Option.some.inj hl
  rw [Function.update_self] at a₁
  rw [Function.update_of_ne l.step.source_ne_target, Function.update_self] at a₂
  simp only at a₁ a₂
  exact localRung_iff_rowFlips _ ⟨l.label, by cases l <;> simp [Rung.label]⟩ _ _
    (by cases l <;> simp [Rung.label, Fin.ext_iff]) (by simp only; omega)
    (by simp only; omega) _

/-- The colours of the two rungs of a smoothed crossing. -/
theorem map_colour_iWord (a : Step m) :
    (iWord a).map Rung.colour = [(a.2, false, 1), (a.2, true, 1)] := by
  simp [iWord, Step.down, Step.reverse, Rung.colour, Rung.step, Rung.label,
    show (-1 : ℤˣ) ≠ 1 by decide]

/-- Between two uprights labelled `1` a smoothed crossing has at most one colouring. -/
theorem subsingleton_iWord (a : Step m) (hB : ∀ h, Colouring.localCount
    (Colouring.localPart a.2 B) h = 1) : Subsingleton (ColouredPaths (iWord a) A B) := by
  show Subsingleton (Between Colouring.rungStep ((iWord a).map Rung.colour) A B)
  rw [map_colour_iWord]
  refine ⟨fun x y => ?_⟩
  refine (Between.twoEquiv.trans (Colouring.twoRungEquiv (false, 1) (true, 1))).injective
    (Subtype.ext ?_)
  generalize Between.twoEquiv.trans (Colouring.twoRungEquiv (false, 1) (true, 1)) x = u,
    Between.twoEquiv.trans (Colouring.twoRungEquiv (false, 1) (true, 1)) y = v
  exact (eq_fullLeft _ _ hB u.2.2.2).trans (eq_fullLeft _ _ hB v.2.2.2).symm

/-- The colourings of a smoothed crossing. -/
theorem nonempty_iWord_iff (a : Step m) (hB : ∀ h, Colouring.localCount
    (Colouring.localPart a.2 B) h = 1) :
    Nonempty (ColouredPaths (iWord a) A B) ↔ Colouring.AgreeAway a.2 A B ∧
      Colouring.LocalRung false 1 (Colouring.localPart a.2 A) fullLeft ∧
      Colouring.LocalRung true 1 fullLeft (Colouring.localPart a.2 B) := by
  show Nonempty (Between Colouring.rungStep ((iWord a).map Rung.colour) A B) ↔ _
  rw [map_colour_iWord, Between.twoEquiv.nonempty_congr, nonempty_subtype,
    Colouring.twoRung_iff (x := (false, 1)) (y := (true, 1))]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨q, h₁, h₂⟩
  obtain rfl := eq_fullLeft _ _ hB h₂
  exact ⟨h₁, h₂⟩

/-- A colouring of labels `1`, `1` has one pigment on each upright. -/
theorem localCount_of_ones {a : Step m} (hl : μ a.left = 1) (hr : μ a.right = 1)
    (hB : HasLabels B μ) (h : Bool) :
    Colouring.localCount (Colouring.localPart a.2 B) h = 1 := by
  rw [Colouring.localCount_of_count (hB _)]
  cases h
  · exact congrArg Fin.val hl
  · exact congrArg Fin.val hr

/-- A block with given ends has at most one colouring. -/
theorem subsingleton_blockPaths {b : Block m} (hB : HasLabels B μ)
    (hlad : ∀ v, b = .ladder v → v.length ≤ 1)
    (hcross : ∀ a, b = .crossing a → μ a.left = 1 ∧ μ a.right = 1) :
    Subsingleton (ColouredPaths (b.web t) A B) := by
  cases b with
  | ladder v =>
    match v, hlad v rfl with
    | [], _ => exact (Between.nilEquiv (L := A) (R := B)).subsingleton
    | [l], _ => exact (Between.oneEquiv (L := A) (R := B)).subsingleton
  | crossing a =>
    simp only [Block.web]
    split_ifs
    · exact subsingleton_iWord a fun h => localCount_of_ones (hcross a rfl).1 (hcross a rfl).2 hB h
    · exact (Between.nilEquiv (L := A) (R := B)).subsingleton

/-- A rung changes the label of the upright it reaches. -/
theorem rung_act_ne {l : Rung m} (h : l.act (some μ) = some μ') : μ' ≠ μ := by
  simp only [Rung.act] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  intro e
  have e' := congrArg (fun ν => (ν l.step.target : ℕ)) e
  simp only [Function.update_self] at e'
  cases l <;> simp [Rung.label] at e'

/-- **The colourings of a ladder block**, with given ends. -/
theorem nonempty_ladderBlock_iff (hL : L.act (some μ) = some μ')
    (hcr : ∀ a, L = .crossing a → ¬(μ a.left = 1 ∧ μ a.right = 1)) {v : List (Rung m)}
    (hlen : v.length ≤ 1) (hnode : ∀ l ∈ v, l.step.2 = L.step.2)
    (hv : wordAct Rung.act v (some μ) = some μ') (hA : HasLabels A μ') (hB : HasLabels B μ) :
    Nonempty (ColouredPaths v A B) ↔ RowFlips (L.row μ μ') σ (lineBits μ' A) (lineBits μ B) := by
  rw [rowFlips_row hL hA hB (simpleEnds_piece hL),
    rowFlips_congr length_piece_le (σ' := fun _ => σ 0) rfl, piece_eq_plainPiece hcr hA hB]
  match v, hlen, hnode, hv with
  | [l], _, hnode, hv =>
    rw [← hnode l (by simp)]
    exact nonempty_rung_iff l (by simpa using hv) hA hB
  | [], _, _, hv =>
    obtain rfl : μ = μ' := Option.some.inj hv
    cases L with
    | rung l => exact absurd rfl (rung_act_ne hL)
    | crossing a =>
      simp only [Letter.act, Option.map_some, Option.some.injEq] at hL
      have h₁ : μ a.left = μ a.right := (congrFun hL a.left).symm.trans (by simp)
      rw [nonempty_nil_iff a.2]
      refine and_congr_right fun _ => eq_iff_rowFlips _ _ (fun h => ?_) _
      have hx : (μ a.right : ℕ) ≠ 1 := fun e =>
        hcr a rfl ⟨h₁.trans (Fin.ext e), Fin.ext e⟩
      have key : ∀ (R : Colouring m) h, HasLabels R μ →
          Colouring.localCount (Colouring.localPart a.2 R) h = (μ a.right : ℕ) := fun R h hR => by
        rw [Colouring.localCount_of_count (hR _)]
        cases h
        · exact congrArg Fin.val h₁
        · rfl
      simp only [key _ _ hA, key _ _ hB, true_and]
      exact hx

/-- **The colourings of a crossing block**, with given ends. -/
theorem nonempty_crossingBlock_iff {a : Step m} (hl : μ a.left = 1) (hr : μ a.right = 1)
    (hA : HasLabels A μ) (hB : HasLabels B μ) :
    Nonempty (ColouredPaths ((Block.crossing a).web (σ 0)) A B) ↔
      RowFlips ((Letter.crossing a).row μ μ) σ (lineBits μ A) (lineBits μ B) := by
  have hL := crossing_act_eq_self hl hr
  rw [rowFlips_row hL hA hB (simpleEnds_piece hL),
    rowFlips_congr length_piece_le (σ' := fun _ => σ 0) rfl]
  have hp : (Letter.crossing a).piece μ μ =
      [if decide (a.1 = 1) = true then Elementary.crossPos else .crossNeg] := by
    by_cases e : a.1 = 1 <;> simp [Letter.piece, Letter.step, hl, hr, e]
  rw [hp]
  show Nonempty (ColouredPaths ((Block.crossing a).web (σ 0)) A B) ↔
    Colouring.AgreeAway a.2 A B ∧ RowFlips _ _ (midBits (Colouring.localPart a.2 A))
      (midBits (Colouring.localPart a.2 B))
  rw [← cross_iff_rowFlips _ _ _ _ (localCount_of_ones hl hr hA) (localCount_of_ones hl hr hB)]
  simp only [Block.web]
  split_ifs with ht
  · exact nonempty_iWord_iff a (localCount_of_ones hl hr hB)
  · exact nonempty_nil_iff a.2

end FoamCat.Sl2

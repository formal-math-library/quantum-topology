/-
The rows and blocks of a cable tower.
-/
import Canon.Lemmas.FoamCategories.Kirby.SegmentEnds

/-!
# Rows of a cable tower

When every segment has the multiplicity of its component, or two more on one component, the
junctions of the tower are rows of turnbacks.  Three stages around a layer are then the block of
that layer, and the outer multiplicities of a segment are those of its two neighbours on the
component.

## Main definitions

* `FoamCat.IsGrown`: a multiplicity that may have grown on one component.

## Main results

* `FoamCat.isRow_level`: every junction is a row.
* `FoamCat.word_levelBlock`, `FoamCat.shift_levelBlock`: three stages as a block.
* `FoamCat.towerAfter_levels`: the strands below a level.
* `FoamCat.isOuter_iff_of_follows`: the outer multiplicities of a segment.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- A multiplicity of the component `c` that may have grown by two if `c` is the component `i`. -/
def IsGrown (base : Option (Fin r) → ℕ) (i : Fin r) (c : Option (Fin r)) (A : ℕ) : Prop :=
  A = base c ∨ c = some i ∧ A = base c + 2

variable {base : Option (Fin r) → ℕ} {i : Fin r} {a : ℕ}

theorem isRow_of_isGrown (ha : a ≤ base (some i)) :
    ∀ {w : List (TangleStrand r)} {A B : List ℕ},
      List.Forall₂ (fun x A => IsGrown base i x.1 A) w A →
      List.Forall₂ (fun x A => IsGrown base i x.1 A) w B → IsTurnRow a w A B
  | [], [], [], _, _ => trivial
  | x :: w, A :: As, B :: Bs, .cons h hs, .cons h' hs' => by
    refine ⟨?_, isRow_of_isGrown ha hs hs'⟩
    rcases h with rfl | ⟨e, rfl⟩ <;> rcases h' with rfl | ⟨e', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, e' ▸ ha⟩)
    · exact Or.inr (Or.inr ⟨rfl, e ▸ ha⟩)
    · exact Or.inl rfl

/-- Multiplicities at a row of slots satisfy what those of their segments satisfy. -/
theorem forall₂_slots {P : Option (Fin r) → ℕ → Prop} {f : ℕ → Option (Option (Fin r))}
    {μ : ℕ → ℕ} (hμ : ∀ t c, f t = some c → P c (μ t)) :
    ∀ {slots : List ℕ} {w : List (TangleStrand r)}, slots.map f = w.map (fun x => some x.1) →
      List.Forall₂ (fun x A => P x.1 A) w (slots.map μ)
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | t :: _, x :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons (hμ t x.1 h.1) (forall₂_slots hμ h.2)

/-- The component of a slot is that of its point. -/
theorem map_slot_eq {slots : List ℕ} {w : List (TangleStrand r)}
    {f : ℕ → Option (Option (Fin r))} (h : slots.map f = w.map fun x => some x.1) {P t : ℕ}
    (hP : slots[P]? = some t) : ∃ x, w[P]? = some x ∧ f t = some x.1 := by
  have h' := congrArg (fun L => L[P]?) h
  simp only [List.getElem?_map, hP, Option.map_some] at h'
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h'.symm
  exact ⟨x, hx, e.symm⟩

/-- A slot is the number of a segment. -/
theorem exists_segment_of_slot {l : TangleLayer r} {j : ℕ} {slots : List ℕ}
    {w : List (TangleStrand r)}
    (h : slots.map (fun s => ((layerSegments l j)[s]?).map fun σ => σ.strand.1) =
      w.map fun x => some x.1) {t : ℕ} (ht : t ∈ slots) :
    ∃ σ, (layerSegments l j)[t]? = some σ := by
  obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 ht
  obtain ⟨x, -, hx⟩ := map_slot_eq h hP
  obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.1 hx
  exact ⟨σ, hσ⟩

/-- A junction has no crossings. -/
theorem wordCrossings_junctionWord (a : ℕ) : ∀ (R : List (TangleStrand r × ℕ × ℕ)) (off : ℕ),
    wordCrossings (junctionWord a off R) = 0
  | [], _ => rfl
  | (x, A, B) :: R, off => by
    simp only [junctionWord, wordCrossings_append, wordCrossings_junctionWord a R]
    split_ifs <;> rfl

theorem exists_getElem?_of_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {P : ℕ} {y : β},
      l₂[P]? = some y → ∃ x, l₁[P]? = some x ∧ R x y
  | _, _, .nil, P, y, h => by simp at h
  | _, _, .cons h _, 0, y, hy => ⟨_, rfl, by simp at hy; exact hy ▸ h⟩
  | _, _, .cons _ h, P + 1, y, hy =>
    (exists_getElem?_of_forall₂ h (P := P) (y := y) (by simpa using hy)).imp fun x hx =>
      ⟨by simpa using hx.1, hx.2⟩

variable {u v : List Bool} {ls : List (TangleLayer r)} {μ : ℕ × ℕ → ℕ} {q : ℕ → ℤ}

/-- The parallels that replace the segments of a layer. -/
theorem length_layerParallels {l : TangleLayer r} {j t : ℕ}
    (ht : t < (layerSegments l j).length) :
    (((layerSegments l j)[t]?).elim [] fun σ => parallelStrands (μ (j, t)) σ.strand).length =
      μ (j, t) := by
  rw [List.getElem?_eq_getElem ht, Option.elim_some, length_parallelStrands]

theorem map_length_layerParallels {l : TangleLayer r} {j : ℕ} {slots : List ℕ}
    {w : List (TangleStrand r)}
    (h : slots.map (fun s => ((layerSegments l j)[s]?).map fun σ => σ.strand.1) =
      w.map fun x => some x.1) :
    slots.map (fun t =>
      (((layerSegments l j)[t]?).elim [] fun σ => parallelStrands (μ (j, t)) σ.strand).length) =
      slots.map fun t => μ (j, t) :=
  List.map_congr_left fun t ht => by
    obtain ⟨σ, hσ⟩ := exists_segment_of_slot h ht
    exact length_layerParallels (List.getElem?_eq_some_iff.1 hσ).1

section Levels

variable
  (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b)))
  (hμ : ∀ s σ, segmentAt ls s = some σ → IsGrown base i σ.strand.1 (μ s))

include h hμ

omit h in
theorem forall₂_below {j : ℕ} (hj : j ≤ ls.length) :
    List.Forall₂ (fun x A => IsGrown base i x.1 A) (levelWord u ls j)
      (belowMultiplicities u ls base μ j) := by
  cases j with
  | zero =>
    simp only [belowMultiplicities]
    exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ => Or.inl rfl)
  | succ j =>
    have hl : ls[j]? = some ls[j] := List.getElem?_eq_getElem _
    simp only [belowMultiplicities, levelWord, hl, Option.elim_some]
    refine forall₂_slots (fun t c ht => ?_) (map_topSlots _ j)
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact hμ _ σ (segmentAt_eq_some.2 ⟨_, hl, hσ⟩)

theorem forall₂_above {j : ℕ} :
    List.Forall₂ (fun x A => IsGrown base i x.1 A) (levelWord u ls j)
      (aboveMultiplicities u ls base μ j) := by
  cases hl : ls[j]? with
  | none =>
    simp only [aboveMultiplicities, hl, Option.elim_none]
    exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ => Or.inl rfl)
  | some l =>
    simp only [aboveMultiplicities, hl, Option.elim_some, (levelWord_eq h).1 j l hl]
    refine forall₂_slots (fun t c ht => ?_) (map_bottomSlots _ j)
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact hμ _ σ (segmentAt_eq_some.2 ⟨_, hl, hσ⟩)

/-- **Every junction is a row.** -/
theorem isRow_level (ha : a ≤ base (some i)) {j : ℕ} (hj : j ≤ ls.length) :
    IsTurnRow a (levelWord u ls j) (belowMultiplicities u ls base μ j)
      (aboveMultiplicities u ls base μ j) :=
  isRow_of_isGrown ha (forall₂_below hμ hj) (forall₂_above h hμ)

/-- The two rows of a layer. -/
theorem isRow_layer (ha : a ≤ base (some i)) {j : ℕ} {l : TangleLayer r} (hl : ls[j]? = some l) :
    IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) (belowMultiplicities u ls base μ j)
        ((bottomSlots l).map fun t => μ (j, t)) ∧
      IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map fun t => μ (j, t))
        (aboveMultiplicities u ls base μ (j + 1)) := by
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  have h₁ := isRow_level h hμ ha hj.le
  have h₂ := isRow_level h hμ ha (Nat.succ_le_of_lt hj)
  rw [(levelWord_eq h).1 j l hl, show aboveMultiplicities u ls base μ j =
    (bottomSlots l).map fun t => μ (j, t) by simp [aboveMultiplicities, hl]] at h₁
  rw [show levelWord u ls (j + 1) = l.cod TangleStrand.reverse PEmpty.elim by
      simp [levelWord, hl], show belowMultiplicities u ls base μ (j + 1) =
    (topSlots l).map fun t => μ (j, t) by simp [belowMultiplicities, hl]] at h₂
  exact ⟨h₁, h₂⟩

/-- An outer multiplicity of a segment is at least that of its component. -/
theorem le_of_isOuter {j : ℕ} {l : TangleLayer r} (hl : ls[j]? = some l) {t X : ℕ}
    {σ : Segment r} (hσ : (layerSegments l j)[t]? = some σ)
    (hX : IsOuter l (belowMultiplicities u ls base μ j) (aboveMultiplicities u ls base μ (j + 1))
      t X) : base σ.strand.1 ≤ X := by
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  have key : ∀ {slots : List ℕ} {w : List (TangleStrand r)} {A : List ℕ},
      slots.map (fun s => ((layerSegments l j)[s]?).map fun σ => σ.strand.1) =
        w.map (fun x => some x.1) →
      List.Forall₂ (fun x A => IsGrown base i x.1 A) w A →
      ∀ P : ℕ, slots[P]? = some t → A[P]? = some X → base σ.strand.1 ≤ X := by
    intro slots w A hs hA P hP hPX
    obtain ⟨x, hx, hx'⟩ := map_slot_eq hs hP
    obtain ⟨x', hx'', hg⟩ := exists_getElem?_of_forall₂ hA hPX
    obtain rfl : x = x' := Option.some_injective _ (hx.symm.trans hx'')
    simp only [hσ, Option.map_some, Option.some.injEq] at hx'
    rw [hx']
    rcases hg with e | ⟨-, e⟩ <;> omega
  rcases hX with ⟨P, hP, hPX⟩ | ⟨P, hP, hPX⟩
  · exact key (map_bottomSlots l j) ((levelWord_eq h).1 j l hl ▸ forall₂_below hμ hj.le) P hP hPX
  · refine key (map_topSlots l j) ?_ P hP hPX
    have hw : levelWord u ls (j + 1) = l.cod TangleStrand.reverse PEmpty.elim := by
      simp [levelWord, hl]
    exact hw ▸ forall₂_above h hμ

/-- **The strands below a level.** -/
theorem towerAfter_levels (ha : a ≤ base (some i)) (hbase : base none = 1) :
    ∀ {j : ℕ}, j ≤ ls.length →
      towerAfter u.length ((List.range j).flatMap (levelStages u ls base μ a q)) =
        (belowMultiplicities u ls base μ j).sum
  | 0, _ => by simp [towerAfter, belowMultiplicities, levelWord, Function.comp_def, hbase]
  | j + 1, hj => by
    have hl : ls[j]? = some ls[j] := List.getElem?_eq_getElem _
    rw [List.range_succ, List.flatMap_append, towerAfter_append,
      towerAfter_levels ha hbase (Nat.le_of_succ_le hj)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, levelStages, hl,
      Option.elim_some, towerAfter]
    have hA := (fits_rowWord (isRow_level h hμ ha (Nat.le_of_succ_le hj))).2
    have e := wordAfter_cableLayer
      (fun t => ((layerSegments ls[j] j)[t]?).elim [] fun σ =>
        parallelStrands (μ (j, t)) σ.strand) ls[j]
    rw [map_length_layerParallels (map_bottomSlots _ j),
      map_length_layerParallels (map_topSlots _ j)] at e
    simp only [rowWord] at hA
    simp only [junctionStage, layerStage, TowerStage.balanced]
    rw [hA]
    simpa [aboveMultiplicities, belowMultiplicities, hl] using e

omit hμ in
/-- **Three stages around a layer are its block.** -/
theorem word_levelBlock {j : ℕ} {l : TangleLayer r} (hl : ls[j]? = some l) :
    (junctionStage u ls base μ a q j).word ++ (layerStage μ l j).word ++
        (junctionStage u ls base μ a q (j + 1)).word =
      blockWord a (fun t => ((layerSegments l j)[t]?).elim [] fun σ =>
          parallelStrands (μ (j, t)) σ.strand) l (fun t => μ (j, t))
        (belowMultiplicities u ls base μ j) (aboveMultiplicities u ls base μ (j + 1)) := by
  show rowWord a (levelWord u ls j) (belowMultiplicities u ls base μ j)
        (aboveMultiplicities u ls base μ j) ++ _ ++
      rowWord a (levelWord u ls (j + 1)) (belowMultiplicities u ls base μ (j + 1))
        (aboveMultiplicities u ls base μ (j + 1)) = _
  rw [blockWord, (levelWord_eq h).1 j l hl,
    show levelWord u ls (j + 1) = l.cod TangleStrand.reverse PEmpty.elim by simp [levelWord, hl],
    show aboveMultiplicities u ls base μ j = (bottomSlots l).map fun t => μ (j, t) by
      simp [aboveMultiplicities, hl],
    show belowMultiplicities u ls base μ (j + 1) = (topSlots l).map fun t => μ (j, t) by
      simp [belowMultiplicities, hl]]
  rfl

/-- The strands above three stages around a layer. -/
theorem wordAfter_levelBlock (ha : a ≤ base (some i)) {j : ℕ} {l : TangleLayer r}
    (hl : ls[j]? = some l) :
    wordAfter (belowMultiplicities u ls base μ j).sum
        ((junctionStage u ls base μ a q j).word ++ (layerStage μ l j).word ++
          (junctionStage u ls base μ a q (j + 1)).word) =
      (aboveMultiplicities u ls base μ (j + 1)).sum := by
  obtain ⟨h₁, h₂⟩ := isRow_layer h hμ ha hl
  have e := wordAfter_cableLayer
    (fun t => ((layerSegments l j)[t]?).elim [] fun σ => parallelStrands (μ (j, t)) σ.strand) l
  rw [map_length_layerParallels (map_bottomSlots _ j),
    map_length_layerParallels (map_topSlots _ j)] at e
  rw [word_levelBlock h hl, blockWord, wordAfter_append, wordAfter_append, (fits_rowWord h₁).2, e,
    (fits_rowWord h₂).2]

end Levels

/-- The shifts of three stages around a layer, with half of the crossings added back. -/
theorem shift_levelBlock (u : List Bool) (ls : List (TangleLayer r))
    (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (a : ℕ) (q : ℕ → ℤ) (l : TangleLayer r)
    (j : ℕ) :
    let x := junctionStage u ls base μ a q j
    let y := layerStage μ l j
    let z := junctionStage u ls base μ a q (j + 1)
    z.hShift + y.hShift + x.hShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
        junctionBalance ls base j + junctionBalance ls base (j + 1) ∧
      z.qShift + y.qShift + x.qShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
        junctionBalance ls base j + junctionBalance ls base (j + 1) + (q j + q (j + 1)) := by
  intro x y z
  have hc : wordCrossings (x.word ++ y.word ++ z.word) = wordCrossings y.word := by
    rw [wordCrossings_append, wordCrossings_append,
      show wordCrossings x.word = 0 from wordCrossings_junctionWord _ _ _,
      show wordCrossings z.word = 0 from wordCrossings_junctionWord _ _ _, Nat.zero_add,
      Nat.add_zero]
  have hh : y.hShift = -((wordCrossings y.word / 2 : ℕ) : ℤ) := rfl
  have hq : y.qShift = -((wordCrossings y.word / 2 : ℕ) : ℤ) := rfl
  have hx : x.hShift = junctionBalance ls base j := rfl
  have hx' : x.qShift = junctionBalance ls base j + q j := rfl
  have hz : z.hShift = junctionBalance ls base (j + 1) := rfl
  have hz' : z.qShift = junctionBalance ls base (j + 1) + q (j + 1) := rfl
  rw [hc, hh, hq, hx, hx', hz, hz']
  omega

/-- **The outer multiplicities of a segment** are those of its neighbours. -/
theorem isOuter_iff_of_follows {s s' s'' : ℕ × ℕ} {l : TangleLayer r} (hl : ls[s.1]? = some l)
    (hp : Follows ls s' s) (hn : Follows ls s s'') (hne : s ≠ s') (hne' : s ≠ s'') (X : ℕ) :
    IsOuter l (belowMultiplicities u ls base μ s.1) (aboveMultiplicities u ls base μ (s.1 + 1))
      s.2 X ↔ X = μ s' ∨ X = μ s'' := by
  obtain ⟨τ, σ, hτ, hσ, e⟩ := hp
  obtain ⟨σ', ρ, hσ', hρ, e'⟩ := hn
  obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
  obtain ⟨l₀, hl₀, hseg⟩ := segmentAt_eq_some.1 hσ
  obtain rfl : l = l₀ := Option.some_injective _ (hl.symm.trans hl₀)
  have key : ∀ {t : ℕ × ℕ} {π : Segment r}, segmentAt ls t = some π → s ≠ t → ∀ {P : ℕ × ℕ},
      (σ.tail = P ∨ σ.head = P) → (π.tail = P ∨ π.head = P) →
      (P.1 = s.1 ∧ (bottomSlots l)[P.2]? = some s.2 ∧
          (belowMultiplicities u ls base μ s.1)[P.2]? = some (μ t)) ∨
        (P.1 = s.1 + 1 ∧ (topSlots l)[P.2]? = some s.2 ∧
          (aboveMultiplicities u ls base μ (s.1 + 1))[P.2]? = some (μ t)) := by
    intro t π hπ hne P hP hP'
    obtain ⟨m, m', hm, hm', hc⟩ := exists_slots_of_sharedEnd hne hσ hπ hP hP'
    obtain rfl : l = m := Option.some_injective _ (hl.symm.trans hm)
    rcases hc with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · refine Or.inl ⟨h₁, h₃, ?_⟩
      simp [h₂, belowMultiplicities, hm', h₄]
    · refine Or.inr ⟨h₁, h₃, ?_⟩
      rw [← h₂]
      simp [aboveMultiplicities, hm', h₄]
  have hT := key hτ hne (Or.inl rfl) (Or.inr e)
  have hH := key hρ hne' (Or.inr rfl) (Or.inl e'.symm)
  refine ⟨?_, ?_⟩
  · rintro (⟨P, hP, hX⟩ | ⟨P, hP, hX⟩)
    · rcases ((isEnd_layerSegments hseg).1 (s.1, P)).2 (Or.inl ⟨rfl, hP⟩) with hE | hE
      · rcases hT with ⟨-, -, h₃⟩ | ⟨h₁, -, -⟩
        · rw [hE] at h₃
          exact Or.inl (Option.some_injective _ (hX.symm.trans h₃))
        · rw [hE] at h₁
          simp at h₁
      · rcases hH with ⟨-, -, h₃⟩ | ⟨h₁, -, -⟩
        · rw [hE] at h₃
          exact Or.inr (Option.some_injective _ (hX.symm.trans h₃))
        · rw [hE] at h₁
          simp at h₁
    · rcases ((isEnd_layerSegments hseg).1 (s.1 + 1, P)).2 (Or.inr ⟨rfl, hP⟩) with hE | hE
      · rcases hT with ⟨h₁, -, -⟩ | ⟨-, -, h₃⟩
        · rw [hE] at h₁
          simp at h₁
        · rw [hE] at h₃
          exact Or.inl (Option.some_injective _ (hX.symm.trans h₃))
      · rcases hH with ⟨h₁, -, -⟩ | ⟨-, -, h₃⟩
        · rw [hE] at h₁
          simp at h₁
        · rw [hE] at h₃
          exact Or.inr (Option.some_injective _ (hX.symm.trans h₃))
  · rintro (rfl | rfl)
    · exact hT.imp (fun h => ⟨_, h.2⟩) fun h => ⟨_, h.2⟩
    · exact hH.imp (fun h => ⟨_, h.2⟩) fun h => ⟨_, h.2⟩

end FoamCat

end

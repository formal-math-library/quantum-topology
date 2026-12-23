/-
The gauged colour matrices of split and merge foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonPaths

/-!
# The weights of split and merge

The circles of a coloured split or merge with the references and the gauges of its ends are even,
except that a merge of positive colours makes them odd.  So against the gauges the split has the
entry one at the colourings that come from one with a single thick edge, and the merge the inverse
of the difference of the two variables of the bigon.

* `GlFoam.BraidDrawing.IsBigon.even_circles_splitFoam`, `IsBigon.even_circles_mergeFoam`.
* `GlFoam.BraidDrawing.IsBigon.colourMatrix_splitFoam_gauge`,
  `GlFoam.BraidDrawing.IsBigon.colourMatrix_mergeFoam_gauge`: the entries.
-/

namespace GlFoam

open Triangulation MvPolynomial

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {c c' : Fin w.length}
  {r r' : (diagram w).State}

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- The walls along the left side carry the colour on the left. -/
theorem exists_left_segments (a : LevelColouring w N r) (b : LevelColouring w N r') :
    (∀ x, x ∈ leftSide w c c' ∨ x = ladderPiece w c' 2 →
      ∃ e, s(((diagram w).resolution r).tail e, ((diagram w).resolution r).head e) =
          s((diagram w).pieceTail x, (diagram w).pieceHead x) ∧
        (levelColouringEquiv w N r a).1 e = {a.1 c.succ (hi w c)}) ∧
    ∀ x ∈ leftSide w c c',
      ∃ e, s(((diagram w).resolution r').tail e, ((diagram w).resolution r').head e) =
          s((diagram w).pieceTail x, (diagram w).pieceHead x) ∧
        (levelColouringEquiv w N r' b).1 e = {b.1 c.succ (hi w c)} := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have key : (diagram w).pieceThickness r x ≠ 0 ∧
        pieceColour w N r a.1 x = {a.1 c.succ (hi w c)} := by
      rcases hx with hx | rfl
      · exact ⟨by rw [h.thickness_side (.inl rfl) (.inl hx)]; exact one_ne_zero,
          (h.pieceColour_side (.inl rfl) a).1 hx⟩
      · exact ⟨by simp [thickness_ladderPiece, h.last], by
          simp [pieceColour, ladderPiece, ladderColour, h.last, h.hi_eq,
            h.level_eq (.inl rfl) a (.inr rfl) (l := c'.castSucc) h.lt le_rfl]⟩
    obtain ⟨e, he, hc⟩ := DrawnDiagram.exists_colour_segment
      ((diagram w).isThinning_pieceThickness r) (levelColouringEquiv w N r a).1 key.1
    exact ⟨e, he, hc.trans ((congrFun (webColour_toColouring a) x).trans key.2)⟩
  · obtain ⟨e, he, hc⟩ := DrawnDiagram.exists_colour_segment
      ((diagram w).isThinning_pieceThickness r') (levelColouringEquiv w N r' b).1 (x := x)
      (by rw [h.thickness_side (.inr rfl) (.inl hx)]; exact one_ne_zero)
    exact ⟨e, he, hc.trans ((congrFun (webColour_toColouring b) x).trans
      ((h.pieceColour_side (.inr rfl) b).1 hx))⟩

/-- The colours of the bigon part each other if they are positive. -/
theorem parted_of_positive {t : (diagram w).State} (ht : t = r ∨ t = r')
    (x : LevelColouring w N t) {i j : Fin N} {T : Set (Finset (Fin N))}
    (hl : {x.1 c.succ (lo w c)} ∈ T) (hh : {x.1 c.succ (hi w c)} ∈ T)
    (hpos : IsPositiveAt i j (w.get c).1.1 (x.1 c.succ)) : Parted T i j :=
  have e := (isPositiveAt_iff c _).1 hpos
  parted_of_singletons hl hh (h.ne_colours ht x) (.inr ⟨e.2.symm, e.1.symm⟩)

variable {a : LevelColouring w N r} {s : Bool} {i j : Fin N}

/-- **The circles of a split.** -/
theorem even_circles_splitFoam (y : Colouring N h.splitFoam.toFoam)
    (hb : h.splitFoam.bottomPigments y = (levelColouringEquiv w N r a).1)
    (ht : h.splitFoam.topPigments y = (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1)
    (hfb : FoamBetween.IsFillable (levelColouringEquiv w N r a).1)
    (hft : FoamBetween.IsFillable (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1)
    (hij : i ≠ j) :
    Even ((y.openCircleCount i j (levelRefs w N r a i j)
        (levelRefs w N r' (h.bigonEquiv (a, s)) i j) : ℤ) + (levelRefs w N r a i j).card +
      (choiceGauge i j (labelledWord w r') ((h.bigonEquiv (a, s)).1 0)
          (choicesOf (wide w r') (h.bigonEquiv (a, s)).1) -
        choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1))) := by
  set b := h.bigonEquiv (a, s)
  set F := h.isCycleStep_move.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  set G := h.isCycleStep_digon.symm.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  set γ₁ := F.topPigments (F.lowerColouring G y) with hm
  set κ := (diagram w).webColour (collapsed w c c' r') γ₁
  obtain ⟨hu, hv⟩ := h.membranes_splitFoam y hb ht
  obtain ⟨p, q, hp, hq⟩ := h.isPieceStep_move.exists_changes_stack h.isPieceStep_digon_symm y
  erw [hb, webColour_toColouring a] at hp
  erw [ht, webColour_toColouring b] at hq
  obtain ⟨rfl, rfl, -⟩ := h.eq_of_changes hp hq.symm
  have h₀ : ∀ x, collapsed w c c' r' x = 0 → κ x = ∅ :=
    fun x hx => DrawnDiagram.webColour_of_absent _ hx
  obtain ⟨hmid, hev, hpair⟩ := h.middle_events (i := i) (j := j) hp hq.symm h₀ hij
  have w₀ : ∀ p, Parted (((diagram w).resolution r).coloursAt (levelColouringEquiv w N r a).1 p)
      i j ↔ Parted ((diagram w).piecesAt (pieceColour w N r a.1) p) i j := fun p =>
    webColour_toColouring a ▸ DrawnDiagram.parted_coloursAt_pieceWeb
      ((diagram w).isThinning_pieceThickness r) (levelColouringEquiv w N r a).1 p i j
  have w₁ : ∀ p, Parted (h.collapsedWeb.coloursAt γ₁ p) i j ↔
      Parted ((diagram w).piecesAt κ p) i j := fun p =>
    DrawnDiagram.parted_coloursAt_pieceWeb h.isThinning_collapsed γ₁ p i j
  have w₂ : ∀ p, Parted (((diagram w).resolution r').coloursAt (levelColouringEquiv w N r' b).1 p)
      i j ↔ Parted ((diagram w).piecesAt (pieceColour w N r' b.1) p) i j := fun p =>
    webColour_toColouring b ▸ DrawnDiagram.parted_coloursAt_pieceWeb
      ((diagram w).isThinning_pieceThickness r') (levelColouringEquiv w N r' b).1 p i j
  obtain ⟨seg₀, seg₂⟩ := h.exists_left_segments a b
  refine h.even_circles_split a s (hb.symm ▸ hfb) (ht.symm ▸ hft)
    (h.isCycleStep_move.hasArcs_stack h.isCycleStep_digon.symm 1 1 y hb hm.symm ht hu hv i j)
    (fun u v huv => SlabFoam.exists_plane_of_stackArc ?_ ?_ ?_ huv) hij
    (isEventLevel_bottom hb hij) (isEventLevel_top ht hij) (fun e he => ?_) fun hpos => ?_
  · exact fun p q hpq => h.isCycleStep_move.exists_exit_sides h.hasExits_move 1
      (F.lowerColouring G y) ((SlabFoam.bottomPigments_stack F G y).symm.trans hb) hm.symm hu p q
      hpq
  · exact fun p q hpq => h.isCycleStep_digon.symm.exists_exit_sides h.hasExits_digon.rev 1
      (F.upperColouring G y) (F.topPigments_lowerColouring G y).symm
      ((SlabFoam.topPigments_stack F G y).symm.trans ht) hv p q hpq
  · exact fun p hp => (hmid p ((w₁ p).1 hp)).imp (w₀ p).2 (w₂ p).2
  · obtain ⟨e₀, e₁, e₂, path⟩ := hev e he
    refine SlabFoam.eqvGen_stackArc_through
      (SlabFoam.eqvGen_stepArc_lower_upper ((w₀ _).2 e₀) ((w₁ _).2 e₁)
        (path _ fun hpos x hx => ?_))
      (SlabFoam.eqvGen_stepArc_lower_upper ((w₁ _).2 e₁) ((w₂ _).2 e₂) (.refl _))
    refine h.parted_of_positive (.inl rfl) a (.inr (.inr ⟨?_, rfl⟩)) (.inl (seg₀ x hx)) hpos
    exact exists_side_walk (d := true) (fun k => (h.closed_walks.1 k).1) (by
      rcases hx with hx | rfl <;> simp [moveSteps, mem_roundSteps, *])
  · obtain ⟨e₁, e₂, path⟩ := hpair hpos
    refine SlabFoam.eqvGen_stackArc_upper_upper (SlabFoam.eqvGen_stepArc_upper_upper
      ((w₂ _).2 e₁) ((w₂ _).2 e₂) (path _ fun x hx => ?_))
    refine h.parted_of_positive (.inr rfl) b (.inr (.inr ⟨?_, rfl⟩)) (.inr (.inl (seg₂ x hx))) hpos
    exact (exists_rev_side_iff _ _).2 (exists_side_walk (d := true)
      (fun k => (h.closed_walks.2 k).1) (by simp [digonSteps, mem_roundSteps, hx]))

/-- **The circles of a merge.** -/
theorem even_circles_mergeFoam (y : Colouring N h.mergeFoam.toFoam)
    (hb : h.mergeFoam.bottomPigments y = (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1)
    (ht : h.mergeFoam.topPigments y = (levelColouringEquiv w N r a).1)
    (hfb : FoamBetween.IsFillable (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1)
    (hft : FoamBetween.IsFillable (levelColouringEquiv w N r a).1)
    (hij : i ≠ j) :
    Even ((y.openCircleCount i j (levelRefs w N r' (h.bigonEquiv (a, s)) i j)
        (levelRefs w N r a i j) : ℤ) + (levelRefs w N r' (h.bigonEquiv (a, s)) i j).card +
      (choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1) -
        choiceGauge i j (labelledWord w r') ((h.bigonEquiv (a, s)).1 0)
          (choicesOf (wide w r') (h.bigonEquiv (a, s)).1)) +
      if IsPositiveAt i j (w.get c).1.1 ((h.bigonEquiv (a, s)).1 c.succ) then 1 else 0) := by
  set b := h.bigonEquiv (a, s)
  set F := h.isCycleStep_digon.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  set G := h.isCycleStep_move.symm.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  set γ₁ := F.topPigments (F.lowerColouring G y) with hm
  set κ := (diagram w).webColour (collapsed w c c' r') γ₁
  obtain ⟨hv, hu⟩ := h.membranes_mergeFoam y hb ht
  obtain ⟨q, p, hq, hp⟩ := h.isPieceStep_digon.exists_changes_stack h.isPieceStep_move_symm y
  erw [hb, webColour_toColouring b] at hq
  erw [ht, webColour_toColouring a] at hp
  obtain ⟨rfl, rfl, -⟩ := h.eq_of_changes hp.symm hq
  have h₀ : ∀ x, collapsed w c c' r' x = 0 → κ x = ∅ :=
    fun x hx => DrawnDiagram.webColour_of_absent _ hx
  obtain ⟨hmid, hev, hpair⟩ := h.middle_events (i := i) (j := j) hp.symm hq h₀ hij
  have w₀ : ∀ p, Parted (((diagram w).resolution r').coloursAt (levelColouringEquiv w N r' b).1 p)
      i j ↔ Parted ((diagram w).piecesAt (pieceColour w N r' b.1) p) i j := fun p =>
    webColour_toColouring b ▸ DrawnDiagram.parted_coloursAt_pieceWeb
      ((diagram w).isThinning_pieceThickness r') (levelColouringEquiv w N r' b).1 p i j
  have w₁ : ∀ p, Parted (h.collapsedWeb.coloursAt γ₁ p) i j ↔
      Parted ((diagram w).piecesAt κ p) i j := fun p =>
    DrawnDiagram.parted_coloursAt_pieceWeb h.isThinning_collapsed γ₁ p i j
  have w₂ : ∀ p, Parted (((diagram w).resolution r).coloursAt (levelColouringEquiv w N r a).1 p)
      i j ↔ Parted ((diagram w).piecesAt (pieceColour w N r a.1) p) i j := fun p =>
    webColour_toColouring a ▸ DrawnDiagram.parted_coloursAt_pieceWeb
      ((diagram w).isThinning_pieceThickness r) (levelColouringEquiv w N r a).1 p i j
  obtain ⟨seg₂, seg₀⟩ := h.exists_left_segments a b
  refine h.even_circles_merge a s (hb.symm ▸ hfb) (ht.symm ▸ hft)
    (h.isCycleStep_digon.hasArcs_stack h.isCycleStep_move.symm 1 1 y hb hm.symm ht hv hu i j)
    (fun u v huv => SlabFoam.exists_plane_of_stackArc ?_ ?_ ?_ huv) hij
    (isEventLevel_bottom hb hij) (isEventLevel_top ht hij) (fun e he => ?_) fun hpos => ?_
  · exact fun p q hpq => h.isCycleStep_digon.exists_exit_sides h.hasExits_digon 1
      (F.lowerColouring G y) ((SlabFoam.bottomPigments_stack F G y).symm.trans hb) hm.symm hv p q
      hpq
  · exact fun p q hpq => h.isCycleStep_move.symm.exists_exit_sides h.hasExits_move.rev 1
      (F.upperColouring G y) (F.topPigments_lowerColouring G y).symm
      ((SlabFoam.topPigments_stack F G y).symm.trans ht) hu p q hpq
  · exact fun p hp => (hmid p ((w₁ p).1 hp)).symm.imp (w₀ p).2 (w₂ p).2
  · obtain ⟨e₂, e₁, e₀, path⟩ := hev e he
    refine SlabFoam.eqvGen_stackArc_through
      (SlabFoam.eqvGen_stepArc_lower_upper ((w₀ _).2 e₀) ((w₁ _).2 e₁) (.refl _))
      (SlabFoam.eqvGen_stepArc_lower_upper ((w₁ _).2 e₁) ((w₂ _).2 e₂)
        ((path _ fun hpos x hx => ?_).symm _ _))
    refine h.parted_of_positive (.inl rfl) a (.inr (.inr ⟨?_, rfl⟩)) (.inr (.inl (seg₂ x hx))) hpos
    exact (exists_rev_side_iff _ _).2 (exists_side_walk (d := true)
      (fun k => (h.closed_walks.1 k).1) (by
        rcases hx with hx | rfl <;> simp [moveSteps, mem_roundSteps, *]))
  · obtain ⟨e₁, e₂, path⟩ := hpair hpos
    refine SlabFoam.eqvGen_stackArc_lower_lower (SlabFoam.eqvGen_stepArc_lower_lower
      ((w₀ _).2 e₁) ((w₀ _).2 e₂) (path _ fun x hx => ?_))
    refine h.parted_of_positive (.inr rfl) b (.inr (.inr ⟨?_, rfl⟩)) (.inl (seg₀ x hx)) hpos
    exact exists_side_walk (d := true) (fun k => (h.closed_walks.2 k).1)
      (by simp [digonSteps, mem_roundSteps, hx])

omit h in
/-- Two pigments are positive one way or the other if they are the colours of a letter. -/
theorem positive_or_iff (c : Fin w.length) (z : Fin m → Fin N) (i j : Fin N) :
    IsPositiveAt i j (w.get c).1.1 z ∨ IsPositiveAt j i (w.get c).1.1 z ↔
      i = z (lo w c) ∧ j = z (hi w c) ∨ i = z (hi w c) ∧ j = z (lo w c) := by
  simp only [isPositiveAt_iff]
  constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

variable (a : LevelColouring w N r) (b : LevelColouring w N r')
  (hfa : FoamBetween.IsFillable (levelColouringEquiv w N r a).1)
  (hfb : FoamBetween.IsFillable (levelColouringEquiv w N r' b).1)

include hfa hfb

open Classical in
/-- **The entries of the split.**  Against the gauges they are one at the colourings that come from
that with one thick edge. -/
theorem colourMatrix_splitFoam_gauge :
    colouringGauge a * SlabFoam.colourMatrix N h.splitFoam (levelColouringEquiv w N r a).1
        (levelColouringEquiv w N r' b).1 =
      colouringGauge b * if (h.bigonEquiv.symm b).1 = a then 1 else 0 := by
  by_cases hab : (h.bigonEquiv.symm b).1 = a
  swap
  · rw [if_neg hab, h.colourMatrix_splitFoam_eq_zero hab, mul_zero, mul_zero]
  obtain ⟨⟨a', s⟩, rfl⟩ := h.bigonEquiv.surjective b
  rw [Equiv.symm_apply_apply] at hab
  obtain rfl := hab
  obtain ⟨y, hb, ht⟩ := h.exists_colouring_splitFoam a' s
  obtain ⟨hχ, hχ'⟩ := h.eulerChar_splitFoam y hb ht
  rw [if_pos (congrArg Prod.fst (h.bigonEquiv.symm_apply_apply (a', s))), ← hb, ← ht,
    h.colourMatrix_splitFoam y, mul_comm,
    transferWeight_mul_colouringGauge hb ht hfa hfb (δ := fun _ _ => 0) (d := fun _ _ => 0)
      (fun i => by rw [hχ i, h.mono_levelData a' s i]; simp) (fun i j hij => ?_)
      fun i j hij => by simpa using h.even_circles_splitFoam y hb ht hfa hfb hij.ne,
    prod_pairFactor_eq_one (fun _ _ _ => Even.zero) fun _ _ _ => rfl]
  rw [hχ' i j hij.ne, h.bi_levelData a' s i j, ← if_congr (positive_or_iff c _ i j) rfl rfl]
  simp

open Classical in
/-- **The entries of the merge.**  Against the gauges they divide by the difference of the
variables of the two colours between the rows. -/
theorem colourMatrix_mergeFoam_gauge :
    colouringGauge b * SlabFoam.colourMatrix N h.mergeFoam (levelColouringEquiv w N r' b).1
        (levelColouringEquiv w N r a).1 =
      colouringGauge a * if (h.bigonEquiv.symm b).1 = a then
        (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
          (X (b.1 c.succ (lo w c)) - X (b.1 c.succ (hi w c))))⁻¹ else 0 := by
  by_cases hab : (h.bigonEquiv.symm b).1 = a
  swap
  · rw [if_neg hab, h.colourMatrix_mergeFoam_eq_zero hab, mul_zero, mul_zero]
  obtain ⟨⟨a', s⟩, rfl⟩ := h.bigonEquiv.surjective b
  rw [Equiv.symm_apply_apply] at hab
  obtain rfl := hab
  obtain ⟨y, hb, ht⟩ := h.exists_colouring_mergeFoam a' s
  obtain ⟨hχ, hχ'⟩ := h.eulerChar_mergeFoam y hb ht
  set b := h.bigonEquiv (a', s) with hbd
  have hp : ∀ i j, (IsPositiveAt i j (w.get c).1.1 (b.1 c.succ) ∨
      IsPositiveAt j i (w.get c).1.1 (b.1 c.succ)) ↔
      (IsPositiveAt i j (w.get c).1.1 (a'.1 c.succ) ∨
        IsPositiveAt j i (w.get c).1.1 (a'.1 c.succ)) := fun i j =>
    (positive_or_iff c _ i j).trans
      ((h.pair_bigonEquiv a' s i j).trans (positive_or_iff c _ i j).symm)
  rw [if_pos (congrArg Prod.fst (h.bigonEquiv.symm_apply_apply (a', s))), ← hb, ← ht,
    h.colourMatrix_mergeFoam y, mul_comm,
    transferWeight_mul_colouringGauge hb ht hfb hfa
      (δ := fun i j => if IsPositiveAt i j (w.get c).1.1 (b.1 c.succ) then 1 else 0)
      (d := fun i j => if IsPositiveAt i j (w.get c).1.1 (b.1 c.succ) ∨
        IsPositiveAt j i (w.get c).1.1 (b.1 c.succ) then 1 else 0)
      (fun i => by rw [hχ i, h.mono_levelData a' s i]; simp) (fun i j hij => ?_)
      fun i j hij => h.even_circles_mergeFoam y hb ht hfb hfa hij.ne,
    prod_pairFactor_inv_sub (letter_lt w c) (y := b.1 c.succ) ?_ (fun _ _ _ => rfl)
      fun _ _ _ => rfl]
  · rfl
  · exact h.ne_colours (.inr rfl) b
  · rw [hχ' i j hij.ne, h.bi_levelData a' s i j, ← if_congr (positive_or_iff c _ i j) rfl rfl,
      if_congr (hp i j) rfl rfl]
    split_ifs <;> omega

end IsBigon

end BraidDrawing

end GlFoam

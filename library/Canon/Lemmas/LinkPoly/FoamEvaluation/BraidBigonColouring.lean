/-
The colourings at the two ends of a bigon of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonCycle
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebColourings
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceColouring

/-!
# Colourings round a bigon

Between the two rows of a bigon the colours of its two positions are constant.  So a colouring of
the resolution with two thick edges is one of the resolution with the last smoothed together with
the choice to exchange these two colours between the rows.  Both give the same colouring of the
collapsed web by a change of one pigment round the two cycles.

* `GlFoam.BraidDrawing.middleSwap`: the exchange between two rows.
* `GlFoam.BraidDrawing.IsBigon.bigonEquiv`: colourings with two thick edges as colourings with one
  and a choice.
* `GlFoam.BraidDrawing.IsBigon.exists_changes`: the colouring of the collapsed web.
* `GlFoam.BraidDrawing.IsBigon.eq_of_changes`: the colourings that meet in the collapsed web.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The pieces in a row of a strand are pieces of the strand. -/
theorem mem_strandPieces_of_mem (p : Fin m) {x : (diagram w).Piece} {i : ℕ} :
    ∀ j n, j ≤ i → i < j + n → x ∈ rowPieces w p i → x ∈ strandPieces w p j n
  | _, 0, h₁, h₂, _ => by omega
  | j, n + 1, h₁, h₂, hx => by
    rw [strandPieces, List.mem_append]
    rcases h₁.eq_or_lt with rfl | h
    · exact .inl hx
    · exact .inr (mem_strandPieces_of_mem p (j + 1) n h (by omega) hx)

/-- The level of the index with the value `j`. -/
theorem val_levelIndex_atIndex {j : ℕ} (hj : j < 2 * w.length) :
    (levelIndex w (atIndex w j)).1 = (j + 1) / 2 := by
  simp only [levelIndex, val_atIndex w (show j < turn w by simp only [turn]; omega)]
  omega

/-- Colours at the levels with those of two positions exchanged between the rows `c` and `c'`. -/
def middleSwap {K : Type*} (c c' : Fin w.length) (s : Bool)
    (a : Fin (w.length + 1) → Fin m → K) (l : Fin (w.length + 1)) : Fin m → K :=
  if s = true ∧ c.1 < l.1 ∧ l.1 ≤ c'.1 then a l ∘ Equiv.swap (lo w c) (hi w c) else a l

variable {w} {N : ℕ} {c c' : Fin w.length}

/-- The exchange is an involution. -/
theorem middleSwap_middleSwap {K : Type*} (s : Bool) (a : Fin (w.length + 1) → Fin m → K) :
    middleSwap w c c' s (middleSwap w c c' s a) = a := by
  funext l p
  unfold middleSwap
  split_ifs <;> simp

/-- Nothing is exchanged outside. -/
theorem middleSwap_of_outside {K : Type*} (s : Bool) (a : Fin (w.length + 1) → Fin m → K)
    {l : Fin (w.length + 1)} (h : l.1 ≤ c.1 ∨ c'.1 < l.1) : middleSwap w c c' s a l = a l :=
  if_neg (by omega)

/-- Nothing is exchanged away from the two positions. -/
theorem middleSwap_apply_of_ne {K : Type*} (s : Bool) (a : Fin (w.length + 1) → Fin m → K)
    (l : Fin (w.length + 1)) {p : Fin m} (h₁ : p ≠ lo w c) (h₂ : p ≠ hi w c) :
    middleSwap w c c' s a l p = a l p := by
  unfold middleSwap
  split_ifs
  · simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · rfl

/-- On the pieces the colours at the levels are the colouring of the web. -/
theorem webColour_toColouring {r : (diagram w).State} (a : LevelColouring w N r) :
    (diagram w).webColour ((diagram w).pieceThickness r) (toColouring w N r a).1 =
      pieceColour w N r a.1 := by
  funext x
  by_cases hx : (diagram w).pieceThickness r x = 0
  · refine (DrawnDiagram.webColour_of_absent (g := (diagram w).pieceThickness r) _ hx).trans ?_
    exact (Finset.card_eq_zero.1 (((isPieceColouring_pieceColour a.2).card x).trans hx)).symm
  · obtain ⟨e, rfl⟩ := DrawnDiagram.exists_supportAt (g := (diagram w).pieceThickness r) hx
    exact DrawnDiagram.webColour_supportAt (g := (diagram w).pieceThickness r) _ e

/-- The colours at the levels are pigments on pieces. -/
theorem isPieceColouring_levels {r : (diagram w).State} (a : LevelColouring w N r) :
    (diagram w).IsPieceColouring ((diagram w).pieceThickness r) (pieceColour w N r a.1) := by
  classical
  exact webColour_toColouring a ▸
    (DrawnDiagram.isPieceColouring_webColour_iff ((diagram w).isThinning_pieceThickness r)
      (γ := (toColouring w N r a).1)).2 (Finset.mem_filter.1 (toColouring w N r a).2).2

/-- The colours on the pieces determine those at the levels. -/
theorem eq_of_pieceColour {r : (diagram w).State} {a b : LevelColouring w N r}
    (h : pieceColour w N r a.1 = pieceColour w N r b.1) : a = b :=
  (toColouring_bijective w N r).1 (Subtype.ext (by
    show pieceColour w N r a.1 ∘ _ = pieceColour w N r b.1 ∘ _
    rw [h]))

variable {r r' : (diagram w).State}

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- The rows of `r` and `r'` are the same away from the last. -/
theorem wide_eq {d : Fin w.length} (hd : d ≠ c') : wide w r' d = wide w r d := by
  simp only [wide, h.agree d hd]

/-- Between the rows a strand at one of the two positions keeps its colour. -/
theorem level_const {s : (diagram w).State} (hs : s = r ∨ s = r')
    {a : Fin (w.length + 1) → Fin m → Fin N} (ha : ∀ d : Fin w.length, c < d → d < c' →
      ∀ p, (wide w s d = true → p ≠ lo w d ∧ p ≠ hi w d) → a d.succ p = a d.castSucc p)
    {p : Fin m} (hp : p = lo w c ∨ p = hi w c) :
    ∀ l : Fin (w.length + 1), c.1 < l.1 → l.1 ≤ c'.1 → a l p = a c.succ p := by
  intro l
  induction l using Fin.induction with
  | zero => intro hl; simp at hl
  | succ d ih =>
    intro h₁ h₂
    simp only [Fin.val_succ] at h₁ h₂
    rcases (Nat.lt_succ_iff.1 h₁).eq_or_lt with e | e
    · rw [Fin.ext e.symm (a := d) (b := c)]
    · rw [ha d (Fin.lt_def.2 e) (Fin.lt_def.2 (by omega)) p fun hd =>
        h.free hs hp d (by omega) (by omega) hd]
      exact ih (by simpa using e) (by simp only [Fin.val_castSucc]; omega)

/-- Between the rows the colours at the two positions are those below the first. -/
theorem level_eq {s : (diagram w).State} (hs : s = r ∨ s = r') (a : LevelColouring w N s)
    {p : Fin m} (hp : p = lo w c ∨ p = hi w c) {l : Fin (w.length + 1)} (h₁ : c.1 < l.1)
    (h₂ : l.1 ≤ c'.1) : a.1 l p = a.1 c.succ p := by
  refine h.level_const hs (a := a.1) (fun d _ _ q hq => ?_) hp l h₁ h₂
  have := a.2.2 d
  split_ifs at this with hd
  · exact colour_below_of_ne a.2 d (hq hd).1 (hq hd).2
  · rw [this]

/-- The two colours between the rows differ. -/
theorem ne_colours {s : (diagram w).State} (hs : s = r ∨ s = r') (a : LevelColouring w N s) :
    a.1 c.succ (lo w c) ≠ a.1 c.succ (hi w c) := by
  have := a.2.2 c
  rw [if_pos (by rcases hs with rfl | rfl; exacts [h.first, h.first'])] at this
  obtain ⟨hne, e | e⟩ := this <;> rw [e]
  · exact hne
  · simpa using hne.symm

/-- Exchanged colours are allowed with two thick edges. -/
theorem isLevelColouring_middleSwap (a : LevelColouring w N r) (s : Bool) :
    IsLevelColouring w N r' (middleSwap w c c' s a.1) := by
  have hc : c.1 < c'.1 := h.lt
  refine ⟨?_, fun d => ?_⟩
  · have := c'.isLt
    rw [middleSwap_of_outside s _ (.inr (by simp)),
      middleSwap_of_outside s _ (.inl (by simp)), a.2.1]
  have hd := a.2.2 d
  rcases lt_trichotomy d c' with hdc | rfl | hdc
  · rw [h.wide_eq (ne_of_lt hdc)]
    rcases lt_trichotomy d c with hd' | rfl | hd'
    · rw [middleSwap_of_outside s _ (l := d.succ) (.inl (Nat.succ_le_of_lt hd')),
        middleSwap_of_outside s _ (l := d.castSucc) (.inl (by simp only [Fin.val_castSucc]; omega))]
      exact hd
    · rw [if_pos h.first] at hd ⊢
      rw [middleSwap_of_outside s _ (l := d.castSucc) (.inl (le_refl d.1))]
      refine ⟨hd.1, ?_⟩
      have e : middleSwap w d c' s a.1 d.succ =
          if s = true then a.1 d.succ ∘ Equiv.swap (lo w d) (hi w d) else a.1 d.succ := by
        unfold middleSwap
        refine if_congr ⟨And.left, fun hs => ⟨hs, by simp, ?_⟩⟩ rfl rfl
        simpa using hc
      rw [e]
      rcases hd.2 with e | e <;> rw [e] <;> split_ifs <;> simp [Function.comp_assoc]
      exact .inl (funext fun p => by simp)
    · have h₁ : c.1 < d.castSucc.1 := hd'
      have h₂ : c.1 < d.succ.1 := by simp only [Fin.val_succ]; omega
      have h₃ : d.castSucc.1 ≤ c'.1 := le_of_lt hdc
      have h₄ : d.succ.1 ≤ c'.1 := Nat.succ_le_of_lt hdc
      simp only [middleSwap, h₁, h₂, h₃, h₄, and_true]
      split_ifs with hw hs
      · obtain ⟨hl, hh⟩ := h.far d hd' hdc hw
        rw [if_pos hw] at hd
        refine ⟨?_, hd.2.imp (fun e => by rw [e]) fun e => by
          rw [e]
          funext p
          simp only [Function.comp_apply]
          rw [Equiv.swap_apply_def (lo w d), Equiv.swap_apply_def (lo w c)]
          split_ifs <;> simp_all [Equiv.swap_apply_of_ne_of_ne, Ne.symm]⟩
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hl.1.symm hh.1.symm,
          Equiv.swap_apply_of_ne_of_ne hl.2.symm hh.2.symm]
        exact hd.1
      · rwa [if_pos hw] at hd
      · rw [if_neg hw] at hd
        rw [hd]
      · rwa [if_neg hw] at hd
  · rw [if_pos h.last']
    rw [if_neg (by simp [h.last])] at hd
    rw [middleSwap_of_outside s _ (l := d.succ) (.inr (Nat.lt_succ_self d.1)), hd]
    have hne : a.1 d.castSucc (lo w c) ≠ a.1 d.castSucc (hi w c) := by
      rw [h.level_eq (.inl rfl) a (.inl rfl) hc le_rfl,
        h.level_eq (.inl rfl) a (.inr rfl) hc le_rfl]
      exact h.ne_colours (.inl rfl) a
    simp only [middleSwap, h.lo_eq, h.hi_eq]
    split_ifs
    · refine ⟨by simpa using hne.symm, .inr (funext fun p => by simp)⟩
    · exact ⟨hne, .inl rfl⟩
  · rw [h.wide_eq (ne_of_gt hdc),
      middleSwap_of_outside s _ (l := d.succ) (.inr (Nat.lt_succ_of_lt hdc)),
      middleSwap_of_outside s _ (l := d.castSucc) (.inr hdc)]
    exact hd

/-- With the colours between exchanged where the last edge crosses, it may be smoothed. -/
theorem isLevelColouring_unswap (b : LevelColouring w N r') :
    IsLevelColouring w N r
      (middleSwap w c c' (decide (b.1 c'.succ ≠ b.1 c'.castSucc)) b.1) := by
  set s := decide (b.1 c'.succ ≠ b.1 c'.castSucc) with hs
  have hc : c.1 < c'.1 := h.lt
  refine ⟨?_, fun d => ?_⟩
  · have := c'.isLt
    rw [middleSwap_of_outside s _ (.inr (by simp)),
      middleSwap_of_outside s _ (.inl (by simp)), b.2.1]
  have hd := b.2.2 d
  rcases lt_trichotomy d c' with hdc | rfl | hdc
  · rw [h.wide_eq (ne_of_lt hdc)] at hd
    rcases lt_trichotomy d c with hd' | rfl | hd'
    · rw [middleSwap_of_outside s _ (l := d.succ) (.inl (Nat.succ_le_of_lt hd')),
        middleSwap_of_outside s _ (l := d.castSucc) (.inl (by simp only [Fin.val_castSucc]; omega))]
      exact hd
    · rw [if_pos h.first] at hd ⊢
      rw [middleSwap_of_outside s _ (l := d.castSucc) (.inl (le_refl d.1))]
      refine ⟨hd.1, ?_⟩
      unfold middleSwap
      rcases hd.2 with e | e <;> rw [e] <;> split_ifs <;> simp [Function.comp_assoc]
      exact .inl (funext fun p => by simp)
    · have h₁ : c.1 < d.castSucc.1 := hd'
      have h₂ : c.1 < d.succ.1 := by simp only [Fin.val_succ]; omega
      have h₃ : d.castSucc.1 ≤ c'.1 := le_of_lt hdc
      have h₄ : d.succ.1 ≤ c'.1 := Nat.succ_le_of_lt hdc
      simp only [middleSwap, h₁, h₂, h₃, h₄, and_true]
      split_ifs with hw hs'
      · obtain ⟨hl, hh⟩ := h.far d hd' hdc hw
        rw [if_pos hw] at hd
        refine ⟨?_, hd.2.imp (fun e => by rw [e]) fun e => by
          rw [e]
          funext p
          simp only [Function.comp_apply]
          rw [Equiv.swap_apply_def (lo w d), Equiv.swap_apply_def (lo w c)]
          split_ifs <;> simp_all [Equiv.swap_apply_of_ne_of_ne, Ne.symm]⟩
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hl.1.symm hh.1.symm,
          Equiv.swap_apply_of_ne_of_ne hl.2.symm hh.2.symm]
        exact hd.1
      · rwa [if_pos hw] at hd
      · rw [if_neg hw] at hd
        rw [hd]
      · rwa [if_neg hw] at hd
  · rw [if_neg (by simp [h.last]),
      middleSwap_of_outside s _ (l := d.succ) (.inr (Nat.lt_succ_self d.1))]
    rw [if_pos h.last'] at hd
    simp only [middleSwap]
    split_ifs with hsd
    · rcases hd.2 with e | e
      · exact absurd e (by simpa [hs] using hsd.1)
      · rw [e, h.lo_eq, h.hi_eq]
    · by_contra hne
      exact hsd ⟨by simpa [hs] using hne, hc, le_rfl⟩
  · rw [middleSwap_of_outside s _ (l := d.succ) (.inr (Nat.lt_succ_of_lt hdc)),
      middleSwap_of_outside s _ (l := d.castSucc) (.inr hdc)]
    rwa [h.wide_eq (ne_of_gt hdc)] at hd

/-- **Colourings with two thick edges** are those with one and a choice to exchange between. -/
noncomputable def bigonEquiv : LevelColouring w N r × Bool ≃ LevelColouring w N r' where
  toFun x := ⟨middleSwap w c c' x.2 x.1.1, h.isLevelColouring_middleSwap x.1 x.2⟩
  invFun b := ⟨⟨_, h.isLevelColouring_unswap b⟩, decide (b.1 c'.succ ≠ b.1 c'.castSucc)⟩
  left_inv := by
    rintro ⟨a, s⟩
    have hc : c.1 < c'.1 := h.lt
    have ha := a.2.2 c'
    rw [if_neg (by simp [h.last])] at ha
    have e : decide (middleSwap w c c' s a.1 c'.succ ≠ middleSwap w c c' s a.1 c'.castSucc) =
        s := by
      rw [middleSwap_of_outside s _ (l := c'.succ) (.inr (Nat.lt_succ_self c'.1)), ha]
      cases s
      · simp [middleSwap]
      · rw [decide_eq_true_iff]
        intro e
        have := congrFun e (lo w c)
        simp only [middleSwap, Fin.val_castSucc, hc, le_refl, and_self, if_true,
          Function.comp_apply, Equiv.swap_apply_left] at this
        rw [h.level_eq (.inl rfl) a (.inl rfl) hc le_rfl,
          h.level_eq (.inl rfl) a (.inr rfl) hc le_rfl] at this
        exact h.ne_colours (.inl rfl) a this
    refine Prod.ext (Subtype.ext ?_) e
    simp only [e, middleSwap_middleSwap]
  right_inv b := Subtype.ext (middleSwap_middleSwap _ _)

/-- The colours of the sides. -/
theorem pieceColour_side {s : (diagram w).State} (hs : s = r ∨ s = r') (a : LevelColouring w N s)
    {x : (diagram w).Piece} :
    (x ∈ leftSide w c c' → pieceColour w N s a.1 x = {a.1 c.succ (hi w c)}) ∧
      (x ∈ rightSide w c c' → pieceColour w N s a.1 x = {a.1 c.succ (lo w c)}) := by
  have hc : c.1 < c'.1 := h.lt
  have hfirst : wide w s c = true := by rcases hs with rfl | rfl; exacts [h.first, h.first']
  have hmid : ∀ {p}, p = lo w c ∨ p = hi w c → x ∈ betweenPieces w c c' p →
      pieceColour w N s a.1 x = {a.1 c.succ p} := by
    intro p hp hx
    have := c'.isLt
    obtain ⟨i, h₁, h₂, hi'⟩ := mem_strandPieces_cases w p _ _ (by omega) x hx
    rcases rowPieces_cases w p i with ⟨d, hd, hpd, e⟩ | ⟨d, hd, hpd, e⟩ | ⟨e, hpl⟩ <;>
      rw [e] at hi' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    · have hsm : wide w s d = false := by
        by_contra hw
        exact (h.free hs hp d (by omega) (by omega) (by simpa using hw)).1 hpd
      have e₀ := h.level_eq hs a hp (l := d.castSucc) (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega)
      have e₁ := h.level_eq hs a hp (l := d.succ) (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega)
      rw [hpd] at e₀ e₁ ⊢
      rcases hi' with rfl | rfl | rfl <;>
        simp [pieceColour, ladderPiece, ladderColour, hsm, e₀, e₁]
    · have hsm : wide w s d = false := by
        by_contra hw
        exact (h.free hs hp d (by omega) (by omega) (by simpa using hw)).2 hpd
      have e₀ := h.level_eq hs a hp (l := d.castSucc) (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega)
      have e₁ := h.level_eq hs a hp (l := d.succ) (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega)
      rw [hpd] at e₀ e₁ ⊢
      rcases hi' with rfl | rfl | rfl <;>
        simp [pieceColour, ladderPiece, ladderColour, hsm, e₀, e₁]
    · subst hi'
      have hpl' := isPlain_atIndex w (p := p) (by simp only [turn]; omega) hpl
      have hl := val_levelIndex_atIndex w (j := i) (by omega)
      simp only [pieceColour, Sum.elim_inl, if_pos hpl', Finset.singleton_inj]
      rw [show finProdFinEquiv.symm (seg w (atIndex w i) p) = (atIndex w i, p) from
        finProdFinEquiv.symm_apply_apply _]
      exact h.level_eq hs a hp (l := levelIndex w (atIndex w i)) (by omega) (by omega)
  have hlast : ∀ {p}, p = lo w c ∨ p = hi w c → a.1 c'.castSucc p = a.1 c.succ p := fun hp =>
    h.level_eq hs a hp hc le_rfl
  constructor <;> intro hx <;> simp only [mem_leftSide, mem_rightSide] at hx <;>
    rcases hx with rfl | hx | rfl
  · simp [pieceColour, ladderPiece, ladderColour, hfirst]
  · exact hmid (.inr rfl) hx
  · have := hlast (.inr rfl)
    by_cases hw : wide w s c' = true <;>
      simp [pieceColour, ladderPiece, ladderColour, hw, h.hi_eq, this]
  · simp [pieceColour, ladderPiece, ladderColour, hfirst]
  · exact hmid (.inl rfl) hx
  · have := hlast (.inl rfl)
    by_cases hw : wide w s c' = true <;>
      simp [pieceColour, ladderPiece, ladderColour, hw, h.lo_eq, this]

/-- Off the two cycles nothing changes. -/
theorem pieceColour_middleSwap (a : LevelColouring w N r) (s : Bool) {x : (diagram w).Piece}
    (hL : x ∉ leftSide w c c') (hR : x ∉ rightSide w c c') (h5 : x ≠ ladderPiece w c 5)
    (hd : ∀ k : Fin 8, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 → x ≠ ladderPiece w c' k) :
    pieceColour w N r' (middleSwap w c c' s a.1) x = pieceColour w N r a.1 x := by
  have hc : c.1 < c'.1 := h.lt
  have hin : ∀ {p i}, p = lo w c ∨ p = hi w c → 2 * c.1 + 1 ≤ i → i < 2 * c'.1 →
      x ∉ rowPieces w p i := by
    intro p i hp h₁ h₂ hx
    have := mem_strandPieces_of_mem w p (2 * c.1 + 1) (2 * c'.1 - (2 * c.1 + 1)) h₁ (by omega) hx
    rcases hp with rfl | rfl
    · exact hR (mem_rightSide.2 (.inr (.inl this)))
    · exact hL (mem_leftSide.2 (.inr (.inl this)))
  rcases x with e | ⟨d, k⟩
  · obtain ⟨j, p, rfl⟩ := exists_seg w e
    by_cases hpl : (diagram w).IsPlain (seg w j p)
    swap
    · simp [pieceColour, hpl]
    simp only [pieceColour, Sum.elim_inl, if_pos hpl, pointColour, Finset.singleton_inj]
    rw [show finProdFinEquiv.symm (seg w j p) = (j, p) from finProdFinEquiv.symm_apply_apply _]
    by_cases hp : p = lo w c ∨ p = hi w c
    swap
    · exact middleSwap_apply_of_ne s _ _ (fun e => hp (.inl e)) fun e => hp (.inr e)
    rw [middleSwap_of_outside]
    by_contra hcon
    simp only [levelIndex, not_or, not_le, not_lt] at hcon
    have hj : j.1 ≠ 2 * c'.1 := fun e => by
      refine (not_isPlain_seg_iff w j p).2 ⟨c', Fin.ext e, ?_⟩ hpl
      rwa [h.lo_eq, h.hi_eq]
    have hlen := c'.isLt
    refine hin hp (i := j.1) (by omega) (by omega) ?_
    have hje : atIndex w j.1 = j := Fin.ext (val_atIndex w j.isLt)
    rcases rowPieces_cases w p j.1 with ⟨d', hd', hpd, e⟩ | ⟨d', hd', hpd, e⟩ | ⟨e, -⟩
    · exact absurd hpl ((not_isPlain_seg_iff w j p).2 ⟨d', Fin.ext hd', .inl hpd⟩)
    · exact absurd hpl ((not_isPlain_seg_iff w j p).2 ⟨d', Fin.ext hd', .inr hpd⟩)
    · rw [e, hje]
      simp
  change Fin w.length at d
  show ladderColour w N r' _ d k = ladderColour w N r a.1 d k
  rcases eq_or_ne d c' with rfl | hdc
  · have : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 := by
      have := hd k
      fin_cases k <;> simp_all [ladderPiece]
    rcases this with rfl | rfl | hk
    · exact absurd (mem_leftSide.2 (.inr (.inr rfl))) hL
    · exact absurd (mem_rightSide.2 (.inr (.inr rfl))) hR
    · rcases hk with rfl | rfl <;>
        simp [ladderColour, h.last, h.last', middleSwap_of_outside]
  simp only [ladderColour, h.wide_eq hdc]
  by_cases hout : d.1 < c.1 ∨ c'.1 < d.1
  · rw [middleSwap_of_outside s _ (l := d.castSucc) (by
        simp only [Fin.val_castSucc]; omega),
      middleSwap_of_outside s _ (l := d.succ) (by simp only [Fin.val_succ]; omega)]
  rcases eq_or_ne d c with rfl | hdc₀
  · have : k.1 ≤ 4 := by
      by_contra hk
      have : k = 5 ∨ k = 6 ∨ k = 7 := by fin_cases k <;> simp at hk ⊢
      rcases this with rfl | rfl | rfl
      · exact h5 rfl
      · exact hR (mem_rightSide.2 (.inl rfl))
      · exact hL (mem_leftSide.2 (.inl rfl))
    rw [middleSwap_of_outside s _ (l := d.castSucc) (.inl le_rfl), if_pos h.first,
      if_pos h.first]
    fin_cases k <;> simp at this ⊢
  have h₁ : c.1 < d.1 := by
    have := Fin.val_ne_of_ne hdc₀
    omega
  have h₂ : d.1 < c'.1 := by
    have := Fin.val_ne_of_ne hdc
    omega
  by_cases hw : wide w r d = true
  · obtain ⟨hl, hh⟩ := h.far d h₁ h₂ hw
    simp only [hw, if_true, middleSwap_apply_of_ne s a.1 _ hl.1.symm hh.1.symm,
      middleSwap_apply_of_ne s a.1 _ hl.2.symm hh.2.symm]
  simp only [hw, Bool.false_eq_true, if_false]
  by_cases hk : k = 4 ∨ k = 5
  · rcases hk with rfl | rfl <;> simp
  have key : ∀ q, (q = lo w d ∧ (k = 1 ∨ k = 3 ∨ k = 6)) ∨
      (q = hi w d ∧ (k = 0 ∨ k = 2 ∨ k = 7)) →
      ∀ l, middleSwap w c c' s a.1 l q = a.1 l q := by
    intro q hq l
    by_cases hp : q = lo w c ∨ q = hi w c
    · refine absurd ?_ (hin hp (i := 2 * d.1) (by omega) (by omega))
      rcases rowPieces_cases w q (2 * d.1) with ⟨d', hd', hpd, e⟩ | ⟨d', hd', hpd, e⟩ | ⟨-, e⟩
      case inr.inr =>
        exact absurd (hq.imp And.left And.left) (not_or.2 (e d rfl))
      all_goals
        obtain rfl : d = d' := Fin.ext (by omega)
        rw [e]
        rcases hq with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
        all_goals first
          | exact absurd hpd (lo_ne_hi w d)
          | exact absurd hpd (lo_ne_hi w d).symm
          | (rcases hk with rfl | rfl | rfl <;> simp [ladderPiece])
    · exact middleSwap_apply_of_ne s _ _ (fun e => hp (.inl e)) fun e => hp (.inr e)
  fin_cases k <;> simp at hk <;> simp [key]

end IsBigon

end BraidDrawing

end GlFoam

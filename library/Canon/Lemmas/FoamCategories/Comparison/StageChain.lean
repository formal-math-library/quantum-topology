/-
The equivalence of a stage, layer by layer.
-/
import Canon.Lemmas.FoamCategories.Comparison.ConcatWebs
import Canon.Lemmas.FoamCategories.Comparison.StageParts
import Canon.Lemmas.FoamCategories.Comparison.StageValue

/-!
# The equivalence of a stage along its layers

The word of a stage has the words of the layers as parts, the last layer first.  With one chosen
equivalence for each layer at each state this makes one equivalence of the word of a stage with its
glued web at every tuple of states, and its inverse takes the segments of a layer to the places of
that layer.

* `FoamCat.layerEquiv`: the equivalence of one layer at a state.
* `FoamCat.stageEquiv`: **the equivalence of a stage.**
* `FoamCat.invMap_stageEquiv`: **it is that of each layer.**
-/

noncomputable section

namespace FoamCat

open PresentedBicategory SymModel

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col}

/-- A map of segments keeps the joins. -/
theorem SegmentMap.eqvGen_seg (f : SegmentMap W W') {s t : B ⊕ W.Inner}
    (h : Relation.EqvGen W.Straight s t) : Relation.EqvGen W'.Straight (f.seg s) (f.seg t) := by
  refine eqvGen_map (fun s t hst => ?_) h
  obtain ⟨v, ho, hi⟩ := hst
  have key : ∀ {a b : B ⊕ W'.Inner}, W'.JoinedLists [a] [b] →
      Relation.EqvGen W'.Straight a b := by
    rintro a b ⟨m, hp, hm⟩
    obtain rfl := List.singleton_perm.1 hp
    exact (List.forall₂_cons.1 hm).1
  have hv := f.vertex v
  rw [ho, hi] at hv
  rcases hv with hj | ⟨v', ho', hi'⟩
  · exact key hj
  · obtain ⟨a, ha⟩ : ∃ a, W'.live (W'.outs v') = [a] := by
      obtain ⟨m, hp, hm⟩ := ho'
      exact List.length_eq_one_iff.1 (hm.length_eq.symm.trans (hp.length_eq.symm.trans rfl))
    obtain ⟨b, hb⟩ : ∃ b, W'.live (W'.ins v') = [b] := by
      obtain ⟨m, hp, hm⟩ := hi'
      exact List.length_eq_one_iff.1 (hm.length_eq.symm.trans (hp.length_eq.symm.trans rfl))
    rw [ha] at ho'
    rw [hb] at hi'
    exact .trans _ _ _ (key ho') (.trans _ _ _ (.rel _ _ ⟨v', ha, hb⟩) (.symm _ _ (key hi')))

end MarkedWeb

variable {n : ℕ} {w : List WebStep} {l l' : List ℕ}

/-- Segments at one place are joined. -/
theorem eqvGen_of_segmentPlace_eq (h : wordAct (webAct n) w (some l) = some l')
    (hcol : ∀ b, endColour l l' b ≠ 0) {g g' : WordSegment n w l l'}
    (e : segmentPlace g = segmentPlace g') : Relation.EqvGen (wordWeb h).Straight g g' := by
  have key : ∀ g : WordSegment n w l l', ∃ y : RegionPlace n w l,
      ((y.1 : ℕ), (y.2 : ℕ)) = segmentPlace g ∧
        Relation.EqvGen (wordWeb h).Straight g (Sum.inr y) := by
    rintro ((a | a) | y)
    · have e : (regionLabels n w l w.length).length = l.length :=
        congrArg List.length regionLabels_length
      exact ⟨⟨Fin.last _, Fin.cast e.symm a⟩, rfl, eqvGen_end h _ (hcol _) _ rfl⟩
    · have e : (regionLabels n w l 0).length = l'.length :=
        congrArg List.length (regionLabels_zero h)
      exact ⟨⟨⟨0, Nat.succ_pos _⟩, Fin.cast e.symm a⟩, rfl, eqvGen_end h _ (hcol _) _ rfl⟩
    · exact ⟨y, rfl, .refl _⟩
  obtain ⟨y, hy, hgy⟩ := key g
  obtain ⟨y', hy', hgy'⟩ := key g'
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((hy.trans e).trans hy'.symm)
  obtain rfl := regionPlace_ext h₁ h₂
  exact .trans _ _ _ hgy (.symm _ _ hgy')

variable {M : ℕ} {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}

/-- The word of a layer leads on under a greater bound of the labels. -/
theorem wordAct_layer (hn : 0 < n) (hM : n ≤ M) (l : TokenLayer n) (t : TokenLayer.State l)
    (ht : TokenLayer.Fitting l t) :
    wordAct (webAct M) (TokenLayer.word l t) (some ((TokenLayer.dom l).map tokenLabel)) =
      some ((TokenLayer.cod l).map tokenLabel) :=
  wordAct_webAct_mono hM (TokenLayer.wordAct_word hn l t ht)

/-- The labels of tokens are positive. -/
theorem endColour_tokenLabel_ne_zero (hn : 0 < n) (u v : List (Option (Strand n))) :
    ∀ b, endColour (u.map tokenLabel) (v.map tokenLabel) b ≠ 0 := by
  have key : ∀ (u : List (Option (Strand n))) (c : ℕ), c ∈ u.map tokenLabel → c ≠ 0 :=
    fun u c hc => by
      rw [← eraseZeros_map_tokenLabel hn] at hc
      simpa [eraseZeros] using (List.mem_filter.1 hc).2
  rintro (a | a)
  · exact key u _ (List.getElem_mem _)
  · exact key v _ (List.getElem_mem _)

/-- The words of the layers from the layer `k` on, the last first. -/
def wordsFrom (τ : StageStates ls) (k : ℕ) : List WebStep :=
  ((List.ofFn fun i : Fin ls.length => TokenLayer.word _ (τ i)).drop k).reverse.flatten

/-- The words of the layers before the layer `k`, the last first. -/
def wordsBefore (τ : StageStates ls) (k : ℕ) : List WebStep :=
  ((List.ofFn fun i : Fin ls.length => TokenLayer.word _ (τ i)).take k).reverse.flatten

/-- The words from a layer on. -/
theorem wordsFrom_eq (τ : StageStates ls) (i : Fin ls.length) :
    wordsFrom τ i = wordsFrom τ (i + 1) ++ TokenLayer.word _ (τ i) := by
  rw [wordsFrom, List.drop_eq_getElem_cons (by simp), List.getElem_ofFn]
  simp [wordsFrom]

/-- The word of a stage around a layer. -/
theorem stageWord_eq_append (τ : StageStates ls) (i : Fin ls.length) :
    stageWord ls τ =
      wordsFrom τ (i + 1) ++ TokenLayer.word _ (τ i) ++ wordsBefore τ i := by
  rw [← wordsFrom_eq, stageWord_eq_flatten, wordsFrom, wordsBefore, ← List.flatten_append,
    ← List.reverse_append, List.take_append_drop]

/-- The words before a layer lead to its tokens. -/
theorem wordAct_wordsBefore (hn : 0 < n) (hM : n ≤ M) (h : IsTokenPath u ls v) (τ : StageStates ls)
    (hτ : ∀ i, TokenLayer.Fitting _ (τ i)) : ∀ k ≤ ls.length,
    wordAct (webAct M) (wordsBefore τ k) (some (u.map tokenLabel)) =
      some ((tokensAt u ls k).map tokenLabel) := by
  intro k
  induction k with
  | zero => exact fun _ => by simp [wordsBefore, wordAct, tokensAt]
  | succ k ih =>
    intro hk
    rw [wordsBefore, List.take_add_one, List.getElem?_ofFn,
      dif_pos (show k < ls.length from hk), Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.flatten_cons, wordAct_append]
    rw [← wordsBefore, ih (Nat.le_of_succ_le hk), tokensAt_eq_dom h k hk, tokensAt_succ u ls k hk]
    exact wordAct_layer hn hM _ _ (hτ ⟨k, hk⟩)

variable (h : IsTokenPath u ls v) (hL : 0 < ls.length) (τ : StageStates ls)
  (hτ : ∀ i, TokenLayer.Fitting _ (τ i))

/-- The place in the word of a stage where a layer stands. -/
def layerOffset (i : Fin ls.length) : ℕ :=
  (wordsFrom τ (i + 1)).length

/-- The place in the word of a stage of a mark. -/
def markPlace (x : StageMark u ls) : ℕ × ℕ :=
  ((wordsFrom τ x.1).length, x.2)

/-- The words from a layer on are as long as those from the next and its word. -/
theorem length_wordsFrom (i : Fin ls.length) :
    (wordsFrom τ i).length = layerOffset τ i + (TokenLayer.word _ (τ i)).length := by
  rw [wordsFrom_eq, List.length_append]
  rfl

/-- Fewer layers have shorter words. -/
theorem length_wordsFrom_le {k k' : ℕ} (hk : k ≤ k') :
    (wordsFrom τ k').length ≤ (wordsFrom τ k).length := by
  induction hk with
  | refl => exact le_rfl
  | @step k' _ ih =>
    refine le_trans ?_ ih
    rcases Nat.lt_or_ge k' ls.length with hk | hk
    · rw [length_wordsFrom τ ⟨k', hk⟩]
      exact Nat.le_add_right _ _
    · simp [wordsFrom, List.drop_eq_nil_of_le (show (List.ofFn fun i : Fin ls.length =>
        TokenLayer.word _ (τ i)).length ≤ k' + 1 by simp; omega)]

/-- Every step of the word of a stage lies in a layer. -/
theorem exists_layerOffset_le (r : ℕ) (hr : r < (wordsFrom τ 0).length) :
    ∃ i, layerOffset τ i ≤ r ∧ r < layerOffset τ i + (TokenLayer.word _ (τ i)).length := by
  suffices key : ∀ d k, k + d = ls.length → r < (wordsFrom τ k).length →
      ∃ i, layerOffset τ i ≤ r ∧ r < layerOffset τ i + (TokenLayer.word _ (τ i)).length from
    key ls.length 0 (Nat.zero_add _) hr
  intro d
  induction d with
  | zero =>
    intro k hk hr
    simp [wordsFrom, List.drop_eq_nil_of_le (show (List.ofFn fun i : Fin ls.length =>
      TokenLayer.word _ (τ i)).length ≤ k by simp; omega)] at hr
  | succ d ih =>
    intro k hk hr
    by_cases hlt : r < (wordsFrom τ (k + 1)).length
    · exact ih (k + 1) (by omega) hlt
    · exact ⟨⟨k, by omega⟩, not_lt.1 hlt, length_wordsFrom τ ⟨k, by omega⟩ ▸ hr⟩

include h in
/-- A layer stands in the word of its stage. -/
theorem isSubwordAt_layer (hn : 0 < n) (hM : n ≤ M) (hτ : ∀ i, TokenLayer.Fitting _ (τ i))
    (i : Fin ls.length) :
    IsSubwordAt M (layerOffset τ i) (TokenLayer.word _ (τ i)) (stageWord ls τ)
      ((TokenLayer.dom ls[(i : ℕ)]).map tokenLabel) (u.map tokenLabel) := by
  rw [stageWord_eq_append τ i, ← tokensAt_eq_dom h i i.isLt]
  exact isSubwordAt_middle (wordAct_wordsBefore hn hM h τ hτ i i.isLt.le)

/-- The steps of a layer are those of the word of its stage. -/
theorem getElem_stageWord (i : Fin ls.length) (r : ℕ)
    (hr : r < (TokenLayer.word _ (τ i)).length)
    (hr' : layerOffset τ i + r < (stageWord ls τ).length) :
    (stageWord ls τ)[layerOffset τ i + r] = (TokenLayer.word _ (τ i))[r] := by
  refine (List.getElem_of_eq (stageWord_eq_append τ i) hr').trans ?_
  simp [layerOffset, hr]

/-- The equivalence of one layer at a state. -/
def layerEquiv (hn : 0 < n) (hM : n ≤ M) (l : TokenLayer n) (t : TokenLayer.State l)
    (ht : TokenLayer.Fitting l t) :
    MarkedWeb.SegmentEquiv (wordWeb (wordAct_layer hn hM l t ht)) (oneLayer ht) :=
  Classical.choice (nonempty_segmentEquiv_stage (isTokenPath_singleton l) Nat.one_pos
    (singleState l t) (fitting_singleState l t ht) hn (wordAct_layer hn hM l t ht))

include hτ in
/-- One layer keeps its marks. -/
theorem straight_layerSegment (i : Fin ls.length)
    {s t : StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)]) ⊕
      (oneLayer (hτ i)).Inner} (hst : Relation.EqvGen (oneLayer (hτ i)).Straight s t) :
    Relation.EqvGen (stageWeb h hL τ hτ).Straight (layerSegment h hL τ hτ i s)
      (layerSegment h hL τ hτ i t) := by
  refine MarkedWeb.eqvGen_map (fun a b hab => ?_) hst
  obtain ⟨y, ho, hi⟩ := hab
  obtain ⟨y', eo, ei⟩ := exists_vertex_layerSegment h hL τ hτ i y
  refine .rel _ _ ⟨y', ?_, ?_⟩
  · rw [eo, MarkedWeb.live_map (colour_layerSegment h hL τ hτ i), ho]
    rfl
  · rw [ei, MarkedWeb.live_map (colour_layerSegment h hL τ hτ i), hi]
    rfl

include hτ in
/-- The map of a layer takes an end to its mark. -/
theorem layerSegment_seg_inl (hn : 0 < n) (hM : n ≤ M) (i : Fin ls.length)
    (b : StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)])) :
    layerSegment h hL τ hτ i ((layerEquiv hn hM _ _ (hτ i)).toMap.seg (Sum.inl b)) =
      markSegment h hL τ hτ (layerMark h i (layerEndPlace _ b)) :=
  congrArg (layerSegment h hL τ hτ i) ((layerEquiv hn hM _ _ (hτ i)).toMap.seg_inl b)

omit τ in
/-- Marks with the same coordinates are equal. -/
theorem stageMark_ext {x y : StageMark u ls} (h₁ : (x.1 : ℕ) = y.1) (h₂ : (x.2 : ℕ) = y.2) :
    x = y := by
  obtain ⟨r, p⟩ := x
  obtain ⟨r', p'⟩ := y
  obtain rfl : r = r' := Fin.ext h₁
  obtain rfl : p = p' := Fin.ext h₂
  rfl

include h in
/-- An end of a layer stands at the place of its mark. -/
theorem segmentPlace_layerEnd (hn : 0 < n) (hM : n ≤ M) (i : Fin ls.length)
    (b : StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)])) :
    segmentPlace (subwordSegment (l₁ := v.map tokenLabel) (isSubwordAt_layer h τ hn hM hτ i)
      (wordAct_layer hn hM _ _ (hτ i)) (Sum.inl b)) =
      markPlace τ (layerMark h i (layerEndPlace _ b)) := by
  rcases b with a | a
  · exact Prod.ext (length_wordsFrom τ i).symm rfl
  · rfl

include hτ in
/-- Marks at one place are joined. -/
theorem eqvGen_markSegment (hn : 0 < n) (hM : n ≤ M) {x y : StageMark u ls} (hxy : (x.1 : ℕ) ≤ y.1)
    (e : markPlace τ x = markPlace τ y) :
    Relation.EqvGen (stageWeb h hL τ hτ).Straight (markSegment h hL τ hτ x)
      (markSegment h hL τ hτ y) := by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy
  clear hxy e
  induction d generalizing x with
  | zero =>
    rw [stageMark_ext hd.symm e₂]
    exact .refl _
  | succ d ih =>
    have hi : (x.1 : ℕ) < ls.length := by
      have := y.1.isLt
      omega
    have h₁ := length_wordsFrom_le τ (show (x.1 : ℕ) ≤ x.1 + 1 by omega)
    have h₂ := length_wordsFrom_le τ (show (x.1 : ℕ) + 1 ≤ y.1 by omega)
    have h₃ : (wordsFrom τ x.1).length =
        (wordsFrom τ (x.1 + 1)).length + (TokenLayer.word _ (τ ⟨x.1, hi⟩)).length :=
      length_wordsFrom τ ⟨x.1, hi⟩
    have hnil : TokenLayer.word _ (τ ⟨x.1, hi⟩) = [] := List.length_eq_zero_iff.1 (by omega)
    have hlab := wordAct_layer hn hM _ _ (hτ ⟨x.1, hi⟩)
    rw [hnil] at hlab
    have hlab' : (TokenLayer.dom ls[(x.1 : ℕ)]).map tokenLabel =
        (TokenLayer.cod ls[(x.1 : ℕ)]).map tokenLabel := Option.some.inj hlab
    have hlen := congrArg List.length hlab'
    simp only [List.length_map] at hlen
    have ha : (x.2 : ℕ) < (TokenLayer.dom ls[(x.1 : ℕ)]).length := by
      rw [← tokensAt_eq_dom h x.1 hi]
      exact x.2.isLt
    have hb : (x.2 : ℕ) < (TokenLayer.cod ls[(x.1 : ℕ)]).length := hlen ▸ ha
    let i : Fin ls.length := ⟨x.1, hi⟩
    let a : StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)]) :=
      .inl (Fin.cast (List.length_map tokenLabel).symm ⟨x.2, ha⟩)
    let b : StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)]) :=
      .inr (Fin.cast (List.length_map tokenLabel).symm ⟨x.2, hb⟩)
    have hj := straight_layerSegment h hL τ hτ i
      ((layerEquiv hn hM _ _ (hτ i)).toMap.eqvGen_seg (eqvGen_of_segmentPlace_eq
        (wordAct_layer hn hM _ _ (hτ i)) (endColour_tokenLabel_ne_zero hn _ _)
        (g := Sum.inl a) (g' := Sum.inl b) (Prod.ext (show (TokenLayer.word _ (τ i)).length = 0 by
          rw [hnil]; rfl) rfl)))
    replace hj : Relation.EqvGen (stageWeb h hL τ hτ).Straight
        (markSegment h hL τ hτ (layerMark h i (layerEndPlace _ a)))
        (markSegment h hL τ hτ (layerMark h i (layerEndPlace _ b))) := by
      rwa [← layerSegment_seg_inl h hL τ hτ hn hM i a, ← layerSegment_seg_inl h hL τ hτ hn hM i b]
    refine .trans _ (markSegment h hL τ hτ (layerMark h i (layerEndPlace _ b))) _ ?_ (ih
      (x := layerMark h i (layerEndPlace _ b)) ?_ ?_ ?_)
    · rw [stageMark_ext (x := x) (y := layerMark h i (layerEndPlace _ a)) rfl rfl]
      exact hj
    · show (wordsFrom τ (x.1 + 1)).length = _
      omega
    · exact e₂
    · show (y.1 : ℕ) = (x.1 : ℕ) + 1 + d
      omega

variable (hn : 0 < n) (hM : n ≤ M)
  (hw : wordAct (webAct M) (stageWord ls τ) (some (u.map tokenLabel)) = some (v.map tokenLabel))

/-- **The layers of a stage are parts of its word.** -/
theorem webParts_stage : WebParts hw (stageWeb h hL τ hτ)
    (fun i => wordAct_layer hn hM _ _ (hτ i)) (layerOffset τ)
    (fun i => isSubwordAt_layer h τ hn hM hτ i) (fun i => layerEquiv hn hM _ _ (hτ i))
    (fun i => layerSegment h hL τ hτ i) where
  step i r hr := getElem_stageWord τ i r hr _
  step_cover r hr := exists_layerOffset_le τ r (by
    rwa [show wordsFrom τ 0 = stageWord ls τ by simp [wordsFrom, stageWord_eq_flatten]])
  region := by
    intro x
    obtain ⟨i, hi₁, hi₂⟩ : ∃ i, layerOffset τ i ≤ x.1 ∧
        (x.1 : ℕ) ≤ layerOffset τ i + (TokenLayer.word _ (τ i)).length := by
      have e : wordsFrom τ 0 = stageWord ls τ := by simp [wordsFrom, stageWord_eq_flatten]
      have hx := x.1.isLt
      rcases Nat.lt_or_ge x.1 (stageWord ls τ).length with hlt | hge
      · obtain ⟨i, h₁, h₂⟩ := exists_layerOffset_le τ x.1 (e.symm ▸ hlt)
        exact ⟨i, h₁, h₂.le⟩
      · have h₀ : (stageWord ls τ).length =
            layerOffset τ ⟨0, hL⟩ + (TokenLayer.word _ (τ ⟨0, hL⟩)).length :=
          (congrArg List.length e).symm.trans (length_wordsFrom τ ⟨0, hL⟩)
        exact ⟨⟨0, hL⟩, by omega, by omega⟩
    refine ⟨i, Sum.inr ⟨⟨x.1 - layerOffset τ i, by omega⟩, ⟨x.2, ?_⟩⟩, ?_⟩
    · rw [← (isSubwordAt_layer h τ hn hM hτ i).labels (x.1 - layerOffset τ i) (by omega),
        Nat.add_sub_cancel' hi₁]
      exact x.2.isLt
    · exact congrArg Sum.inr (regionPlace_ext
        (show layerOffset τ i + ((x.1 : ℕ) - layerOffset τ i) = x.1 by omega) rfl)
  colour_emb i s := colour_layerSegment h hL τ hτ i s
  vertex i a := exists_vertex_layerSegment h hL τ hτ i a
  vertex_cover y := exists_layer_vertex h hL τ hτ y
  inner := by
    intro y
    rcases exists_pieceInner h hL τ hτ y with ⟨s, rfl⟩ | ⟨⟨i, idx⟩, s, rfl⟩
    · obtain ⟨⟨r, hr⟩, a⟩ := s
      have hi : r < ls.length := by omega
      refine ⟨⟨r, hi⟩, Sum.inl (Sum.inr (Fin.cast (by
        rw [List.length_map, ← tokensAt_succ u ls r hi]) a)), ?_⟩
      have e : markEquiv h hL (layerMark h ⟨r, hi⟩ (.inr (Fin.cast (congrArg List.length
          (tokensAt_succ u ls r hi)) a))) = Sum.inr ⟨⟨r, hr⟩, a⟩ :=
        (Equiv.eq_symm_apply _).1 rfl
      exact congrArg (Sum.map id Sum.inl) e
    · exact ⟨i, _, layerSegment_pieceSegment h hL τ hτ i idx (Sum.inr s)⟩
  ends := by
    rintro (a | a)
    · have ha : (a : ℕ) < (TokenLayer.dom ls[0]).length := by
        rw [← tokensAt_eq_dom h 0 hL, tokensAt]
        simpa using a.isLt
      refine ⟨⟨0, hL⟩, Sum.inl (Fin.cast (List.length_map tokenLabel).symm ⟨a, ha⟩), ?_, ?_⟩
      · have e : markEquiv h hL (layerMark h ⟨0, hL⟩ (.inl ⟨a, ha⟩)) = Sum.inl (Sum.inl a) :=
          (Equiv.eq_symm_apply _).1 rfl
        exact congrArg (Sum.map id Sum.inl) e
      · refine (segmentPlace_layerEnd h τ hτ hn hM _ _).trans (Prod.ext ?_ rfl)
        show (wordsFrom τ 0).length = (stageWord ls τ).length
        simp [wordsFrom, stageWord_eq_flatten]
    · have hlast : ls.length - 1 < ls.length := by omega
      have ha : (a : ℕ) < (TokenLayer.cod ls[ls.length - 1]).length := by
        have e := tokensAt_succ u ls (ls.length - 1) hlast
        rw [show ls.length - 1 + 1 = ls.length by omega, tokensAt_length h] at e
        rw [← e]
        simpa using a.isLt
      refine ⟨⟨ls.length - 1, hlast⟩, Sum.inr (Fin.cast (List.length_map tokenLabel).symm ⟨a, ha⟩),
        ?_, ?_⟩
      · have e : markEquiv h hL (layerMark h ⟨ls.length - 1, hlast⟩ (.inr ⟨a, ha⟩)) =
            Sum.inl (Sum.inr a) :=
          (Equiv.eq_symm_apply _).1 (stageMark_ext (show ls.length - 1 + 1 = ls.length by omega)
            rfl)
        exact congrArg (Sum.map id Sum.inl) e
      · refine (segmentPlace_layerEnd h τ hτ hn hM _ _).trans (Prod.ext ?_ rfl)
        show (wordsFrom τ (ls.length - 1 + 1)).length = 0
        rw [show ls.length - 1 + 1 = ls.length by omega, wordsFrom,
          List.drop_eq_nil_of_le (by simp)]
        rfl
  colour_end := endColour_tokenLabel_ne_zero hn u v
  agree := by
    intro i j g g' e
    have e' := congrArg segmentPlace e
    simp only [subwordSegment, segmentPlace, Sum.elim_inr, Prod.mk.injEq] at e'
    have same : ∀ i (g g' : WordSegment M (TokenLayer.word _ (τ i))
        ((TokenLayer.dom ls[(i : ℕ)]).map tokenLabel)
        ((TokenLayer.cod ls[(i : ℕ)]).map tokenLabel)),
        segmentPlace g = segmentPlace g' → Relation.EqvGen (stageWeb h hL τ hτ).Straight
          (layerSegment h hL τ hτ i ((layerEquiv hn hM _ _ (hτ i)).toMap.seg g))
          (layerSegment h hL τ hτ i ((layerEquiv hn hM _ _ (hτ i)).toMap.seg g')) :=
      fun i g g' e => straight_layerSegment h hL τ hτ i
        ((layerEquiv hn hM _ _ (hτ i)).toMap.eqvGen_seg (eqvGen_of_segmentPlace_eq _
          (endColour_tokenLabel_ne_zero hn _ _) e))
    have cross : ∀ (i j : Fin ls.length) (g : WordSegment M (TokenLayer.word _ (τ i))
          ((TokenLayer.dom ls[(i : ℕ)]).map tokenLabel)
          ((TokenLayer.cod ls[(i : ℕ)]).map tokenLabel))
        (g' : WordSegment M (TokenLayer.word _ (τ j))
          ((TokenLayer.dom ls[(j : ℕ)]).map tokenLabel)
          ((TokenLayer.cod ls[(j : ℕ)]).map tokenLabel)),
        (i : ℕ) < j → layerOffset τ i + (segmentPlace g).1 = layerOffset τ j + (segmentPlace g').1 →
          (segmentPlace g).2 = (segmentPlace g').2 →
        Relation.EqvGen (stageWeb h hL τ hτ).Straight
          (layerSegment h hL τ hτ i ((layerEquiv hn hM _ _ (hτ i)).toMap.seg g))
          (layerSegment h hL τ hτ j ((layerEquiv hn hM _ _ (hτ j)).toMap.seg g')) := by
      intro i j g g' hij e₁ e₂
      have h₁ := length_wordsFrom τ j
      have h₂ := length_wordsFrom_le τ (show (i : ℕ) + 1 ≤ j by omega)
      obtain ⟨hg₁, hg₂⟩ := segmentPlace_lt (wordAct_layer hn hM _ _ (hτ i)) g
      obtain ⟨hg₃, hg₄⟩ := segmentPlace_lt (wordAct_layer hn hM _ _ (hτ j)) g'
      simp only [layerOffset] at h₁ e₁
      have hg : (segmentPlace g).1 = 0 := by omega
      have hg' : (segmentPlace g').1 = (TokenLayer.word _ (τ j)).length := by omega
      rw [hg, regionLabels_zero (wordAct_layer hn hM _ _ (hτ i))] at hg₂
      rw [hg', regionLabels_length] at hg₄
      refine .trans _ _ _ (same i g (Sum.inl (Sum.inr ⟨(segmentPlace g).2, hg₂⟩))
        (Prod.ext hg rfl)) (.trans _ _ _ ?_ (same j (Sum.inl (Sum.inl ⟨(segmentPlace g').2, hg₄⟩))
          g' (Prod.ext hg'.symm rfl)))
      refine (congrArg₂ (Relation.EqvGen _) (layerSegment_seg_inl h hL τ hτ hn hM i _)
        (layerSegment_seg_inl h hL τ hτ hn hM j _)).mpr ?_
      exact eqvGen_markSegment h hL τ hτ hn hM (show (i : ℕ) + 1 ≤ j by omega)
        (Prod.ext (show (wordsFrom τ (i + 1)).length = (wordsFrom τ j).length by omega) e₂)
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact cross i j g g' hij e'.1 e'.2
    · obtain rfl : i = j := Fin.ext hij
      exact same i g g' (Prod.ext (Nat.add_left_cancel e'.1) e'.2)
    · exact .symm _ _ (cross j i g' g hij e'.1.symm e'.2.symm)
  agree' := by
    intro i j s t e
    rcases s with b | y <;> rcases t with c | z
    · have hx : layerMark h i (layerEndPlace _ b) = layerMark h j (layerEndPlace _ c) :=
        (markEquiv h hL).injective
          (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩ e)
      rw [MarkedWeb.SegmentMap.seg_inl, MarkedWeb.SegmentMap.seg_inl]
      exact eqvGen_of_segmentPlace_eq hw (endColour_tokenLabel_ne_zero hn u v)
        ((segmentPlace_layerEnd h τ hτ hn hM i b).trans ((congrArg (markPlace τ) hx).trans
          (segmentPlace_layerEnd h τ hτ hn hM j c).symm))
    · exfalso
      obtain ⟨⟨⟨k, hk⟩, idx⟩, s, rfl⟩ := exists_oneLayerInner (hτ j) z
      rw [layerSegment_pieceInner] at e
      rcases hm : markEquiv h hL (layerMark h i (layerEndPlace _ b)) with a | a <;>
        simp only [layerSegment, markSegment, Sum.elim_inl, hm, layerInner, pieceInner] at e
      · exact Sum.inl_ne_inr e
      · exact Sum.inl_ne_inr (Sum.inr.inj e)
    · exfalso
      obtain ⟨⟨⟨k, hk⟩, idx⟩, s, rfl⟩ := exists_oneLayerInner (hτ i) y
      rw [layerSegment_pieceInner] at e
      rcases hm : markEquiv h hL (layerMark h j (layerEndPlace _ c)) with a | a <;>
        simp only [layerSegment, markSegment, Sum.elim_inl, hm, layerInner, pieceInner] at e
      · exact Sum.inr_ne_inl e
      · exact Sum.inr_ne_inl (Sum.inr.inj e)
    · obtain ⟨⟨⟨k, hk⟩, idx⟩, s, rfl⟩ := exists_oneLayerInner (hτ i) y
      obtain ⟨⟨⟨k', hk'⟩, idx'⟩, s', rfl⟩ := exists_oneLayerInner (hτ j) z
      obtain rfl : k = 0 := by simp only [List.length_singleton] at hk; omega
      obtain rfl : k' = 0 := by simp only [List.length_singleton] at hk'; omega
      rw [layerSegment_pieceInner, layerSegment_pieceInner] at e
      have e' := pieceInner_injective h hL τ hτ (a₁ := ⟨⟨i, idx⟩, s⟩) (a₂ := ⟨⟨j, idx'⟩, s'⟩)
        (Sum.inr.inj e)
      cases e'
      exact .refl _

/-- **The equivalence of a stage.** -/
def stageEquiv : MarkedWeb.SegmentEquiv (wordWeb hw) (stageWeb h hL τ hτ) :=
  (webParts_stage h hL τ hτ hn hM hw).segmentEquiv

/-- **On a layer it is that of the layer**: a segment of a layer goes back to the place where
the equivalence of the layer puts it. -/
theorem invMap_stageEquiv (i : Fin ls.length)
    (s : StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)]) ⊕
      (oneLayer (hτ i)).Inner) :
    Relation.EqvGen (wordWeb hw).Straight
      ((stageEquiv h hL τ hτ hn hM hw).invMap.seg (layerSegment h hL τ hτ i s))
      (subwordSegment (l₁ := v.map tokenLabel) (isSubwordAt_layer h τ hn hM hτ i)
        (wordAct_layer hn hM _ _ (hτ i)) ((layerEquiv hn hM _ _ (hτ i)).invMap.seg s)) :=
  (webParts_stage h hL τ hτ hn hM hw).invMap_piece i s

end FoamCat

end

/-
A move of one level as a map of the window of a layer beside it.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.BlockNormal
import Canon.Lemmas.FoamCategories.Kirby.Windows.BlockTop
import Canon.Lemmas.FoamCategories.Kirby.Windows.Exchange

/-!
# Moves of a level in the window of a layer

The move of a level is the lift of a map of the window of either layer beside it.  If the blocks
of the window move to smoothings below the crossings of their normal forms and the degree is that
of their circles at most one more, this map does not kill any map from or to another block.

## Main definitions

* `FoamCat.HasBlockNormal`: a block moves to a smoothing below the crossings of its normal form.

## Main results

* `FoamCat.IsWindowChange.hasBlockNormal`: the two blocks of a change at a segment.
* `FoamCat.IsTopMove.exists_windowMove`: the move of a level in the window of a layer.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)
open PlanarPiece (cap cup)

variable {K : Type} [Field K] {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ}

/-- The block of a configuration around a layer moves to a smoothing with `d` circles below the
crossings of its normal form. -/
def HasBlockNormal (K : Type) [CommRing K] (u : List Bool) (ls : List (TangleLayer r))
    (base : Option (Fin r) → ℕ) (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece)
    (l : TangleLayer r) (j m c d : ℕ) : Prop :=
  let P := configPieces u ls base ν W
  let C := normalCrossings l (layerThrough l (P j) (P (j + 1)))
  ∃ (U : List PlanarPiece) (D : Diagram m c), IsCrossingWord c C ∧
    WordMove m (sideWord (P j) ++ layerWord ν l j ++ sideWord (P (j + 1))) (U ++ C) ∧
      HasSmoothing K m U D d

/-- A layer with no crossing has a word without crossings. -/
theorem wordCrossings_layerWord_of_not_cross {ν : ℕ × ℕ → ℕ} {l : TangleLayer r} {j : ℕ}
    (hl : ∀ pw qw : List (TangleStrand r), ∀ x y o,
      l ≠ (pw, .inr (.inr (.inr (x, y, o))), qw)) :
    wordCrossings (layerWord ν l j) = 0 := by
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  · exact f.elim
  · simp only [layerWord, layerStage, TowerStage.balanced, TowerStage.word]
    rw [map_ofLayer_cableLayer_cap, wordCrossings_move,
      wordCrossings_of_caps (forall_cap_nestedCaps _)]
  · simp only [layerWord, layerStage, TowerStage.balanced, TowerStage.word]
    rw [map_ofLayer_cableLayer_cup, wordCrossings_move,
      wordCrossings_of_cups (forall_cup_nestedCups _)]
  · exact absurd rfl (hl pw qw x y o)

/-- A layer with no crossing has no crossings in its normal form. -/
theorem normalCrossings_of_not_cross {l : TangleLayer r}
    (hl : ∀ pw qw : List (TangleStrand r), ∀ x y o,
      l ≠ (pw, .inr (.inr (.inr (x, y, o))), qw)) (T : List (ℕ × List PlanarPiece)) :
    normalCrossings l T = [] := by
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  exacts [f.elim, rfl, rfl, absurd rfl (hl pw qw x y o)]

/-- The shifts of a block of a configuration. -/
theorem IsConfig.shift_configBlock {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece}
    (h : IsConfig u ls base ν W) {j : ℕ} {l : TangleLayer r} (hl : ls[j]? = some l) (q : ℕ → ℤ) :
    let B := configBlock u ls base ν W q l j
    stagesHShift B + (wordCrossings (stagesWord B) / 2 : ℕ) =
        junctionBalance ls base j + junctionBalance ls base (j + 1) ∧
      stagesQShift B + (wordCrossings (stagesWord B) / 2 : ℕ) =
        junctionBalance ls base j + junctionBalance ls base (j + 1) + (q j + q (j + 1)) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨sh, sq⟩ := shift_stateBlock (ls := ls) (base := base) (q := q)
    (h.isState.layerSides hj)
  intro B
  rw [← sq, ← sh]
  refine ⟨?_, ?_⟩ <;>
    simp [B, configBlock, stagesHShift, stagesQShift, stagesWord] <;> ring

variable {v : List Bool} {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} {q q' : ℕ → ℤ}

/-- **The two blocks of a change at a segment** have such forms, the second with the circles. -/
theorem IsWindowChange.hasBlockNormal
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) {j t : ℕ} {l : TangleLayer r} {σ : Segment r}
    (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q q') (hl : ls[j]? = some l) {m c d : ℕ}
    (hm : (belowMultiplicities u ls base ν j).sum = m)
    (hb : towerAfter m (configBlock u ls base ν W q l j) = c) {w' : List PlanarPiece}
    (hmove : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W' σ.tail ++ W' σ.head) w')
    (hcirc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) w' d)
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2) :
    HasBlockNormal K u ls base ν W l j m c 0 ∧ HasBlockNormal K u ls base ν' W' l j m c d := by
  obtain ⟨b, U, U', C, D, eC, hC, m₁, m₂, hU, hU'⟩ :=
    exists_circles_birth hp h hl (k := K) hm hmove hcirc hfree
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have e' : C = normalCrossings ls[j] (layerThrough ls[j] (configPieces u ls base ν' W' j)
      (configPieces u ls base ν' W' (j + 1))) :=
    eC.trans (normalCrossings_eq_of_tops (h.config.isState.layerSides hj)
      (h.config'.isState.layerSides hj) (by
        rw [h.config.isState.tops_eq _ hj, h.config'.isState.tops_eq _ hj, h.outside_eq.2]))
  obtain rfl : b = c := by
    have e := m₁.wordAfter_eq
    rw [wordAfter_append, hU.wordAfter_eq, hC.wordAfter_eq, wordAfter_stagesWord] at e
    exact e.trans hb
  simp only [configBlock, stagesWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← List.append_assoc] at m₁ m₂
  exact ⟨⟨U, D, eC ▸ hC, eC ▸ m₁, hU⟩, ⟨U', D, e' ▸ hC, e' ▸ m₂, hU'⟩⟩

variable {νX : ℕ × ℕ → ℕ} {WX W₁ : ℕ × ℕ → List PlanarPiece} {q₁ : ℕ → ℤ} {j L m c b : ℕ}
  {l : TangleLayer r}

/-- **The move of a level in the window of a layer beside it**: it does not kill maps in the
degree of the circles. -/
theorem IsTopMove.exists_windowMove (hbase : base none = 1) (hl : ls[j]? = some l)
    (hB : IsConfig u ls base ν W) (hB₁ : IsConfig u ls base ν W₁) (hX : IsConfig u ls base νX WX)
    (hcaps : ∀ Q, ∃ a b, W Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i)
    (hcaps₁ : ∀ Q, ∃ a b, W₁ Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i)
    (hm : (belowMultiplicities u ls base ν j).sum = m)
    (htop : aboveMultiplicities u ls base νX (j + 1) = aboveMultiplicities u ls base ν (j + 1))
    (hbot : (belowMultiplicities u ls base νX j).sum = m)
    (hL : L = j ∨ L = j + 1) (hoff : ∀ R, R.1 ≠ L → W R = W₁ R)
    (hq : ∀ i, i ≠ L → q i = q₁ i) (hqL : q₁ L = q L + 1) {lX l₀ l₁ : ℕ}
    (nX : HasBlockNormal K u ls base νX WX l j m c lX)
    (n₀ : HasBlockNormal K u ls base ν W l j m c l₀)
    (n₁ : HasBlockNormal K u ls base ν W₁ l j m c l₁)
    (hb₀ : towerAfter m (configBlock u ls base ν W q l j) = c)
    (hb₁ : towerAfter m (configBlock u ls base ν W₁ q₁ l j) = c)
    {hS : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = b}
    {hS₁ : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W₁) q₁) = b}
    {f : towerArrow K u.length _ hS ⟶ towerArrow K u.length _ hS₁} (hf : IsTopMove (2 * L) f) :
    ∃ G : towerArrow K m _ hb₀ ⟶ towerArrow K m _ hb₁, IsLift (2 * j) G f ∧
      ∀ (qX : ℕ → ℤ) (hbX : towerAfter m (configBlock u ls base νX WX qX l j) = c),
        ((lX + l₀ : ℤ) ≤ qX j + qX (j + 1) - (q j + q (j + 1)) + 1 →
          (lX + l₁ : ℤ) ≤ qX j + qX (j + 1) - (q₁ j + q₁ (j + 1)) + 1 →
          ∀ A : towerArrow K m _ hbX ⟶ towerArrow K m _ hb₀, A ≠ 0 → A ≫ G ≠ 0) ∧
        ((l₀ + lX : ℤ) ≤ q j + q (j + 1) - (qX j + qX (j + 1)) + 1 →
          (l₁ + lX : ℤ) ≤ q₁ j + q₁ (j + 1) - (qX j + qX (j + 1)) + 1 →
          ∀ E : towerArrow K m _ hb₁ ⟶ towerArrow K m _ hbX, E ≠ 0 → G ≫ E ≠ 0) := by
  obtain ⟨UX, DX, hC, mX, sX⟩ := nX
  obtain ⟨U₀, D₀, hC₀, m₀, s₀⟩ := n₀
  obtain ⟨U₁, D₁, hC₁, m₁, s₁⟩ := n₁
  set P := configPieces u ls base ν W with hP
  set P₁ := configPieces u ls base ν W₁ with hP₁
  set PX := configPieces u ls base νX WX with hPX
  have hj : j < ls.length := (List.getElem?_eq_some_iff.1 hl).1
  have hl' : l = ls[j] := (List.getElem?_eq_some_iff.1 hl).2.symm
  subst hl'
  set C := normalCrossings ls[j] (layerThrough ls[j] (P j) (P (j + 1))) with hCdef
  have eC₁ : C = normalCrossings ls[j] (layerThrough ls[j] (P₁ j) (P₁ (j + 1))) :=
    normalCrossings_eq_of_tops (hB.isState.layerSides hj) (hB₁.isState.layerSides hj)
      (by rw [hP, hP₁, hB.isState.tops_eq _ hj, hB₁.isState.tops_eq _ hj])
  have eCX : normalCrossings ls[j] (layerThrough ls[j] (PX j) (PX (j + 1))) = C :=
    normalCrossings_eq_of_tops (hX.isState.layerSides hj) (hB.isState.layerSides hj)
      (by rw [hP, hPX, hX.isState.tops_eq _ hj, hB.isState.tops_eq _ hj, htop])
  rw [eCX] at hC mX
  rw [← eC₁] at m₁
  have bm : ∀ {μ : ℕ × ℕ → ℕ} {V : ℕ × ℕ → List PlanarPiece}, IsConfig u ls base μ V →
      (belowMultiplicities u ls base μ j).sum = m →
      (sideBottoms (configPieces u ls base μ V j)).sum = m :=
    fun hV e => (sum_sideBottoms_config hV hj).trans e
  obtain ⟨px, pU, V, pV, mV, sV⟩ := hB.isState.exists_lowerParts (P := P) hl (bm hB hm) hC₀
    hCdef s₀ m₀
  obtain ⟨px₁, -, V₁, pV₁, mV₁, sV₁⟩ := hB₁.isState.exists_lowerParts (P := P₁) hl (bm hB₁ hm)
    hC eC₁ s₁ m₁
  obtain ⟨-, pX, -, -, -, -⟩ := hX.isState.exists_lowerParts (P := PX) hl (bm hX hbot) hC eCX.symm
    sX mX
  -- the two towers differ in the window
  have hP₀ : ∀ i, i ≠ L → P i = P₁ i := fun i hi =>
    configPieces_congr (fun p => hoff (i, p) hi) fun _ _ _ => rfl
  obtain ⟨pre, post, hlen, hpre, t₀, t₁⟩ := stateTower_surgery_layer (base := base) (μ := ν)
    (μ' := ν) (P := P) (P' := P₁) (q := q) (q' := q₁) hj
    (fun i hi hi' => hP₀ i (by omega)) (fun i hi hi' => hq i (by omega)) fun _ _ _ => rfl
  have hn : towerAfter u.length pre = m := by
    rw [hpre, towerAfter_stateLevels hB.isState hbase hj.le]
    exact bm hB hm
  have hpost : towerAfter c post = b := by
    have h := hS
    rw [t₀, show stateStage ls base P q j :: layerStage ν ls[j] j ::
        stateStage ls base P q (j + 1) :: post = configBlock u ls base ν W q ls[j] j ++ post from
      rfl, towerAfter_append, towerAfter_append, hn, hb₀] at h
    exact h
  obtain ⟨shX, sqX⟩ := And.intro (fun qX => (hX.shift_configBlock hl qX).1)
    fun qX => (hX.shift_configBlock hl qX).2
  have eW : ∀ {μ : ℕ × ℕ → ℕ} {V : ℕ × ℕ → List PlanarPiece} {p : ℕ → ℤ},
      stagesWord (configBlock u ls base μ V p ls[j] j) = sideWord (configPieces u ls base μ V j) ++
        layerWord μ ls[j] j ++ sideWord (configPieces u ls base μ V (j + 1)) := by
    intro μ V p
    simp [stagesWord, configBlock, stateStage, TowerStage.word]
  have cz : wordCrossings (sideWord (P (j + 1))) = 0 :=
    wordCrossings_sideWord (hB.isState.planar (j + 1) hj)
  have hshift : (layerStage ν ls[j] j).hShift =
        -((wordCrossings (layerWord ν ls[j] j) / 2 : ℕ) : ℤ) ∧
      (layerStage ν ls[j] j).qShift = -((wordCrossings (layerWord ν ls[j] j) / 2 : ℕ) : ℤ) :=
    ⟨rfl, rfl⟩
  rcases hL with rfl | rfl
  · -- the level below the layer
    have ez : P₁ (L + 1) = P (L + 1) := (hP₀ _ (by omega)).symm
    have et : (sideTops (P₁ L)).sum = (sideTops (P L)).sum := by
      rw [hP, hP₁, hB.isState.tops_eq L hj.le, hB₁.isState.tops_eq L hj.le]
    rw [ez, et] at mV₁
    rw [et] at px₁ pV₁
    have mVV : WordMove m (sideWord (P₁ L) ++ V ++ C) (sideWord (P₁ L) ++ V₁ ++ C) := by
      rw [List.append_assoc, List.append_assoc]
      exact WordMove.append_left px₁.fits (px₁.after.symm ▸ mV.symm.trans mV₁)
    have sV₁' : HasSmoothing K m (sideWord (P₁ L) ++ V) D₁ l₁ :=
      sV₁.of_wordMove_append (by rw [wordCrossings_append, px₁.crossings, pV.crossings])
        (by rw [wordAfter_append, px₁.after, pV.after]) hC mVV
    obtain ⟨Dw, sw⟩ := hB.exists_sideSmoothing (K := K) hcaps hj.le
      (bm hB hm) px
    obtain ⟨Dw', sw'⟩ := hB₁.exists_sideSmoothing (K := K) hcaps₁ hj.le
      (bm hB₁ hm) px₁
    have hy : towerAfter (sideTops (P L)).sum [layerStage ν ls[L] L] =
        wordAfter (sideTops (P L)).sum (layerWord ν ls[L] L) := rfl
    have hall := hb₀
    rw [configBlock, towerAfter_three, wordAfter_append, wordAfter_append] at hall
    have hz : towerAfter (wordAfter (sideTops (P L)).sum (layerWord ν ls[L] L))
        [stateStage ls base P q (L + 1)] = c := by
      rw [← hall, show (stateStage ls base P q L).word = sideWord (P L) from rfl, px.after]
      rfl
    have hyz : towerAfter (sideTops (P L)).sum [layerStage ν ls[L] L,
        stateStage ls base P q (L + 1)] = c := (congrArg (towerAfter · _) hy).trans hz
    have zeq : stateStage ls base P₁ q₁ (L + 1) = stateStage ls base P q (L + 1) := by
      simp [stateStage, ez, hq (L + 1) (by omega)]
    obtain ⟨ht, lf⟩ := hf.exists_isLift (pre := pre)
      (post := [layerStage ν ls[L] L, stateStage ls base P q (L + 1)] ++ post)
      (post' := [layerStage ν ls[L] L, stateStage ls base P q (L + 1)] ++ post) hlen hn
      (h := junctionBalance ls base L) (q := junctionBalance ls base L + q L)
      (q' := junctionBalance ls base L + q₁ L) (w := sideWord (P L)) (w' := sideWord (P₁ L))
      t₀ (by rw [t₁, zeq]; rfl) px px₁
    have hblock : configBlock u ls base ν W₁ q₁ ls[L] L =
        [stateStage ls base P₁ q₁ L, layerStage ν ls[L] L, stateStage ls base P q (L + 1)] := by
      rw [configBlock, zeq]
    have hd : (layerStage ν ls[L] L).hShift + (stateStage ls base P q (L + 1)).hShift +
          ((wordCrossings ((layerStage ν ls[L] L).word ++
            (stateStage ls base P q (L + 1)).word) / 2 : ℕ) : ℤ) = junctionBalance ls base (L + 1) ∧
        (layerStage ν ls[L] L).qShift + (stateStage ls base P q (L + 1)).qShift +
          ((wordCrossings ((layerStage ν ls[L] L).word ++
            (stateStage ls base P q (L + 1)).word) / 2 : ℕ) : ℤ) =
          junctionBalance ls base (L + 1) + q (L + 1) := by
      rw [wordCrossings_append, show (stateStage ls base P q (L + 1)).word =
        sideWord (P (L + 1)) from rfl, cz, Nat.add_zero, hshift.1, hshift.2]
      constructor <;> simp [stateStage, TowerStage.hShift, TowerStage.qShift, layerWord]
    have hqz : q₁ (L + 1) = q (L + 1) := (hq (L + 1) (by omega)).symm
    let δ := topClass (hp := px) (hp' := px₁) (junctionBalance ls base L) ht
    let G : towerArrow K m _ hb₀ ⟶ towerArrow K m _ hb₁ :=
      extendAbove (B := [(junctionBalance ls base L, junctionBalance ls base L + q L,
          sideWord (P L))])
        (B' := [(junctionBalance ls base L, junctionBalance ls base L + q₁ L,
          sideWord (P₁ L))]) [layerStage ν ls[L] L, stateStage ls base P q (L + 1)]
        px.after px₁.after hyz hb₀ (hblock ▸ hb₁) δ ≫
      eqToHom (towerArrow_congr hblock.symm _ hb₁)
    obtain ⟨F, hF⟩ := FoamCat.exists_isLift G (pre := pre) (post := post) (hS := hS) (hS' := hS₁)
      (by rw [t₀]; rfl) (by rw [t₁]; rfl) hn hpost
    have hF' := hF.of_extendAbove (g := δ) hyz rfl hblock (Category.id_comp _).symm
    obtain rfl := lf.eq (hlen ▸ hF')
    refine ⟨G, hlen ▸ hF, fun qX hbX => ⟨fun hl₀ hl₁ A hA h0 => ?_, fun hl₀ hl₁ E hE h0 => ?_⟩⟩
    · refine comp_extendAbove_ne_zero (y := layerStage ν ls[L] L)
        (z := stateStage ls base P q (L + 1)) (hw := px) (hw' := px₁) (δ := δ) hy hz hyz pV hC
        mV sw sw' (topClass_ne_zero _ ht) (by omega) pX (by rw [eW]; exact mX) sX sV sV₁'
        ?_ ?_ ?_ hA
        ((cancel_mono (eqToHom (towerArrow_congr hblock.symm _ hb₁))).1
          ((Category.assoc _ _ _).trans (h0.trans Limits.zero_comp.symm)))
      all_goals
        have := shX qX
        have := sqX qX
        omega
    · refine extendAbove_comp_ne_zero (y := layerStage ν ls[L] L)
        (z := stateStage ls base P q (L + 1)) (hw := px) (hw' := px₁) (δ := δ) hy hz hyz pV hC
        mV sw sw' (topClass_ne_zero _ ht) (by omega) pX (by rw [eW]; exact mX) sX sV sV₁'
        ?_ ?_ ?_ (E := eqToHom (towerArrow_congr hblock.symm _ hb₁) ≫ E) ?_
        ((Category.assoc _ _ _).symm.trans h0)
      any_goals exact fun h => hE ((cancel_epi (eqToHom (towerArrow_congr hblock.symm _ hb₁))).1
        (h.trans Limits.comp_zero.symm))
      all_goals
        have := shX qX
        have := sqX qX
        omega
  · -- the level above the layer
    have ex : P₁ j = P j := (hP₀ _ (by omega)).symm
    rw [ex] at mV₁ pV₁ sV₁
    have xeq : stateStage ls base P₁ q₁ j = stateStage ls base P q j := by
      simp [stateStage, ex, hq j (by omega)]
    have hall := hb₀
    rw [configBlock, towerAfter_three, wordAfter_append, wordAfter_append] at hall
    obtain ⟨fy, ay⟩ := fits_sideWord (hB.isState.fits (j + 1) hj)
    obtain ⟨fy₁, ay₁⟩ := fits_sideWord (hB₁.isState.fits (j + 1) hj)
    have hy : wordAfter (sideTops (P j)).sum (layerWord ν ls[j] j) =
        (sideBottoms (P (j + 1))).sum := by
      obtain ⟨_, _, Lw⟩ := exists_isLayerWindow hS hB.isState hbase hl
      exact Lw.middle
    have et : (sideBottoms (P₁ (j + 1))).sum = (sideBottoms (P (j + 1))).sum := by
      rw [hP, hP₁, hB.isState.bottoms_eq _ hj, hB₁.isState.bottoms_eq _ hj]
    have ec : (sideTops (P (j + 1))).sum = c := by
      rw [← ay, ← hy, ← hall, show (stateStage ls base P q j).word = sideWord (P j) from rfl,
        px.after]
      rfl
    obtain ⟨mid, emid⟩ : ∃ z, (sideBottoms (P (j + 1))).sum = z := ⟨_, rfl⟩
    rw [emid] at fy ay hy et
    have pz : IsPlanarWord mid c (sideWord (P (j + 1))) :=
      ⟨fy, cz, ay.trans ec⟩
    have pz₁ : IsPlanarWord mid c (sideWord (P₁ (j + 1))) := by
      refine ⟨et ▸ fy₁, wordCrossings_sideWord (hB₁.isState.planar (j + 1) hj), ?_⟩
      rw [← et, ay₁]
      exact (congrArg List.sum
        ((hB₁.isState.tops_eq _ hj).trans (hB.isState.tops_eq _ hj).symm)).trans ec
    have hxy : towerAfter m [stateStage ls base P q j, layerStage ν ls[j] j] =
        mid := (congrArg (wordAfter · _) px.after).trans hy
    have eu : stateTower ls base ν P₁ q₁ = (pre ++ [stateStage ls base P q j,
        layerStage ν ls[j] j]) ++ ([(junctionBalance ls base (j + 1),
          junctionBalance ls base (j + 1) + q₁ (j + 1), sideWord (P₁ (j + 1)))] ++ post) := by
      rw [t₁, xeq]
      simp [stateStage]
    obtain ⟨ht, lf⟩ := hf.exists_isLift
      (pre := pre ++ [stateStage ls base P q j, layerStage ν ls[j] j]) (post := post)
      (post' := post) (h := junctionBalance ls base (j + 1))
      (q := junctionBalance ls base (j + 1) + q (j + 1))
      (q' := junctionBalance ls base (j + 1) + q₁ (j + 1)) (w := sideWord (P (j + 1)))
      (w' := sideWord (P₁ (j + 1))) (by simp; omega)
      (towerAfter_window hn hxy) (by rw [t₀]; simp [stateStage]) eu pz pz₁
    have hblock : configBlock u ls base ν W₁ q₁ ls[j] j =
        [stateStage ls base P q j, layerStage ν ls[j] j, stateStage ls base P₁ q₁ (j + 1)] := by
      rw [configBlock, xeq]
    let δ := topClass (hp := pz) (hp' := pz₁) (junctionBalance ls base (j + 1)) ht
    let G : towerArrow K m _ hb₀ ⟶ towerArrow K m _ hb₁ :=
      extendBelow (B := [(junctionBalance ls base (j + 1),
          junctionBalance ls base (j + 1) + q (j + 1), sideWord (P (j + 1)))])
        (B' := [(junctionBalance ls base (j + 1),
          junctionBalance ls base (j + 1) + q₁ (j + 1), sideWord (P₁ (j + 1)))])
        [stateStage ls base P q j, layerStage ν ls[j] j] hxy
        pz.after pz₁.after hb₀ (hblock ▸ hb₁) δ ≫
      eqToHom (towerArrow_congr hblock.symm _ hb₁)
    obtain ⟨F, hF⟩ := FoamCat.exists_isLift G (pre := pre) (post := post) (hS := hS) (hS' := hS₁)
      (by rw [t₀]; rfl) (by rw [t₁]; rfl) hn hpost
    have hF' := hF.of_extendBelow (g := δ) hxy rfl hblock (Category.id_comp _).symm
    obtain rfl := lf.eq (show IsLift (2 * (j + 1)) δ F from
      (show pre.length + [stateStage ls base P q j, layerStage ν ls[j] j].length = 2 * (j + 1) by
        simp; omega) ▸ hF')
    refine ⟨G, hlen ▸ hF, fun qX hbX => ?_⟩
    have hcaps' := hB.isCapsCups_configPieces hcaps hj
    have hcaps₁' := hB₁.isCapsCups_configPieces hcaps₁ hj
    rcases Classical.em (∃ pw qw x y o,
        ls[j] = ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r)) with
      ⟨pw, qw, x, y, o, hx⟩ | hx
    · -- over a crossing
      have hw : IsCrossingWord (sideTops (P j)).sum (layerWord ν ls[j] j) := by
        have hw := isCrossingWord_layerStage_bottom (j := j) (ν := ν) hx
        rw [show ((bottomSlots ls[j]).map fun t => ν (j, t)) = sideTops (P j) from
          ((hB.isState.layerSides hj).tops_eq).symm] at hw
        exact hw
      obtain rfl : mid = (sideTops (P j)).sum := hy.symm.trans hw.wordAfter_eq
      obtain ⟨Dp, sp⟩ := hB.isState.exists_upperSmoothing (K := K) (P := P) hl hx hcaps' hC₀
        hCdef pV mV
      have e₁ := hB₁.isState.exists_upperSmoothing (K := K) (P := P₁) hl hx hcaps₁' hC
        eC₁ (ex.symm ▸ pV₁) (ex.symm ▸ mV₁)
      rw [ex] at e₁
      obtain ⟨Dp₁, sp₁⟩ := e₁
      refine ⟨fun hl₀ hl₁ A hA h0 => ?_, fun hl₀ hl₁ E hE h0 => ?_⟩
      · refine comp_extendBelow_ne_zero (hz := junctionBalance ls base (j + 1))
          (hₓ := junctionBalance ls base j) (qx := junctionBalance ls base j + q j)
          (wx := sideWord (P j)) (pv := pz) (pv' := pz₁) (δ := δ) (topClass_ne_zero _ ht)
          (by omega) pX sX px hw pV pV₁ hC mV mV₁ sp sp₁ (by rw [eW]; exact mX) sV sV₁
          ?_ ?_ ?_ hA
          ((cancel_mono (eqToHom (towerArrow_congr hblock.symm _ hb₁))).1
            ((Category.assoc _ _ _).trans (h0.trans Limits.zero_comp.symm)))
        all_goals
          have := shX qX
          have := sqX qX
          have := hq j (by omega)
          omega
      · refine extendBelow_comp_ne_zero (hz := junctionBalance ls base (j + 1))
          (hₓ := junctionBalance ls base j) (qx := junctionBalance ls base j + q j)
          (wx := sideWord (P j)) (pv := pz) (pv' := pz₁) (δ := δ) (topClass_ne_zero _ ht)
          (by omega) pX sX px hw pV pV₁ hC mV mV₁ sp sp₁ (by rw [eW]; exact mX) sV sV₁
          ?_ ?_ ?_ (E := eqToHom (towerArrow_congr hblock.symm _ hb₁) ≫ E) ?_
          ((Category.assoc _ _ _).symm.trans h0)
        any_goals exact fun h => hE ((cancel_epi
          (eqToHom (towerArrow_congr hblock.symm _ hb₁))).1 (h.trans Limits.comp_zero.symm))
        all_goals
          have := shX qX
          have := sqX qX
          have := hq j (by omega)
          omega
    · -- over two stages without crossings
      have hnc : ∀ pw qw : List (TangleStrand r), ∀ x y o,
          ls[j] ≠ ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r) :=
        fun pw qw x y o e => hx ⟨pw, qw, x, y, o, e⟩
      have hnil : C = [] := normalCrossings_of_not_cross hnc _
      have c0 : ∀ {μ : ℕ × ℕ → ℕ}, wordCrossings (layerWord μ ls[j] j) = 0 :=
        fun {μ} => wordCrossings_layerWord_of_not_cross hnc
      rw [hnil, List.append_nil] at m₀ m₁ mX
      rw [ex] at m₁
      have pxy : IsPlanarWord m mid ((stateStage ls base P q j).word ++
          (layerStage ν ls[j] j).word) := by
        refine ⟨fits_append.2 ⟨px.fits, ?_⟩, ?_, ?_⟩
        · rw [show (stateStage ls base P q j).word = sideWord (P j) from rfl, px.after]
          exact (fits_append.1 (fits_append.1 (m₀.fits_iff.2 pU.fits)).1).2 |> (px.after ▸ ·)
        · rw [wordCrossings_append]
          exact Nat.add_eq_zero_iff.2 ⟨px.crossings, c0⟩
        · rw [wordAfter_append]
          exact (congrArg (wordAfter · _) px.after).trans hy
      obtain ⟨Dz, sz⟩ := hB.exists_sideSmoothing (K := K) hcaps hj emid pz
      obtain ⟨Dz₁, sz₁⟩ := hB₁.exists_sideSmoothing (K := K) hcaps₁ hj et pz₁
      have s₀' : HasSmoothing K m (sideWord (P j) ++ layerWord ν ls[j] j ++ sideWord (P (j + 1)))
          D₀ l₀ := s₀.of_wordMove m₀ (by
        simp only [wordCrossings_append, px.crossings, c0, cz])
      have s₁' : HasSmoothing K m (sideWord (P j) ++ layerWord ν ls[j] j ++ sideWord (P₁ (j + 1)))
          D₁ l₁ := s₁.of_wordMove m₁ (by
        simp only [wordCrossings_append, px.crossings, c0, pz₁.crossings])
      have hX0 : wordCrossings (stagesWord (configBlock u ls base νX WX qX ls[j] j)) = 0 := by
        rw [eW]
        simp only [wordCrossings_append, c0,
          wordCrossings_sideWord (hX.isState.planar _ hj.le),
          wordCrossings_sideWord (hX.isState.planar _ (show j + 1 ≤ ls.length from hj))]
      have := shX qX
      have := sqX qX
      have := hq j (by omega)
      have hy0 : (layerStage ν ls[j] j).hShift = 0 ∧ (layerStage ν ls[j] j).qShift = 0 := by
        rw [hshift.1, hshift.2, c0]
        simp
      have hx0 : (stateStage ls base P q j).hShift = junctionBalance ls base j ∧
          (stateStage ls base P q j).qShift = junctionBalance ls base j + q j := ⟨rfl, rfl⟩
      refine ⟨fun hl₀ hl₁ A hA h0 => ?_, fun hl₀ hl₁ E hE h0 => ?_⟩
      · refine comp_extendBelow_planar_ne_zero (hz := junctionBalance ls base (j + 1))
          (x := stateStage ls base P q j) (y := layerStage ν ls[j] j) (pv := pz) (pv' := pz₁)
          (δ := δ) (topClass_ne_zero _ ht) (by omega) pX sX px.after hy pxy sz sz₁
          (by rw [eW]; exact mX) hX0 s₀' s₁' ?_ ?_ ?_ hA
          ((cancel_mono (eqToHom (towerArrow_congr hblock.symm _ hb₁))).1
            ((Category.assoc _ _ _).trans (h0.trans Limits.zero_comp.symm)))
        all_goals omega
      · refine extendBelow_planar_comp_ne_zero (hz := junctionBalance ls base (j + 1))
          (x := stateStage ls base P q j) (y := layerStage ν ls[j] j) (pv := pz) (pv' := pz₁)
          (δ := δ) (topClass_ne_zero _ ht) (by omega) pX sX px.after hy pxy sz sz₁
          (by rw [eW]; exact mX) hX0 s₀' s₁' ?_ ?_ ?_
          (E := eqToHom (towerArrow_congr hblock.symm _ hb₁) ≫ E) ?_
          ((Category.assoc _ _ _).symm.trans h0)
        any_goals exact fun h => hE ((cancel_epi
          (eqToHom (towerArrow_congr hblock.symm _ hb₁))).1 (h.trans Limits.comp_zero.symm))
        all_goals omega

end FoamCat

end

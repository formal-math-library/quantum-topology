/-
Maps of an outer stage of a block after and before maps of the block.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.StackedStage
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleBlockDot

/-!
# Maps of outer stages in blocks

Blocks whose words move to smoothings below equal crossings have rank one maps in the degree of
their circles.  In that degree a map of an outer stage, after or before a map of blocks, gives a
map that is not zero: nothing is assumed about the diagrams.

## Main results

* `FoamCat.eqUpToUnit_of_crossingWords`: maps between two blocks.
* `FoamCat.comp_extendAbove_ne_zero`, `FoamCat.extendAbove_comp_ne_zero`: maps of the lowest stage.
* `FoamCat.comp_extendBelow_ne_zero`, `FoamCat.extendBelow_comp_ne_zero`: maps of the highest stage
  over a layer that does not kill them.
* `FoamCat.comp_extendBelow_planar_ne_zero`, `FoamCat.extendBelow_planar_comp_ne_zero`: the same
  over two stages without crossings.
-/

open CategoryTheory Limits BarNatan Bicategory

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {K : Type} [Field K] {n m e c : ℕ}

/-- **Stages whose word moves to a planar word.** -/
theorem exists_planarStagesIso {S : List TowerStage} {U : List PlanarPiece}
    (hS : towerAfter n S = c) (pU : IsPlanarWord n c U) (hm : WordMove n (stagesWord S) U)
    (h0 : wordCrossings (stagesWord S) = 0) :
    Nonempty (towerArrow K n S hS ≅
      towerArrow K n [(stagesHShift S, stagesQShift S, U)] pU.after) := by
  obtain ⟨i⟩ := nonempty_iso_stages (k := K) (S := S)
    (S' := [(stagesHShift S, stagesQShift S, U)])
    (.of_wordMove (by simpa [stagesWord] using hm)) hS pU.after
    (by simp [stagesHShift, stagesWord, TowerStage.hShift, TowerStage.word, pU.crossings] at h0 ⊢
        omega)
    (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift])
  exact ⟨tangleKomIso i⟩

/-- **Maps between blocks in the degree of their circles** agree up to a unit. -/
theorem eqUpToUnit_of_crossingWords {S S' : List TowerStage} {U U' C : List PlanarPiece}
    (pU : IsPlanarWord n c U) (pU' : IsPlanarWord n c U') (hC : IsCrossingWord c C)
    (mS : WordMove n (stagesWord S) (U ++ C)) (mS' : WordMove n (stagesWord S') (U' ++ C))
    {hS : towerAfter n S = c} {hS' : towerAfter n S' = c} {D D' : Diagram n c} {l l' : ℕ}
    (sU : HasSmoothing K n U D l) (sU' : HasSmoothing K n U' D' l')
    (hh : stagesHShift S + (wordCrossings (stagesWord S) / 2 : ℕ) =
      stagesHShift S' + (wordCrossings (stagesWord S') / 2 : ℕ))
    (hl : (l + l' : ℤ) ≤ stagesQShift S + (wordCrossings (stagesWord S) / 2 : ℕ) -
      (stagesQShift S' + (wordCrossings (stagesWord S') / 2 : ℕ)) + 1)
    {f g : towerArrow K n S hS ⟶ towerArrow K n S' hS'} (hf : f ≠ 0) (hg : g ≠ 0) :
    EqUpToUnit K f g := by
  obtain ⟨κ⟩ := exists_stagesCrossingIso (K := K) hS pU hC mS rfl rfl
  obtain ⟨κ'⟩ := exists_stagesCrossingIso (K := K) hS' pU' hC mS' hh rfl
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := K) hC
  let Cs := towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq
  obtain ⟨α, hα⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2 (κ.inv ≫ f ≫ κ'.hom)
  obtain ⟨β, hβ⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2 (κ.inv ≫ g ≫ κ'.hom)
  beta_reduce at hα hβ
  obtain ⟨s, hs⟩ := eqUpToUnit_of_loops_le (hx := pU) (hx' := pU') sU sU' (δ := α) (δ' := β)
    (fun h => inv_comp_comp_hom_ne_zero κ κ' hf
      (hα.symm.trans ((congrArg (· ▷ _) h).trans (TangleBicat.zero_whiskerRight _))))
    (fun h => inv_comp_comp_hom_ne_zero κ κ' hg
      (hβ.symm.trans ((congrArg (· ▷ _) h).trans (TangleBicat.zero_whiskerRight _)))) hl
  refine ⟨s, ?_⟩
  rw [← cancel_epi κ.inv, ← cancel_mono κ'.hom, Linear.comp_smul, Linear.smul_comp,
    Category.assoc, Category.assoc]
  exact hα.symm.trans ((congrArg (· ▷ _) hs).trans
    ((TangleBicat.smul_whiskerRight _ _ _).trans (congrArg ((s : K) • ·) hβ)))

section Lower

variable {y z : TowerStage} {hₓ q q' : ℤ} {w w' P U C : List PlanarPiece} {X : List TowerStage}
  {hw : IsPlanarWord n m w} {hw' : IsPlanarWord n m w'}
  {δ : towerArrow K n [(hₓ, q, w)] hw.after ⟶ towerArrow K n [(hₓ, q', w')] hw'.after}
  (hy : towerAfter m [y] = e) (hz : towerAfter e [z] = c) (hyz : towerAfter m [y, z] = c)
  (hP : IsPlanarWord m c P) (hC : IsCrossingWord c C)
  (hm : WordMove m (y.word ++ z.word) (P ++ C))

include hy hz hP hC hm in
/-- The block as the lowest stage, a planar stage and crossings, compatibly with maps of the
lowest stage. -/
theorem exists_lowerBlockIsos {h₀ : towerAfter n [(hₓ, q, w), y, z] = c}
    {h₁ : towerAfter n [(hₓ, q', w'), y, z] = c} :
    let d : ℤ := (wordCrossings (y.word ++ z.word) / 2 : ℕ)
    let Ps := towerArrow K m [(y.hShift + z.hShift + d, y.qShift + z.qShift + d, P)] hP.after
    let Cs := towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq
    ∃ (χ : towerArrow K n [(hₓ, q, w), y, z] h₀ ≅
        (towerArrow K n [(hₓ, q, w)] hw.after ≫ Ps) ≫ Cs)
      (χ' : towerArrow K n [(hₓ, q', w'), y, z] h₁ ≅
        (towerArrow K n [(hₓ, q', w')] hw'.after ≫ Ps) ≫ Cs),
      ∀ f : towerArrow K n [(hₓ, q, w)] hw.after ⟶ towerArrow K n [(hₓ, q', w')] hw'.after,
        extendAbove (B := [(hₓ, q, w)]) (B' := [(hₓ, q', w')]) [y, z] hw.after hw'.after hyz
          h₀ h₁
          f ≫ χ'.hom = χ.hom ≫ (f ▷ Ps) ▷ Cs := by
  intro d Ps Cs
  obtain ⟨ι⟩ := exists_pairCrossingIso (k := K) hy hz hP hC hm
  let χ := fun {v : List PlanarPiece} (hv : IsPlanarWord n m v) (s : ℤ)
      (h : towerAfter n [(hₓ, s, v), y, z] = c) =>
    blockArrowIso (k := K) (hₓ, s, v) y z hv.after hy hz hyz h ≪≫
      whiskerLeftIso (towerArrow K n [(hₓ, s, v)] hv.after) ι ≪≫
      (α_ (towerArrow K n [(hₓ, s, v)] hv.after) Ps Cs).symm
  refine ⟨χ hw q h₀, χ hw' q' h₁, fun f => ?_⟩
  simp only [χ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (extendAbove_blockArrowIso (x := (hₓ, q, w)) (x' := (hₓ, q', w'))
    y z hw.after hw'.after hy hz hyz h₀ h₁ f),
    ← whisker_exchange_assoc, associator_inv_naturality_left]

variable {Dw Dw' : Diagram n m} (sw : HasSmoothing K n w Dw 0) (sw' : HasSmoothing K n w' Dw' 0)
  (hδ : δ ≠ 0) (hqq : -1 ≤ q - q') (pU : IsPlanarWord n c U)
  (hmX : WordMove n (stagesWord X) (U ++ C)) {D₀ D₁ D₂ : Diagram n c} {l₀ l₁ l₂ : ℕ}
  (sU : HasSmoothing K n U D₀ l₀) (s₁ : HasSmoothing K n (w ++ P) D₁ l₁)
  (s₂ : HasSmoothing K n (w' ++ P) D₂ l₂)
  (hH : stagesHShift X + (wordCrossings (stagesWord X) / 2 : ℕ) =
    y.hShift + z.hShift + (wordCrossings (y.word ++ z.word) / 2 : ℕ) + hₓ)
  {hX : towerAfter n X = c} {h₀ : towerAfter n [(hₓ, q, w), y, z] = c}
  {h₁ : towerAfter n [(hₓ, q', w'), y, z] = c}

include hy hz hP hC hm sw sw' hδ hqq pU hmX sU s₁ s₂ hH

/-- **A map of the lowest stage after a map** that is not zero. -/
theorem comp_extendAbove_ne_zero
    (hl₁ : (l₀ + l₁ : ℤ) ≤ stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ) -
      (y.qShift + z.qShift + (wordCrossings (y.word ++ z.word) / 2 : ℕ) + q) + 1)
    (hl₂ : (l₀ + l₂ : ℤ) ≤ stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ) -
      (y.qShift + z.qShift + (wordCrossings (y.word ++ z.word) / 2 : ℕ) + q') + 1)
    {A : towerArrow K n X hX ⟶ towerArrow K n [(hₓ, q, w), y, z] h₀} (hA : A ≠ 0) :
    A ≫ extendAbove (B := [(hₓ, q, w)]) (B' := [(hₓ, q', w')]) [y, z] hw.after hw'.after hyz
      h₀ h₁ δ ≠ 0 := by
  obtain ⟨χ, χ', hnat⟩ := exists_lowerBlockIsos (K := K) (hw := hw) (hw' := hw') hy hz hyz hP
    hC hm
    (h₀ := h₀) (h₁ := h₁)
  obtain ⟨κ⟩ := exists_stagesCrossingIso (K := K) hX pU hC hmX rfl rfl
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := K) hC
  let Cs := towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq
  obtain ⟨α, hα⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2 (κ.inv ≫ A ≫ χ.hom)
  beta_reduce at hα
  intro H0
  refine comp_whiskerRight_ne_zero (hx := hw) (hx' := hw') hP (hu := pU) sw sw' hδ hqq sU s₁ s₂
    hH hl₁ hl₂
    (fun h => inv_comp_comp_hom_ne_zero κ χ hA
      (hα.symm.trans ((congrArg (· ▷ _) h).trans (TangleBicat.zero_whiskerRight _))))
    ((bijective_whiskerRight Cs C' e₂ e₁).1 ?_)
  refine Eq.trans ?_ (TangleBicat.zero_whiskerRight _).symm
  refine (comp_whiskerRight _ _ _).trans ((congrArg (· ≫ _) hα).trans ?_)
  simp only [Category.assoc]
  rw [← hnat δ, reassoc_of% H0, zero_comp, comp_zero]

/-- **A map of the lowest stage before a map** that is not zero. -/
theorem extendAbove_comp_ne_zero
    (hl₁ : (l₁ + l₀ : ℤ) ≤
      y.qShift + z.qShift + (wordCrossings (y.word ++ z.word) / 2 : ℕ) +
      q -
      (stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ)) + 1)
    (hl₂ : (l₂ + l₀ : ℤ) ≤
      y.qShift + z.qShift + (wordCrossings (y.word ++ z.word) / 2 : ℕ) +
      q' -
      (stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ)) + 1)
    {E : towerArrow K n [(hₓ, q', w'), y, z] h₁ ⟶ towerArrow K n X hX} (hE : E ≠ 0) :
    extendAbove (B := [(hₓ, q, w)]) (B' := [(hₓ, q', w')]) [y, z] hw.after hw'.after hyz
          h₀ h₁
      δ ≫ E ≠ 0 := by
  obtain ⟨χ, χ', hnat⟩ := exists_lowerBlockIsos (K := K) (hw := hw) (hw' := hw') hy hz hyz hP
    hC hm
    (h₀ := h₀) (h₁ := h₁)
  obtain ⟨κ⟩ := exists_stagesCrossingIso (K := K) hX pU hC hmX rfl rfl
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := K) hC
  let Cs := towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq
  obtain ⟨ε, hε⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2 (χ'.inv ≫ E ≫ κ.hom)
  beta_reduce at hε
  intro H0
  refine whiskerRight_comp_ne_zero (hx := hw) (hx' := hw') hP (hu := pU) sw sw' hδ hqq sU s₁ s₂
    hH hl₁ hl₂
    (fun h => inv_comp_comp_hom_ne_zero χ' κ hE
      (hε.symm.trans ((congrArg (· ▷ _) h).trans (TangleBicat.zero_whiskerRight _))))
    ((bijective_whiskerRight Cs C' e₂ e₁).1 ?_)
  refine Eq.trans ?_ (TangleBicat.zero_whiskerRight _).symm
  refine (comp_whiskerRight _ _ _).trans ((congrArg (_ ≫ ·) hε).trans ?_)
  rw [← cancel_epi χ.hom, ← reassoc_of% (hnat δ), Iso.hom_inv_id_assoc,
    reassoc_of% H0, zero_comp, comp_zero]

end Lower

section Upper

variable {hz q q' : ℤ} {v v' : List PlanarPiece} {pv : IsPlanarWord m c v}
  {pv' : IsPlanarWord m c v'}
  {δ : towerArrow K m [(hz, q, v)] pv.after ⟶ towerArrow K m [(hz, q', v')] pv'.after}
  (hδ : δ ≠ 0) (hqq : -1 ≤ q - q') {X : List TowerStage} {U V V' : List PlanarPiece}
  (pU : IsPlanarWord n c U) {D₀ D₁ D₂ : Diagram n c} {l₀ l₁ l₂ : ℕ}
  (sU : HasSmoothing K n U D₀ l₀) {hX : towerAfter n X = c}

section Crossings

variable {hₓ qx : ℤ} {wx w C : List PlanarPiece} (px : IsPlanarWord n m wx)
  (hw : IsCrossingWord m w) (pV : IsPlanarWord m c V) (pV' : IsPlanarWord m c V')
  (hC : IsCrossingWord c C) (mV : WordMove m (w ++ v) (V ++ C))
  (mV' : WordMove m (w ++ v') (V' ++ C))

include hδ px hw pV pV' hC mV mV' in
/-- The block as a planar stage, a planar stage and crossings, compatibly with a map of the
highest stage, which becomes a map of the middle one that is not zero. -/
theorem exists_upperBlockIsos (hxy : towerAfter n [(hₓ, qx, wx), TowerStage.balanced w] = m)
    {h₀ : towerAfter n [(hₓ, qx, wx), TowerStage.balanced w, (hz, q, v)] = c}
    {h₁ : towerAfter n [(hₓ, qx, wx), TowerStage.balanced w, (hz, q', v')] = c} :
    let Xs := towerArrow K n [(hₓ, qx, wx)] px.after
    let Cs := towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq
    ∃ (ζ : towerArrow K m [(hz, q, V)] pV.after ⟶ towerArrow K m [(hz, q', V')] pV'.after)
      (χ : towerArrow K n [(hₓ, qx, wx), TowerStage.balanced w, (hz, q, v)] h₀ ≅
        (Xs ≫ towerArrow K m [(hz, q, V)] pV.after) ≫ Cs)
      (χ' : towerArrow K n [(hₓ, qx, wx), TowerStage.balanced w, (hz, q', v')] h₁ ≅
        (Xs ≫ towerArrow K m [(hz, q', V')] pV'.after) ≫ Cs),
      ζ ≠ 0 ∧ extendBelow (B := [(hz, q, v)]) (B' := [(hz, q', v')])
      [(hₓ, qx, wx), TowerStage.balanced w] hxy pv.after pv'.after h₀ h₁ δ ≫
        χ'.hom = χ.hom ≫ (Xs ◁ ζ) ▷ Cs := by
  intro Xs Cs
  have hyz : ∀ {s : ℤ} {u : List PlanarPiece}, IsPlanarWord m c u →
      towerAfter m [TowerStage.balanced w, (hz, s, u)] = c := fun {s u} pu =>
    (congrArg (towerAfter · [(hz, s, u)]) hw.wordAfter_eq).trans pu.after
  obtain ⟨ι⟩ := exists_pairCrossingIso (k := K) (y := TowerStage.balanced w) (z := (hz, q, v))
    hw.wordAfter_eq pv.after pV hC mV
  obtain ⟨ι'⟩ :=
    exists_pairCrossingIso (k := K) (y := TowerStage.balanced w) (z := (hz, q', v'))
    hw.wordAfter_eq pv'.after pV' hC mV'
  have e : ∀ {u : List PlanarPiece} (_ : wordCrossings u = 0) (s : ℤ),
      (TowerStage.balanced w).hShift + TowerStage.hShift (hz, s, u) +
          ((wordCrossings ((TowerStage.balanced w).word ++ TowerStage.word (hz, s, u)) / 2 : ℕ) :
            ℤ) = hz ∧
        (TowerStage.balanced w).qShift + TowerStage.qShift (hz, s, u) +
          ((wordCrossings ((TowerStage.balanced w).word ++ TowerStage.word (hz, s, u)) / 2 : ℕ) :
            ℤ) = s := by
    intro u hu s
    show -((wordCrossings w / 2 : ℕ) : ℤ) + hz + ((wordCrossings (w ++ u) / 2 : ℕ) : ℤ) =
        hz ∧
      -((wordCrossings w / 2 : ℕ) : ℤ) + s + ((wordCrossings (w ++ u) / 2 : ℕ) : ℤ) = s
    rw [wordCrossings_append, hu]
    constructor <;> simp
  let ι₁ := ι ≪≫ whiskerRightIso (eqToIso (towerArrow_congr (S' := [(hz, q, V)]) (by
    rw [(e pv.crossings q).1, (e pv.crossings q).2]) _ pV.after)) Cs
  let ι₁' := ι' ≪≫ whiskerRightIso (eqToIso (towerArrow_congr (S' := [(hz, q', V')]) (by
    rw [(e pv'.crossings q').1, (e pv'.crossings q').2]) _ pV'.after)) Cs
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := K) hC
  obtain ⟨w', ⟨d₁⟩, ⟨d₂⟩⟩ := exists_inverse_balancedStage (k := K) hw
  let Y := towerArrow K m [TowerStage.balanced w] hw.wordAfter_eq
  obtain ⟨ζ, hζ⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2
    (ι₁.inv ≫ (Y ◁ δ) ≫ ι₁'.hom)
  beta_reduce at hζ
  let χ := fun {s : ℤ} {u : List PlanarPiece} (pu : IsPlanarWord m c u)
      (h : towerAfter n [(hₓ, qx, wx), TowerStage.balanced w, (hz, s, u)] = c) =>
    blockArrowIso (k := K) (hₓ, qx, wx) (TowerStage.balanced w) (hz, s, u) px.after
      hw.wordAfter_eq
      pu.after (hyz pu) h
  refine ⟨ζ, χ pv h₀ ≪≫ whiskerLeftIso Xs ι₁ ≪≫ (α_ _ _ _).symm,
    χ pv' h₁ ≪≫ whiskerLeftIso Xs ι₁' ≪≫ (α_ _ _ _).symm, fun h0 => ?_, ?_⟩
  · exact inv_comp_comp_hom_ne_zero ι₁ ι₁'
      (fun h => hδ ((bijective_whiskerLeft _ w' d₁ d₂).1
        (h.trans (TangleBicat.whiskerLeft_zero _).symm)))
      (hζ.symm.trans ((congrArg (· ▷ Cs) h0).trans (TangleBicat.zero_whiskerRight _)))
  · simp only [χ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% (extendBelow_blockArrowIso (hₓ, qx, wx) (TowerStage.balanced w)
      (z := (hz, q, v)) (z' := (hz, q', v')) px.after hw.wordAfter_eq pv.after pv'.after hxy
      (hyz pv) (hyz pv') h₀ h₁ δ), ← associator_inv_naturality_middle,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, hζ, Iso.hom_inv_id_assoc]

variable {hxy : towerAfter n [(hₓ, qx, wx), TowerStage.balanced w] = m}
  {h₀ : towerAfter n [(hₓ, qx, wx), TowerStage.balanced w, (hz, q, v)] = c}
  {h₁ : towerAfter n [(hₓ, qx, wx), TowerStage.balanced w, (hz, q', v')] = c}
  {Dp Dp' : Diagram m c} (sp : HasSmoothing K m V Dp 0) (sp' : HasSmoothing K m V' Dp' 0)
  (hmX : WordMove n (stagesWord X) (U ++ C)) (s₁ : HasSmoothing K n (wx ++ V) D₁ l₁)
  (s₂ : HasSmoothing K n (wx ++ V') D₂ l₂)
  (hH : stagesHShift X + (wordCrossings (stagesWord X) / 2 : ℕ) = hz + hₓ)

include hδ hqq pU sU px hw pV pV' hC mV mV' sp sp' hmX s₁ s₂ hH

/-- **A map of the highest stage above crossings after a map** that is not zero. -/
theorem comp_extendBelow_ne_zero
    (hl₁ : (l₀ + l₁ : ℤ) ≤
      stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ) - (q + qx) + 1)
    (hl₂ : (l₀ + l₂ : ℤ) ≤
      stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ) - (q' + qx) + 1)
    {A : towerArrow K n X hX ⟶
      towerArrow K n [(hₓ, qx, wx), TowerStage.balanced w, (hz, q, v)] h₀} (hA : A ≠ 0) :
    A ≫ extendBelow (B := [(hz, q, v)]) (B' := [(hz, q', v')])
      [(hₓ, qx, wx), TowerStage.balanced w] hxy pv.after pv'.after h₀ h₁ δ ≠ 0 := by
  obtain ⟨ζ, χ, χ', hζ, hnat⟩ := exists_upperBlockIsos (pv := pv) (pv' := pv') hδ px hw
    pV pV' hC mV mV' hxy (h₀ := h₀) (h₁ := h₁)
  obtain ⟨κ⟩ := exists_stagesCrossingIso (K := K) hX pU hC hmX rfl rfl
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := K) hC
  let Cs := towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq
  obtain ⟨α, hα⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2 (κ.inv ≫ A ≫ χ.hom)
  beta_reduce at hα
  intro H0
  refine comp_whiskerLeft_ne_zero (hp := pV) (hp' := pV') px (hu := pU) sp sp' hζ hqq sU s₁ s₂
    hH hl₁ hl₂
    (fun h => inv_comp_comp_hom_ne_zero κ χ hA
      (hα.symm.trans ((congrArg (· ▷ _) h).trans (TangleBicat.zero_whiskerRight _))))
    ((bijective_whiskerRight Cs C' e₂ e₁).1 ?_)
  refine Eq.trans ?_ (TangleBicat.zero_whiskerRight _).symm
  refine (comp_whiskerRight _ _ _).trans ((congrArg (· ≫ _) hα).trans ?_)
  simp only [Category.assoc]
  rw [← hnat, reassoc_of% H0, zero_comp, comp_zero]

/-- **A map of the highest stage above crossings before a map** that is not zero. -/
theorem extendBelow_comp_ne_zero
    (hl₁ : (l₁ + l₀ : ℤ) ≤
      q + qx - (stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ)) + 1)
    (hl₂ : (l₂ + l₀ : ℤ) ≤
      q' + qx - (stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ)) + 1)
    {E : towerArrow K n [(hₓ, qx, wx), TowerStage.balanced w, (hz, q', v')] h₁ ⟶
      towerArrow K n X hX} (hE : E ≠ 0) :
    extendBelow (B := [(hz, q, v)]) (B' := [(hz, q', v')])
      [(hₓ, qx, wx), TowerStage.balanced w] hxy pv.after pv'.after h₀ h₁ δ ≫ E ≠ 0 := by
  obtain ⟨ζ, χ, χ', hζ, hnat⟩ := exists_upperBlockIsos (pv := pv) (pv' := pv') hδ px hw
    pV pV' hC mV mV' hxy (h₀ := h₀) (h₁ := h₁)
  obtain ⟨κ⟩ := exists_stagesCrossingIso (K := K) hX pU hC hmX rfl rfl
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := K) hC
  let Cs := towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq
  obtain ⟨ε, hε⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2 (χ'.inv ≫ E ≫ κ.hom)
  beta_reduce at hε
  intro H0
  refine whiskerLeft_comp_ne_zero (hp := pV) (hp' := pV') px (hu := pU) sp sp' hζ hqq sU s₁ s₂
    hH hl₁ hl₂
    (fun h => inv_comp_comp_hom_ne_zero χ' κ hE
      (hε.symm.trans ((congrArg (· ▷ _) h).trans (TangleBicat.zero_whiskerRight _))))
    ((bijective_whiskerRight Cs C' e₂ e₁).1 ?_)
  refine Eq.trans ?_ (TangleBicat.zero_whiskerRight _).symm
  refine (comp_whiskerRight _ _ _).trans ((congrArg (_ ≫ ·) hε).trans ?_)
  rw [← cancel_epi χ.hom, ← reassoc_of% hnat, Iso.hom_inv_id_assoc,
    reassoc_of% H0, zero_comp, comp_zero]

end Crossings

section Planar

variable {x y : TowerStage} {Dp Dp' : Diagram m c}
  (hx : towerAfter n [x] = e) (hy : towerAfter e [y] = m)
  (pxy : IsPlanarWord n m (x.word ++ y.word))
  {hxy : towerAfter n [x, y] = m} {h₀ : towerAfter n [x, y, (hz, q, v)] = c}
  {h₁ : towerAfter n [x, y, (hz, q', v')] = c}
  (sp : HasSmoothing K m v Dp 0) (sp' : HasSmoothing K m v' Dp' 0)
  (hmX : WordMove n (stagesWord X) U) (hX0 : wordCrossings (stagesWord X) = 0)
  (s₁ : HasSmoothing K n (x.word ++ y.word ++ v) D₁ l₁)
  (s₂ : HasSmoothing K n (x.word ++ y.word ++ v') D₂ l₂)
  (hH : stagesHShift X = hz + (x.hShift + y.hShift))

include hx hy pxy in
/-- The block as two planar stages, compatibly with a map of the highest. -/
theorem exists_planarBlockIsos :
    let Xs := towerArrow K n [(x.hShift + y.hShift, x.qShift + y.qShift, x.word ++ y.word)]
      pxy.after
    ∃ (χ : towerArrow K n [x, y, (hz, q, v)] h₀ ≅ Xs ≫
      towerArrow K m [(hz, q, v)] pv.after)
      (χ' : towerArrow K n [x, y, (hz, q', v')] h₁ ≅
        Xs ≫ towerArrow K m [(hz, q', v')] pv'.after),
      ∀ f : towerArrow K m [(hz, q, v)] pv.after ⟶ towerArrow K m [(hz, q', v')] pv'.after,
        extendBelow (B := [(hz, q, v)]) (B' := [(hz, q', v')])
        [x, y] hxy pv.after pv'.after h₀ h₁ f ≫ χ'.hom = χ.hom ≫ Xs ◁ f := by
  intro Xs
  obtain ⟨ι⟩ := nonempty_iso_stages (k := K) (S := [x, y])
    (S' := [(x.hShift + y.hShift, x.qShift + y.qShift, x.word ++ y.word)])
    (.of_wordMove (by simpa [stagesWord] using WordMove.refl n (x.word ++ y.word))) hxy pxy.after
    (by simp [stagesHShift, stagesWord, TowerStage.hShift, TowerStage.word])
    (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift])
  let ι' : towerArrow K n [x] hx ≫ towerArrow K e [y] hy ≅ Xs :=
    eqToIso (towerArrow_pair x y hx hy hxy) ≪≫ tangleKomIso ι
  have hyz : ∀ {s : ℤ} {u : List PlanarPiece}, IsPlanarWord m c u →
      towerAfter e [y, (hz, s, u)] = c := fun {s u} pu =>
    (congrArg (towerAfter · [(hz, s, u)]) hy).trans pu.after
  let χ := fun {s : ℤ} {u : List PlanarPiece} (pu : IsPlanarWord m c u)
      (h : towerAfter n [x, y, (hz, s, u)] = c) =>
    blockArrowIso (k := K) x y (hz, s, u) hx hy pu.after (hyz pu) h ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ι' (towerArrow K m [(hz, s, u)] pu.after)
  refine ⟨χ pv h₀, χ pv' h₁, fun f => ?_⟩
  simp only [χ, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (extendBelow_blockArrowIso x y (z := (hz, q, v)) (z' := (hz, q', v')) hx hy
    pv.after pv'.after hxy (hyz pv) (hyz pv') h₀ h₁ f),
    associator_inv_naturality_right_assoc, whisker_exchange]

include hδ hqq pU sU hx hy pxy sp sp' hmX hX0 s₁ s₂ hH

/-- **A map of the highest stage over two planar ones after a map** that is not zero. -/
theorem comp_extendBelow_planar_ne_zero
    (hl₁ : (l₀ + l₁ : ℤ) ≤ stagesQShift X - (q + (x.qShift + y.qShift)) + 1)
    (hl₂ : (l₀ + l₂ : ℤ) ≤ stagesQShift X - (q' + (x.qShift + y.qShift)) + 1)
    {A : towerArrow K n X hX ⟶ towerArrow K n [x, y, (hz, q, v)] h₀} (hA : A ≠ 0) :
    A ≫ extendBelow (B := [(hz, q, v)]) (B' := [(hz, q', v')])
        [x, y] hxy pv.after pv'.after h₀ h₁ δ ≠ 0 := by
  obtain ⟨χ, χ', hnat⟩ := exists_planarBlockIsos (K := K) (pv := pv) (pv' := pv') hx hy pxy
    (hxy := hxy) (h₀ := h₀) (h₁ := h₁)
  obtain ⟨κ⟩ := exists_planarStagesIso (K := K) hX pU hmX hX0
  intro H0
  refine comp_whiskerLeft_ne_zero (hp := pv) (hp' := pv') pxy (hu := pU) sp sp' hδ hqq sU s₁ s₂
    hH hl₁ hl₂ (inv_comp_comp_hom_ne_zero κ χ hA) ?_
  simp only [Category.assoc]
  rw [← hnat δ, reassoc_of% H0, zero_comp, comp_zero]

/-- **A map of the highest stage over two planar ones before a map** that is not zero. -/
theorem extendBelow_planar_comp_ne_zero
    (hl₁ : (l₁ + l₀ : ℤ) ≤ q + (x.qShift + y.qShift) - stagesQShift X + 1)
    (hl₂ : (l₂ + l₀ : ℤ) ≤ q' + (x.qShift + y.qShift) - stagesQShift X + 1)
    {E : towerArrow K n [x, y, (hz, q', v')] h₁ ⟶ towerArrow K n X hX} (hE : E ≠ 0) :
    extendBelow (B := [(hz, q, v)]) (B' := [(hz, q', v')])
        [x, y] hxy pv.after pv'.after h₀ h₁ δ ≫ E ≠ 0 := by
  obtain ⟨χ, χ', hnat⟩ := exists_planarBlockIsos (K := K) (pv := pv) (pv' := pv') hx hy pxy
    (hxy := hxy) (h₀ := h₀) (h₁ := h₁)
  obtain ⟨κ⟩ := exists_planarStagesIso (K := K) hX pU hmX hX0
  intro H0
  refine whiskerLeft_comp_ne_zero (hp := pv) (hp' := pv') pxy (hu := pU) sp sp' hδ hqq sU s₁ s₂
    hH hl₁ hl₂ (inv_comp_comp_hom_ne_zero χ' κ hE) ?_
  rw [← cancel_epi χ.hom, ← reassoc_of% (hnat δ), Iso.hom_inv_id_assoc, reassoc_of% H0,
    zero_comp, comp_zero]

end Planar

end Upper

end FoamCat

end

/-
A circle through a seam of a block.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.StageBeside
import Canon.Lemmas.FoamCategories.Kirby.Planar.StageCircle

/-!
# Dots at a seam of a block with a circle

If two stages of a block move to a crossingless word and crossings, and the block without the
circle to a smoothing and the same crossings, a dot at a seam point of the circle survives between
any birth and any death.  So does one below the highest stage if the two stages below it have no
crossings.

## Main results

* `FoamCat.birth_dot_death_ne_zero_crossings`: a dot above the lowest stage.
* `FoamCat.birth_dot_death_ne_zero_planar`: a dot below the highest stage.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

/-- Crossings with room fit. -/
theorem IsCrossingWord.fits {n : ℕ} : ∀ {w : List PlanarPiece}, IsCrossingWord n w → Fits n w
  | [], _ => trivial
  | p :: w, h => by
    obtain ⟨i, o, hi, rfl⟩ := h p List.mem_cons_self
    exact ⟨by simp [PlanarPiece.place, PlanarPiece.ins]; omega,
      IsCrossingWord.fits (n := n) fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

variable {K : Type} [Field K] {n m e c : ℕ}

/-- **Stages whose word moves to a planar word and crossings.** -/
theorem exists_stagesCrossingIso {S : List TowerStage} {P C : List PlanarPiece} {H Q : ℤ}
    (hS : towerAfter n S = c) (hP : IsPlanarWord n c P) (hC : IsCrossingWord c C)
    (hm : WordMove n (stagesWord S) (P ++ C))
    (hH : H = stagesHShift S + (wordCrossings (stagesWord S) / 2 : ℕ))
    (hQ : Q = stagesQShift S + (wordCrossings (stagesWord S) / 2 : ℕ)) :
    Nonempty (towerArrow K n S hS ≅
      towerArrow K n [(H, Q, P)] hP.after ≫
        towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq) := by
  have h₂ : towerAfter n [(H, Q, P), TowerStage.balanced C] = c := by
    rw [towerAfter_stage_cons]
    exact (congrArg (fun t => towerAfter t [TowerStage.balanced C]) hP.after).trans hC.wordAfter_eq
  rw [towerArrow_pair (H, Q, P) (TowerStage.balanced C) hP.after hC.wordAfter_eq h₂]
  have hpar : wordCrossings (stagesWord S) % 2 = wordCrossings C % 2 := by
    rw [wordCrossings_mod_two hm, wordCrossings_append, hP.crossings, Nat.zero_add]
  obtain ⟨i⟩ := nonempty_iso_stages (k := K) (S := S) (S' := [(H, Q, P), TowerStage.balanced C])
    (.of_wordMove (by simpa [stagesWord, TowerStage.balanced] using hm)) hS h₂
    (by
      have hP0 := hP.crossings
      simp only [stagesHShift, stagesWord, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, TowerStage.balanced,
        TowerStage.hShift, TowerStage.word, wordCrossings, List.map_append, List.sum_append]
        at hpar hP0 hH ⊢
      omega)
    (by
      simp only [stagesHShift, stagesQShift, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, TowerStage.balanced, TowerStage.hShift, TowerStage.qShift] at hH hQ ⊢
      omega)
  exact ⟨tangleKomIso i⟩

variable {x y z : TowerStage} {X : List TowerStage} {P U C : List PlanarPiece} {D : Diagram n c}
  {hₓ qₓ H Q : ℤ} {w : List PlanarPiece}

/-- **A dot above the lowest stage of a block with a circle**, between any birth and any
death. -/
theorem birth_dot_death_ne_zero_crossings (hx : IsPlanarWord n m w) (hP : IsPlanarWord m c P)
    (hU : IsPlanarWord n c U) (hC : IsCrossingWord c C) (hy : towerAfter m [y] = e)
    (hz : towerAfter e [z] = c) (hyz : towerAfter m [y, z] = c)
    (hm : WordMove m (y.word ++ z.word) (P ++ C)) (hmX : WordMove n (stagesWord X) (U ++ C))
    (hX : towerAfter n X = c)
    (hH : stagesHShift X + (wordCrossings (stagesWord X) / 2 : ℕ) =
      y.hShift + z.hShift + (wordCrossings (y.word ++ z.word) / 2 : ℕ) + hₓ)
    (hQ : stagesQShift X + (wordCrossings (stagesWord X) / 2 : ℕ) =
      y.qShift + z.qShift + (wordCrossings (y.word ++ z.word) / 2 : ℕ) + qₓ + 1)
    (hD : HasSmoothing K n (w ++ P) D 1) (hU' : HasSmoothing K n U D 0) (S : Finset ℕ)
    (hS : ∀ i ∈ S,
      (∃ j ∈ S, j ≠ i ∧ ∃ d, SlidesPlaces (wordComplex K n w) (.inr i) (.inr j) d) ∧
        ∃ j ∈ S, j ≠ i ∧ ∃ d, SlidesPlaces (wordComplex K m P) (.inl i) (.inl j) d)
    {i : Fin m} (hi : (i : ℕ) ∈ S)
    {h₀ : towerAfter n [(hₓ, qₓ, w), y, z] = c}
    {h₁ : towerAfter n [(hₓ, qₓ + 2, w), y, z] = c}
    {A : towerArrow K n X hX ⟶ towerArrow K n [(hₓ, qₓ, w), y, z] h₀}
    {E : towerArrow K n [(hₓ, qₓ + 2, w), y, z] h₁ ⟶ towerArrow K n X hX} (hA : A ≠ 0)
    (hE : E ≠ 0) :
    A ≫ extendAbove (B := [(hₓ, qₓ, w)]) (B' := [(hₓ, qₓ + 2, w)]) [y, z] hx.after hx.after hyz
      h₀ h₁ (stageDot hₓ qₓ w hx.after (boundaryEquiv n m (.inr i))) ≫ E ≠ 0 := by
  obtain ⟨ι⟩ := exists_pairCrossingIso (k := K) hy hz hP hC hm
  obtain ⟨κ⟩ := exists_stagesCrossingIso (K := K) (H := stagesHShift X +
    (wordCrossings (stagesWord X) / 2 : ℕ)) (Q := stagesQShift X +
      (wordCrossings (stagesWord X) / 2 : ℕ)) hX hU hC hmX rfl rfl
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := K) hC
  set d : ℤ := ((wordCrossings (y.word ++ z.word) / 2 : ℕ) : ℤ)
  let Cs := towerArrow K c [TowerStage.balanced C] hC.wordAfter_eq
  let Ps := towerArrow K m [(y.hShift + z.hShift + d, y.qShift + z.qShift + d, P)] hP.after
  let χ := fun (q : ℤ) (h : towerAfter n [(hₓ, q, w), y, z] = c) =>
    blockArrowIso (k := K) (hₓ, q, w) y z hx.after hy hz hyz h ≪≫
      whiskerLeftIso (towerArrow K n [(hₓ, q, w)] hx.after) ι ≪≫
      (α_ (towerArrow K n [(hₓ, q, w)] hx.after) Ps Cs).symm
  set δ := stageDot (k := K) hₓ qₓ w hx.after (boundaryEquiv n m (.inr i))
  have nat : extendAbove (B := [(hₓ, qₓ, w)]) (B' := [(hₓ, qₓ + 2, w)]) [y, z] hx.after hx.after
      hyz h₀ h₁ δ ≫ (χ (qₓ + 2) h₁).hom = (χ qₓ h₀).hom ≫ (δ ▷ Ps) ▷ Cs := by
    simp only [χ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% (extendAbove_blockArrowIso (x := (hₓ, qₓ, w)) (x' := (hₓ, qₓ + 2, w))
      y z hx.after hx.after
      hy hz hyz h₀ h₁ δ),
      ← whisker_exchange_assoc, associator_inv_naturality_left]
  obtain ⟨α, hα⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2 (κ.inv ≫ A ≫ (χ qₓ h₀).hom)
  obtain ⟨ε, hε⟩ := (bijective_whiskerRight Cs C' e₂ e₁).2 ((χ (qₓ + 2) h₁).inv ≫ E ≫ κ.hom)
  beta_reduce at hα hε
  have hα0 : α ≠ 0 := fun h => inv_comp_comp_hom_ne_zero κ (χ qₓ h₀) hA
    (hα.symm.trans (by rw [h, TangleBicat.zero_whiskerRight]))
  have hε0 : ε ≠ 0 := fun h => inv_comp_comp_hom_ne_zero (χ (qₓ + 2) h₁) κ hE
    (hε.symm.trans (by rw [h, TangleBicat.zero_whiskerRight]))
  intro H0
  refine birth_lowerStageDot_death_ne_zero hx hP hU hD hU' S hS hH hQ hi hα0 hε0
    ((bijective_whiskerRight Cs C' e₂ e₁).1 ?_)
  refine Eq.trans ?_ (TangleBicat.zero_whiskerRight _).symm
  calc (α ≫ δ ▷ Ps ≫ ε) ▷ Cs = (α ▷ Cs) ≫ (δ ▷ Ps) ▷ Cs ≫ (ε ▷ Cs) := by
        rw [comp_whiskerRight, comp_whiskerRight]
    _ = κ.inv ≫ (A ≫ extendAbove (B := [(hₓ, qₓ, w)]) (B' := [(hₓ, qₓ + 2, w)]) [y, z] hx.after
        hx.after hyz h₀ h₁ δ ≫ E) ≫ κ.hom := by
        rw [hα, hε]
        simp only [Category.assoc]
        rw [← reassoc_of% nat, Iso.hom_inv_id_assoc]
    _ = 0 := by rw [H0, Limits.zero_comp, Limits.comp_zero]

/-- **A dot below the highest stage of a block with a circle** whose two lower stages have no
crossings, between any birth and any death. -/
theorem birth_dot_death_ne_zero_planar {v : List PlanarPiece} {hz qz : ℤ}
    (hxy : IsPlanarWord n e (x.word ++ y.word)) (hv : IsPlanarWord e c v)
    (hU : IsPlanarWord n c U) (hx : towerAfter n [x] = m) (hy : towerAfter m [y] = e)
    (hxy' : towerAfter n [x, y] = e) (hyz : towerAfter m [y, (hz, qz, v)] = c)
    (hyz' : towerAfter m [y, (hz, qz + 2, v)] = c) (hmX : WordMove n (stagesWord X) U)
    (hX0 : wordCrossings (stagesWord X) = 0)
    (hX : towerAfter n X = c) (hH : stagesHShift X = hz + (x.hShift + y.hShift))
    (hQ : stagesQShift X = qz + (x.qShift + y.qShift) + 1)
    (hD : HasSmoothing K n (x.word ++ y.word ++ v) D 1) (hU' : HasSmoothing K n U D 0)
    (S : Finset ℕ)
    (hS : ∀ i ∈ S,
      (∃ j ∈ S, j ≠ i ∧ ∃ d,
        SlidesPlaces (wordComplex K n (x.word ++ y.word)) (.inr i) (.inr j) d) ∧
        ∃ j ∈ S, j ≠ i ∧ ∃ d, SlidesPlaces (wordComplex K e v) (.inl i) (.inl j) d)
    {i : Fin e} (hi : (i : ℕ) ∈ S)
    {h₀ : towerAfter n [x, y, (hz, qz, v)] = c} {h₁ : towerAfter n [x, y, (hz, qz + 2, v)] = c}
    {A : towerArrow K n X hX ⟶ towerArrow K n [x, y, (hz, qz, v)] h₀}
    {E : towerArrow K n [x, y, (hz, qz + 2, v)] h₁ ⟶ towerArrow K n X hX} (hA : A ≠ 0)
    (hE : E ≠ 0) :
    A ≫ extendBelow (B := [(hz, qz, v)]) (B' := [(hz, qz + 2, v)]) [x, y] hxy' hv.after hv.after
      h₀ h₁ (stageDot hz qz v hv.after (boundaryEquiv e c (.inl i))) ≫ E ≠ 0 := by
  obtain ⟨κ⟩ := nonempty_iso_stages (k := K) (S := X)
    (S' := [(stagesHShift X, stagesQShift X, U)])
    (.of_wordMove (by simpa [stagesWord] using hmX)) hX hU.after
    (by simp [stagesHShift, stagesWord, TowerStage.hShift, TowerStage.word, hU.crossings] at hX0 ⊢
        omega)
    (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift])
  obtain ⟨ι⟩ := nonempty_iso_stages (k := K) (S := [x, y])
    (S' := [(x.hShift + y.hShift, x.qShift + y.qShift, x.word ++ y.word)])
    (.of_wordMove (by simpa [stagesWord] using WordMove.refl n (x.word ++ y.word))) hxy' hxy.after
    (by simp [stagesHShift, stagesWord, TowerStage.hShift, TowerStage.word])
    (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift])
  let Xs := towerArrow K n [(x.hShift + y.hShift, x.qShift + y.qShift, x.word ++ y.word)] hxy.after
  let ι' : towerArrow K n [x] hx ≫ towerArrow K m [y] hy ≅ Xs :=
    eqToIso (towerArrow_pair x y hx hy hxy') ≪≫ tangleKomIso ι
  let χ := fun (q : ℤ) (h : towerAfter n [x, y, (hz, q, v)] = c)
      (hyz : towerAfter m [y, (hz, q, v)] = c) =>
    blockArrowIso (k := K) x y (hz, q, v) hx hy hv.after hyz h ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ι' (towerArrow K e [(hz, q, v)] hv.after)
  set δ := stageDot (k := K) hz qz v hv.after (boundaryEquiv e c (.inl i))
  have nat : extendBelow (B := [(hz, qz, v)]) (B' := [(hz, qz + 2, v)]) [x, y] hxy' hv.after
      hv.after h₀ h₁ δ ≫ (χ (qz + 2) h₁ hyz').hom = (χ qz h₀ hyz).hom ≫ Xs ◁ δ := by
    simp only [χ, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% (extendBelow_blockArrowIso x y (z := (hz, qz, v)) (z' := (hz, qz + 2, v))
      hx hy hv.after
      hv.after hxy' hyz hyz' h₀ h₁ δ),
      associator_inv_naturality_right_assoc, whisker_exchange]
  let κ' : towerArrow K n X hX ≅
      towerArrow K n [(stagesHShift X, stagesQShift X, U)] hU.after := tangleKomIso κ
  intro H0
  refine birth_upperStageDot_death_ne_zero hxy hv hU hD hU' S hS hH hQ hi
    (inv_comp_comp_hom_ne_zero κ' (χ qz h₀ hyz) hA)
    (inv_comp_comp_hom_ne_zero (χ (qz + 2) h₁ hyz') κ' hE) ?_
  refine Eq.trans ?_ (show κ'.inv ≫ (A ≫ extendBelow (B := [(hz, qz, v)])
    (B' := [(hz, qz + 2, v)]) [x, y] hxy' hv.after hv.after h₀ h₁ δ ≫ E) ≫ κ'.hom = 0 by
      rw [H0, Limits.zero_comp, Limits.comp_zero])
  simp only [Category.assoc]
  exact congrArg (κ'.inv ≫ A ≫ ·) (by rw [← reassoc_of% nat, Iso.hom_inv_id_assoc])

end FoamCat

end

import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow
import Canon.Lemmas.FoamCategories.Kirby.Windows.NestedWindows
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Moving a shift to the next level

A quantum shift of `a` is moved from the junction below a layer to the junction above it: split off
as straight strands, carried over the layer and joined to the upper junction.  Local moves pass
such moves of shifts, as their windows see only the split strands.

## Main definitions

* `FoamCat.stageSplitBelow`, `FoamCat.stageSplitAbove`: a part of a shift split off.
* `FoamCat.shiftBlock`: the move in three stages.
* `FoamCat.IsShiftMove`: the move in a tower.

## Main results

* `FoamCat.exists_isShiftMove`, `FoamCat.IsShiftMove.isIso`: moves exist and are isomorphisms.
* `FoamCat.IsShiftMove.exists_localMove`: local moves pass them.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m₁ m₂ c : ℕ}

section Block

variable (h q a : ℤ) {q' : ℤ} (e : q' = q + a) (w : List PlanarPiece) (hw : wordAfter n w = c)

/-- **A part of the shift of a stage split off below it.** -/
def stageSplitBelow : towerArrow k n [(h, q', w)] hw ≅
    towerArrow k n [(0, a, [])] rfl ≫ towerArrow k n [(h, q, w)] hw :=
  stageBelowIso h q' w hw ≪≫ whiskerRightIso (strandsAddAboveIso n h q a e) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (stageBelowIso h q w hw).symm

/-- **A part of the shift of a stage split off above it.** -/
def stageSplitAbove : towerArrow k n [(h, q', w)] hw ≅
    towerArrow k n [(h, q, w)] hw ≫ towerArrow k c [(0, a, [])] rfl :=
  stageAboveIso h q' w hw ≪≫ whiskerLeftIso _ (strandsAddIso c h q a e) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (stageAboveIso h q w hw).symm _

end Block

variable (k) in
/-- Two shifts of straight strands around a stage can be exchanged. -/
theorem nonempty_shiftHop (y : TowerStage) (hy : towerAfter n [y] = c) (a b : ℤ) :
    Nonempty (towerArrow k n [(0, a, []), y, (0, b, [])] hy ≅
      towerArrow k n [(0, b, []), y, (0, a, [])] hy) := by
  obtain ⟨i⟩ := nonempty_iso_block (k := k) (x := (0, a, [])) (y := y) (z := (0, b, []))
    (x' := (0, b, [])) (y' := y) (z' := (0, a, [])) (WordMove.refl _ _) hy hy
    (by rw [wordAfter_append, wordAfter_append]; exact hy) rfl (by simp [TowerStage.qShift]; ring)
  exact ⟨tangleKomIso i⟩

/-- An exchange of two shifts of straight strands around a stage. -/
def shiftHop (y : TowerStage) (hy : towerAfter n [y] = c) (a b : ℤ) :
    towerArrow k n ([(0, a, [])] ++ [y, (0, b, [])]) hy ≅
      towerArrow k n ([(0, b, [])] ++ [y, (0, a, [])]) hy :=
  (nonempty_shiftHop k y hy a b).some

section Block

variable (hₓ qx : ℤ) (hz qz : ℤ) (a : ℤ) {qx' qz' : ℤ} (ex : qx' = qx + a) (ez : qz' = qz + a)
  (u : List PlanarPiece) (y : TowerStage) (v : List PlanarPiece) (hu : wordAfter n u = m₁)
  (hy : towerAfter m₁ [y] = m₂) (hv : wordAfter m₂ v = c)

/-- **A shift moved from the lower of three stages to the upper.** -/
def shiftBlock :
    towerArrow k n [(hₓ, qx', u), y, (hz, qz, v)]
        (towerAfter_window (B := [(hₓ, qx', u)]) hu (towerAfter_window hy hv)) ⟶
      towerArrow k n [(hₓ, qx, u), y, (hz, qz', v)]
        (towerAfter_window (B := [(hₓ, qx, u)]) hu (towerAfter_window hy hv)) :=
  lowerConj (P := [(hₓ, qx', u), y]) (P' := [(hₓ, qx, u), y]) (X := [(0, 0, [])])
    (X' := [(0, a, [])]) (Z := [(hz, qz, v)]) (Z' := [(hz, qz', v)])
    (towerAfter_window (B := [(hₓ, qx', u)]) hu hy) (towerAfter_window (B := [(hₓ, qx, u)]) hu hy)
    (stageSplitBelow hz qz 0 (add_zero qz).symm v hv) (stageSplitBelow hz qz a ez v hv)
    (upperConj (U := [y, (0, 0, [])]) (U' := [y, (0, a, [])]) (Y := [(0, a, [])])
      (Y' := [(0, 0, [])]) (Z := [(hₓ, qx', u)]) (Z' := [(hₓ, qx, u)])
      (hy : towerAfter m₁ [y, (0, 0, [])] = m₂) (hy : towerAfter m₁ [y, (0, a, [])] = m₂)
      (stageSplitAbove hₓ qx a ex u hu) (stageSplitAbove hₓ qx 0 (add_zero qx).symm u hu)
      (shiftHop y hy a 0).hom)

/-- The move in the other order of carrying. -/
theorem shiftBlock_eq :
    shiftBlock (k := k) hₓ qx hz qz a ex ez u y v hu hy hv =
      upperConj (U := [y, (hz, qz, v)]) (U' := [y, (hz, qz', v)]) (Y := [(0, a, [])])
        (Y' := [(0, 0, [])]) (Z := [(hₓ, qx', u)]) (Z' := [(hₓ, qx, u)])
        (towerAfter_window hy hv) (towerAfter_window hy hv)
        (stageSplitAbove hₓ qx a ex u hu) (stageSplitAbove hₓ qx 0 (add_zero qx).symm u hu)
        (lowerConj (P := [(0, a, []), y]) (P' := [(0, 0, []), y]) (X := [(0, 0, [])])
          (X' := [(0, a, [])]) (Z := [(hz, qz, v)]) (Z' := [(hz, qz', v)])
          (hy : towerAfter m₁ [(0, a, []), y] = m₂) (hy : towerAfter m₁ [(0, 0, []), y] = m₂)
          (stageSplitBelow hz qz 0 (add_zero qz).symm v hv) (stageSplitBelow hz qz a ez v hv)
          (shiftHop y hy a 0).hom) :=
  lowerConj_upperConj_comm (hy := hy) _ _ _ _ _

instance : IsIso (shiftBlock (k := k) hₓ qx hz qz a ex ez u y v hu hy hv) := by
  have : IsIso (upperConj (k := k) (U := [y, (0, 0, [])]) (U' := [y, (0, a, [])])
      (Y := [(0, a, [])]) (Y' := [(0, 0, [])]) (Z := [(hₓ, qx', u)]) (Z' := [(hₓ, qx, u)])
      (hy : towerAfter m₁ [y, (0, 0, [])] = m₂) (hy : towerAfter m₁ [y, (0, a, [])] = m₂)
      (stageSplitAbove hₓ qx a ex u hu) (stageSplitAbove hₓ qx 0 (add_zero qx).symm u hu)
      (shiftHop y hy a 0).hom) := by
    unfold upperConj
    have hg : IsIso ((shiftHop (k := k) y hy a 0).hom) := Iso.isIso_hom _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _
      (@whiskerLeft_isIso _ _ _ _ _ _ _ _ _ hg) _)
  exact @isIso_lowerConj k _ n m₂ m₂ c _ _ _ _ _ _ _ m₂ _ _ rfl rfl _ _ _ _ _ _ this

end Block

variable {n₀ b pos : ℕ} {a : ℤ} {S S' S₂ S₂' : List TowerStage} {hS : towerAfter n₀ S = b}
  {hS' : towerAfter n₀ S' = b} {hS₂ : towerAfter n₀ S₂ = b} {hS₂' : towerAfter n₀ S₂' = b}

/-- The map moves the shift `a` from the stage at the place `pos` to the one two above. -/
def IsShiftMove (pos : ℕ) (a : ℤ) (e : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S₂ hS₂) : Prop :=
  ∃ (n m₁ m₂ c : ℕ) (hₓ qx hz qz qx' qz' : ℤ) (ex : qx' = qx + a) (ez : qz' = qz + a)
    (u : List PlanarPiece) (y : TowerStage) (v : List PlanarPiece) (hu : wordAfter n u = m₁)
    (hy : towerAfter m₁ [y] = m₂) (hv : wordAfter m₂ v = c),
    IsLift pos (shiftBlock hₓ qx hz qz a ex ez u y v hu hy hv) e

/-- **Moves of shifts exist.** -/
theorem exists_isShiftMove {pre post : List TowerStage} {hₓ qx hz qz qx' qz' : ℤ}
    {u v : List PlanarPiece} {y : TowerStage} (ex : qx' = qx + a) (ez : qz' = qz + a)
    (eS : S = pre ++ ([(hₓ, qx', u), y, (hz, qz, v)] ++ post))
    (eS₂ : S₂ = pre ++ ([(hₓ, qx, u), y, (hz, qz', v)] ++ post)) :
    ∃ e : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S₂ hS₂, IsShiftMove pre.length a e := by
  let m₁ := wordAfter (towerAfter n₀ pre) u
  let m₂ := towerAfter m₁ [y]
  have hpost : towerAfter (wordAfter m₂ v) post = b := by
    have h := hS
    rw [eS, towerAfter_append, towerAfter_append] at h
    exact h
  obtain ⟨e, he⟩ := exists_isLift (k := k)
    (shiftBlock hₓ qx hz qz a ex ez u y v (rfl : _ = m₁) (rfl : _ = m₂) rfl) (hS := hS)
    (hS' := hS₂) eS eS₂ rfl hpost
  exact ⟨e, _, _, _, _, hₓ, qx, hz, qz, qx', qz', ex, ez, u, y, v, rfl, rfl, rfl, he⟩

/-- **Moves of shifts are isomorphisms.** -/
theorem IsShiftMove.isIso {e : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S₂ hS₂}
    (he : IsShiftMove pos a e) : IsIso e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l⟩ := he
  exact l.isIso

variable {e : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S₂ hS₂}
  {e' : towerArrow k n₀ S' hS' ⟶ towerArrow k n₀ S₂' hS₂'}
  {f : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S' hS'}

/-- A local move in the layer above passes a move of a shift. -/
theorem IsShiftMove.exists_localMove_above (he : IsShiftMove pos a e) (he' : IsShiftMove pos a e')
    (hf : IsStageMove (pos + 2) S S' hS hS' f) :
    ∃ f₂, IsStageMove (pos + 2) S₂ S₂' hS₂ hS₂' f₂ ∧ f ≫ e' = e ≫ f₂ := by
  obtain ⟨x₀, y₀, z₀, x₁, y₁, z₁, md, cd, hB, hB', g, hg, lf⟩ := hf.exists_isLift
  obtain ⟨n, m₁, m₂, c, hₓ, qx, hz, qz, qx', qz', ex, ez, u, y, v, hu, hy, hv, le⟩ := he
  obtain ⟨n', m₁', m₂', c', hₓ', qxb, hz', qzb, qxb', qzb', ex', ez', u', y', v', hu', hy', hv',
    le'⟩ := he'
  obtain ⟨pre, post, hpre, hpost, eS, eS₂, hl, -⟩ := id le
  obtain ⟨pre', post', hpre', hpost', eS', eS₂', hl', -⟩ := id le'
  obtain ⟨A, R, hA, hR, eA, eA', hlA, -⟩ := id lf
  obtain ⟨rfl, k₁⟩ : A = pre ++ [(hₓ, qx', u), y] ∧
      [x₀, y₀, z₀] ++ R = [(hz, qz, v)] ++ post := by
    refine List.append_inj (eA.symm.trans (eS.trans ?_)) ?_
    · simp
    · simp [hlA, hl]
  obtain ⟨k₂, k₃⟩ : pre ++ [(hₓ, qx', u), y] = pre' ++ [(hₓ', qxb', u'), y'] ∧
      [x₁, y₁, z₁] ++ R = [(hz', qzb, v')] ++ post' := by
    refine List.append_inj (eA'.symm.trans (eS'.trans ?_)) ?_
    · simp
    · simp [hl, hl']
  obtain ⟨rfl, k₄⟩ := List.append_inj k₂ (hl.trans hl'.symm)
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at k₄
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at k₁ k₃
  obtain ⟨rfl, rfl⟩ := k₁
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := k₄
  obtain ⟨rfl, rfl⟩ := k₃
  obtain rfl : qx = qxb := by omega
  obtain rfl : n = n' := hpre.symm.trans hpre'
  obtain rfl : m₁ = m₁' := hu.symm.trans hu'
  obtain rfl : m₂ = m₂' := hy.symm.trans hy'
  obtain rfl : m₂ = md := by
    rw [← hA, towerAfter_append, hpre]
    exact (towerAfter_window (B := [(hₓ, qx', u)]) hu hy).symm
  have hU₀ : towerAfter c [y₀, z₀] = cd := hv ▸ hB
  have hU₁ : towerAfter c' [y₁, z₁] = cd := hv' ▸ hB'
  obtain ⟨g', hg'⟩ := (upperConj_bijective (k := k) (U := [y₀, z₀]) (U' := [y₁, z₁])
    (hU := hU₀) (hU' := hU₁) (stageSplitBelow hz qz 0 (add_zero qz).symm v hv)
    (stageSplitBelow hz' qzb 0 (add_zero qzb).symm v' hv')
    (fun P P' => bijective_strands_whiskerLeft (k := k) 0 0 P P')).2 g
  have hg₂ : upperConj (k := k) (U := [y₀, z₀]) (U' := [y₁, z₁]) hU₀ hU₁
      (stageSplitBelow hz qz a ez v hv) (stageSplitBelow hz' qzb a ez' v' hv') g' ≠ 0 := by
    intro h0
    refine hg ?_
    have : g' = 0 := (upperConj_bijective _ _
      (fun P P' => bijective_strands_whiskerLeft (k := k) 0 a P P')).1
        (h0.trans (by simp [upperConj]))
    rw [← hg', this]
    simp [upperConj]
  obtain ⟨f₂, hf₂⟩ := exists_isLift (k := k) (B := [(hz, qz', v), y₀, z₀])
    (B' := [(hz', qzb', v'), y₁, z₁]) (S := S₂) (S' := S₂') (hS := hS₂) (hS' := hS₂')
    (pre := pre ++ [(hₓ, qx, u), y]) (post := R)
    (upperConj (k := k) (U := [y₀, z₀]) (U' := [y₁, z₁]) hU₀ hU₁
      (stageSplitBelow hz qz a ez v hv) (stageSplitBelow hz' qzb a ez' v' hv') g')
    (eS₂.trans (by simp)) (eS₂'.trans (by simp))
    (by rw [towerAfter_append, hpre]; exact towerAfter_window (B := [(hₓ, qx, u)]) hu hy) hR
  rw [show (pre ++ [(hₓ, qx, u), y]).length = pos + 2 by simp [hl]] at hf₂
  refine ⟨f₂, hf₂.isStageMove hg₂, ?_⟩
  rw [← hg'] at lf
  exact (IsLift.exchange _ _ _ _ le hf₂ lf le').symm

/-- A local move in the layer below passes a move of a shift. -/
theorem IsShiftMove.exists_localMove_below (he : IsShiftMove (pos + 2) a e)
    (he' : IsShiftMove (pos + 2) a e') (hf : IsStageMove pos S S' hS hS' f) :
    ∃ f₂, IsStageMove pos S₂ S₂' hS₂ hS₂' f₂ ∧ f ≫ e' = e ≫ f₂ := by
  obtain ⟨x₀, y₀, z₀, x₁, y₁, z₁, md, cd, hB, hB', g, hg, lf⟩ := hf.exists_isLift
  obtain ⟨n, m₁, m₂, c, hₓ, qx, hz, qz, qx', qz', ex, ez, u, y, v, hu, hy, hv, le⟩ := he
  obtain ⟨n', m₁', m₂', c', hₓ', qxb, hz', qzb, qxb', qzb', ex', ez', u', y', v', hu', hy', hv',
    le'⟩ := he'
  obtain ⟨pre, post, hpre, hpost, eS, eS₂, hl, -⟩ := id le
  obtain ⟨pre', post', hpre', hpost', eS', eS₂', hl', -⟩ := id le'
  obtain ⟨A, R, hA, hR, eA, eA', hlA, -⟩ := id lf
  obtain ⟨rfl, k₁⟩ : pre = A ++ [x₀, y₀] ∧ [(hₓ, qx', u), y, (hz, qz, v)] ++ post = [z₀] ++ R := by
    refine List.append_inj (eS.symm.trans (eA.trans ?_)) ?_
    · simp
    · simp [hlA, hl]
  obtain ⟨rfl, k₂⟩ : pre' = A ++ [x₁, y₁] ∧
      [(hₓ', qxb', u'), y', (hz', qzb, v')] ++ post' = [z₁] ++ R := by
    refine List.append_inj (eS'.symm.trans (eA'.trans ?_)) ?_
    · simp
    · simp [hlA, hl']
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at k₁ k₂
  obtain ⟨rfl, rfl⟩ := k₁
  obtain ⟨rfl, k₂⟩ := k₂
  simp only [List.cons.injEq, Prod.mk.injEq] at k₂
  obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := k₂
  obtain rfl : qz' = qzb' := by omega
  have e₀ : towerAfter md [x₀, y₀] = n := by rw [← hA, ← towerAfter_append, hpre]
  have e₁ : towerAfter md [x₁, y₁] = n' := by rw [← hA, ← towerAfter_append, hpre']
  obtain rfl : m₁ = cd := by
    have h := hB
    rw [show ([x₀, y₀, (hₓ, qx', u)] : List TowerStage) = [x₀, y₀] ++ [(hₓ, qx', u)] from rfl,
      towerAfter_append, e₀] at h
    exact hu.symm.trans h
  obtain rfl : m₁' = m₁ := by
    have h := hB'
    rw [show ([x₁, y₁, (hₓ', qxb', u')] : List TowerStage) = [x₁, y₁] ++ [(hₓ', qxb', u')] from rfl,
      towerAfter_append, e₁] at h
    exact hu'.symm.trans h
  obtain rfl : m₂' = m₂ := hy'.symm.trans hy
  obtain rfl : c' = c := hv'.symm.trans hv
  obtain ⟨g₀, hg₀⟩ := (lowerConj_bijective (k := k) (P := [x₀, y₀]) (P' := [x₁, y₁]) (hP := e₀)
    (hP' := e₁) (stageSplitAbove hₓ qx a ex u hu) (stageSplitAbove hₓ' qxb a ex' u' hu')
    (fun P P' => bijective_strands_whiskerRight (k := k) 0 a P P')).2 g
  have hg₂ : lowerConj (k := k) e₀ e₁ (stageSplitAbove hₓ qx 0 (add_zero qx).symm u hu)
      (stageSplitAbove hₓ' qxb 0 (add_zero qxb).symm u' hu') g₀ ≠ 0 := by
    intro h0
    refine hg ?_
    have : g₀ = 0 := (lowerConj_bijective _ _
      (fun P P' => bijective_strands_whiskerRight (k := k) 0 0 P P')).1
        (h0.trans (by simp [lowerConj]))
    rw [← hg₀, this]
    simp [lowerConj]
  obtain ⟨f₂, hf₂⟩ := exists_isLift (k := k) (B := [x₀, y₀, (hₓ, qx, u)])
    (B' := [x₁, y₁, (hₓ', qxb, u')]) (S := S₂) (S' := S₂') (hS := hS₂) (hS' := hS₂')
    (pre := A) (post := [y'] ++ ([(hz', qz', v')] ++ post'))
    (lowerConj (k := k) e₀ e₁ (stageSplitAbove hₓ qx 0 (add_zero qx).symm u hu)
      (stageSplitAbove hₓ' qxb 0 (add_zero qxb).symm u' hu') g₀)
    (eS₂.trans (by simp)) (eS₂'.trans (by simp)) hA
    (towerAfter_window hy (towerAfter_window (B := [(hz', qz', v')]) hv hpost))
  rw [hlA] at hf₂
  refine ⟨f₂, hf₂.isStageMove hg₂, ?_⟩
  rw [← hg₀] at lf
  rw [shiftBlock_eq] at le le'
  exact IsLift.exchange _ _ _ _ lf le' le hf₂

/-- A local move in the same layer passes a move of a shift. -/
theorem IsShiftMove.exists_localMove_same (he : IsShiftMove pos a e) (he' : IsShiftMove pos a e')
    (hf : IsStageMove pos S S' hS hS' f) :
    ∃ f₂, IsStageMove pos S₂ S₂' hS₂ hS₂' f₂ ∧ f ≫ e' = e ≫ f₂ := by
  obtain ⟨x₀, y₀, z₀, x₁, y₁, z₁, md, cd, hB, hB', g, hg, lf⟩ := hf.exists_isLift
  obtain ⟨n, m₁, m₂, c, hₓ, qx, hz, qz, qx', qz', ex, ez, u, y, v, hu, hy, hv, le⟩ := he
  obtain ⟨n', m₁', m₂', c', hₓ', qxb, hz', qzb, qxb', qzb', ex', ez', u', y', v', hu', hy', hv',
    le'⟩ := he'
  obtain ⟨pre, post, hpre, hpost, eS, eS₂, hl, -⟩ := id le
  obtain ⟨pre', post', hpre', hpost', eS', eS₂', hl', -⟩ := id le'
  obtain ⟨A, R, hA, hR, eA, eA', hlA, -⟩ := id lf
  obtain ⟨rfl, k₁⟩ := List.append_inj (eS.symm.trans eA) (hl.trans hlA.symm)
  obtain ⟨rfl, k₂⟩ := List.append_inj (eS'.symm.trans eA') (hl'.trans hlA.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at k₁ k₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := k₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := k₂
  obtain rfl : md = n := hA.symm.trans hpre
  obtain rfl : n' = md := hpre'.symm.trans hpre
  obtain rfl : c = cd := (towerAfter_window (B := [(hₓ, qx', u)]) hu
    (towerAfter_window (post := [(hz, qz, v)]) hy hv)).symm.trans hB
  obtain rfl : c' = c := (towerAfter_window (B := [(hₓ', qxb', u')]) hu'
    (towerAfter_window (post := [(hz', qzb, v')]) hy' hv')).symm.trans hB'
  let E := shiftBlock (k := k) hₓ qx hz qz a ex ez u y v hu hy hv
  let E' := shiftBlock (k := k) hₓ' qxb hz' qzb a ex' ez' u' y' v' hu' hy' hv'
  obtain ⟨f₂, hf₂⟩ := exists_isLift (k := k) (S := S₂) (S' := S₂') (hS := hS₂) (hS' := hS₂')
    (inv E ≫ g ≫ E') eS₂ eS₂' hpre hpost
  rw [hl] at hf₂
  refine ⟨f₂, hf₂.isStageMove (fun h0 => hg ?_), (lf.comp le').eq ?_⟩
  · simpa using congrArg (fun t => E ≫ t ≫ inv E') h0
  · exact (by simp [E, E'] : E ≫ inv E ≫ g ≫ E' = g ≫ E') ▸ le.comp hf₂

/-- A local move further up or down passes a move of a shift. -/
theorem IsShiftMove.exists_localMove_far {pos' : ℕ} (he : IsShiftMove pos a e)
    (he' : IsShiftMove pos a e') (hf : IsStageMove pos' S S' hS hS' f)
    (hpos : pos' + 3 ≤ pos ∨ pos + 3 ≤ pos') :
    ∃ f₂, IsStageMove pos' S₂ S₂' hS₂ hS₂' f₂ ∧ f ≫ e' = e ≫ f₂ := by
  obtain ⟨x₀, y₀, z₀, x₁, y₁, z₁, md, cd, hB, hB', g, hg, lf⟩ := hf.exists_isLift
  obtain ⟨n, m₁, m₂, c, hₓ, qx, hz, qz, qx', qz', ex, ez, u, y, v, hu, hy, hv, le⟩ := he
  obtain ⟨n', m₁', m₂', c', hₓ', qxb, hz', qzb, qxb', qzb', ex', ez', u', y', v', hu', hy', hv',
    le'⟩ := he'
  obtain ⟨pre, post, hpre, hpost, eS, eS₂, hl, -⟩ := id le
  obtain ⟨pre', post', hpre', hpost', eS', eS₂', hl', -⟩ := id le'
  obtain ⟨A, R, hA, hR, eA, eA', hlA, -⟩ := id lf
  rcases hpos with hpos | hpos
  · -- the move lies below: the stages between are shared
    obtain ⟨M, rfl, rfl⟩ : ∃ M, pre = A ++ [x₀, y₀, z₀] ++ M ∧
        R = M ++ ([(hₓ, qx', u), y, (hz, qz, v)] ++ post) := by
      have e₀ := (eA.symm.trans eS)
      rw [← List.append_assoc] at e₀
      obtain ⟨M, q₁, q₂⟩ | ⟨M, q₁, q₂⟩ := List.append_eq_append_iff.1 e₀
      · exact ⟨M, q₁, q₂⟩
      · have := congrArg List.length q₁
        simp [hlA, hl] at this
        obtain rfl : M = [] := List.length_eq_zero_iff.1 (by omega)
        exact ⟨[], by simpa using q₁.symm, by simpa using q₂.symm⟩
    obtain ⟨rfl, k₁⟩ : pre' = A ++ [x₁, y₁, z₁] ++ M ∧
        [(hₓ', qxb', u'), y', (hz', qzb, v')] ++ post' =
          [(hₓ, qx', u), y, (hz, qz, v)] ++ post := by
      refine List.append_inj (eS'.symm.trans (eA'.trans ?_)) ?_
      · simp
      · rw [hl', ← hl]; simp
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at k₁
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := k₁
    obtain rfl : qxb = qx := by omega
    obtain rfl : qzb' = qz' := by omega
    obtain rfl : n' = n := by
      rw [← hpre, ← hpre', towerAfter_append, towerAfter_append, towerAfter_append,
        towerAfter_append, hA, hB, hB']
    obtain rfl : m₁' = m₁ := hu'.symm.trans hu
    obtain rfl : m₂' = m₂ := hy'.symm.trans hy
    obtain rfl : c' = c := hv'.symm.trans hv
    obtain ⟨f₂, hf₂⟩ := exists_isLift (k := k) (S := S₂) (S' := S₂') (hS := hS₂) (hS' := hS₂')
      (pre := A) (post := M ++ ([(hₓ', qxb, u'), y', (hz', qzb', v')] ++ post')) g
      (eS₂.trans (by simp)) (eS₂'.trans (by simp)) hA
      (towerAfter_window (by
        have h := hpre
        rwa [towerAfter_append, towerAfter_append, hA, hB] at h)
        (towerAfter_window (towerAfter_window (B := [(hₓ', qxb, u')]) hu
          (towerAfter_window (post := [(hz', qzb', v')]) hy hv)) hpost))
    rw [hlA] at hf₂
    exact ⟨f₂, hf₂.isStageMove hg, lf.comm le' le hf₂ rfl (by simpa using hpos)⟩
  · -- the move lies above
    obtain ⟨M, rfl, rfl⟩ : ∃ M, A = pre ++ [(hₓ, qx', u), y, (hz, qz, v)] ++ M ∧
        post = M ++ ([x₀, y₀, z₀] ++ R) := by
      have e₀ := (eS.symm.trans eA)
      rw [← List.append_assoc] at e₀
      obtain ⟨M, q₁, q₂⟩ | ⟨M, q₁, q₂⟩ := List.append_eq_append_iff.1 e₀
      · exact ⟨M, q₁, q₂⟩
      · have := congrArg List.length q₁
        simp [hlA, hl] at this
        obtain rfl : M = [] := List.length_eq_zero_iff.1 (by omega)
        exact ⟨[], by simpa using q₁.symm, by simpa using q₂.symm⟩
    obtain ⟨rfl, k₁⟩ : pre' = pre ∧ [(hₓ', qxb', u'), y', (hz', qzb, v')] ++ post' =
        [(hₓ, qx', u), y, (hz, qz, v)] ++ (M ++ ([x₁, y₁, z₁] ++ R)) := by
      refine List.append_inj (eS'.symm.trans (eA'.trans ?_)) (hl'.trans hl.symm)
      simp
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at k₁
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := k₁
    obtain rfl : qxb = qx := by omega
    obtain rfl : qzb' = qz' := by omega
    obtain rfl : n' = n := hpre'.symm.trans hpre
    obtain rfl : m₁' = m₁ := hu'.symm.trans hu
    obtain rfl : m₂' = m₂ := hy'.symm.trans hy
    obtain rfl : c' = c := hv'.symm.trans hv
    obtain ⟨f₂, hf₂⟩ := exists_isLift (k := k) (S := S₂) (S' := S₂') (hS := hS₂) (hS' := hS₂')
      (pre := pre' ++ [(hₓ', qxb, u'), y', (hz', qzb', v')] ++ M) (post := R) g
      (eS₂.trans (by simp)) (eS₂'.trans (by simp))
      (by
        rw [towerAfter_append, towerAfter_append, hpre] at hA ⊢
        exact hA) hR
    rw [show (pre' ++ [(hₓ', qxb, u'), y', (hz', qzb', v')] ++ M).length = pos' by
      simp at hlA ⊢; omega] at hf₂
    exact ⟨f₂, hf₂.isStageMove hg, (le.comm hf₂ lf le' rfl (by simpa using hpos)).symm⟩

/-- **Local moves pass moves of shifts**, at places that agree modulo two. -/
theorem IsShiftMove.exists_localMove {j j' : ℕ} (he : IsShiftMove (2 * j) a e)
    (he' : IsShiftMove (2 * j) a e') (hf : IsStageMove (2 * j') S S' hS hS' f) :
    ∃ f₂, IsStageMove (2 * j') S₂ S₂' hS₂ hS₂' f₂ ∧ f ≫ e' = e ≫ f₂ := by
  rcases (by omega : j' = j + 1 ∨ j = j' + 1 ∨ j = j' ∨ j' + 2 ≤ j ∨ j + 2 ≤ j') with
    rfl | rfl | rfl | h | h
  · exact he.exists_localMove_above he' hf
  · exact he.exists_localMove_below he' hf
  · exact he.exists_localMove_same he' hf
  all_goals exact he.exists_localMove_far he' hf (by omega)

end FoamCat

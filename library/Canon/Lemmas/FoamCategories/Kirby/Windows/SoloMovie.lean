/-
The steps of a turn alone as local moves.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.LayerSaddle
import Canon.Lemmas.FoamCategories.Kirby.Windows.Movie
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.SlideDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloTurn

/-!
# The movie of a turn alone

A slide is the lift of an isomorphism of three stages, so is its inverse, and the saddle at the
mark is the lift of a map of the same three stages that is not zero.  So a slide back is a local
move, and so are the last slide followed by the saddle and the saddle followed by the first slide
back.

## Main results

* `FoamCat.IsLift.isStageMove_comp_of_isIso`: two maps of one window, one of them invertible.
* `FoamCat.exists_isMoveSequence_forward`, `FoamCat.exists_isMoveSequence_backward`: chains of
  local moves through given towers.
* `FoamCat.TangleMarking.SoloMoves.exists_slideWindow`,
  `FoamCat.TangleMarking.SoloMoves.exists_markWindows`: a slide and the saddles at the mark in
  windows of three stages.
* `FoamCat.TangleMarking.SoloMoves.slide_inv_move`,
  `FoamCat.TangleMarking.SoloMoves.slide_up_move`,
  `FoamCat.TangleMarking.SoloMoves.down_slide_move`: the steps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n b : ℕ}

section Chains

variable {A₀ A B A' B' : List TowerStage} {hA : towerAfter n A = b} {hB : towerAfter n B = b}

/-- A local move out of an equal tower. -/
theorem IsStageMove.eqToHom_comp {pos : ℕ} {g : towerObj k n A hA ⟶ towerObj k n B hB}
    (h : IsStageMove pos A B hA hB g) (eA : A' = A) (hA' : towerAfter n A' = b) :
    IsStageMove pos A' B hA' hB (eqToHom (towerObj_congr eA hA' hA) ≫ g) := by
  subst eA
  simpa using h

/-- A local move into an equal tower. -/
theorem IsStageMove.comp_eqToHom {pos : ℕ} {g : towerObj k n A hA ⟶ towerObj k n B hB}
    (h : IsStageMove pos A B hA hB g) (eB : B = B') (hB' : towerAfter n B' = b) :
    IsStageMove pos A B' hA hB' (g ≫ eqToHom (towerObj_congr eB hB hB')) := by
  subst eB
  simpa using h

variable {pos : ℕ → ℕ} {S : ℕ → List TowerStage} (hS : ∀ p, towerAfter n (S p) = b)
  {h₀ : towerAfter n A₀ = b}

/-- A local move after a movie. -/
theorem IsMoveSequence.snoc_conj {t : ℕ} {Φ : towerObj k n A₀ h₀ ⟶ towerObj k n A hA}
    {g : towerObj k n A hA ⟶ towerObj k n B hB} (e₀ : S 0 = A₀) (eA : S t = A)
    (eB : S (t + 1) = B)
    (h : IsMoveSequence pos S t (hS 0) (hS t) (eqToHom (towerObj_congr e₀ (hS 0) h₀) ≫ Φ ≫
      eqToHom (towerObj_congr eA.symm hA (hS t))))
    (hg : IsStageMove (pos t) A B hA hB g) :
    IsMoveSequence pos S (t + 1) (hS 0) (hS (t + 1)) (eqToHom (towerObj_congr e₀ (hS 0) h₀) ≫
      (Φ ≫ g) ≫ eqToHom (towerObj_congr eB.symm hB (hS (t + 1)))) := by
  subst e₀ eA eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact ⟨hS t, Φ, g, h, hg, rfl⟩

/-- One local move is a movie. -/
theorem IsStageMove.isMoveSequence {g : towerObj k n A₀ h₀ ⟶ towerObj k n B hB}
    (hg : IsStageMove (pos 0) A₀ B h₀ hB g) (e₀ : S 0 = A₀) (eB : S 1 = B) :
    IsMoveSequence pos S 1 (hS 0) (hS 1) (eqToHom (towerObj_congr e₀ (hS 0) h₀) ≫ g ≫
      eqToHom (towerObj_congr eB.symm hB (hS 1))) := by
  subst e₀ eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ⟨hS 0, 𝟙 _, g, rfl, hg, (Category.id_comp g).symm⟩

variable {X : ℕ → List TowerStage} {hX : ∀ q, towerAfter n (X q) = b}
  {f : ∀ q, towerObj k n (X q) (hX q) ⟶ towerObj k n (X (q + 1)) (hX (q + 1))} {N L : ℕ}
  (e₀ : S 0 = A₀) (hL : L = N + 2) (eB : S L = B)

include hS e₀ hL eB

/-- **Forwards through given towers**: a first move, the moves of a sequence and a last move are
a movie. -/
theorem exists_isMoveSequence_forward {g : towerObj k n A₀ h₀ ⟶ towerObj k n (X 0) (hX 0)}
    {g' : towerObj k n (X N) (hX N) ⟶ towerObj k n B hB} (eX : ∀ q ≤ N, S (q + 1) = X q)
    (hg : IsStageMove (pos 0) A₀ (X 0) h₀ (hX 0) g)
    (hf : ∀ q < N, IsStageMove (pos (q + 1)) (X q) (X (q + 1)) (hX q) (hX (q + 1)) (f q))
    (hg' : IsStageMove (pos (N + 1)) (X N) B (hX N) hB g')
    {F : towerObj k n A₀ h₀ ⟶ towerObj k n B hB}
    (hF : F = g ≫ seqComp (X := fun q => towerObj k n (X q) (hX q)) f N ≫ g') :
    ∃ (h₁ : towerAfter n (S 0) = b) (h₂ : towerAfter n (S L) = b)
      (F' : towerObj k n (S 0) h₁ ⟶ towerObj k n (S L) h₂)
      (c₀ : towerObj k n A₀ h₀ = towerObj k n (S 0) h₁)
      (cL : towerObj k n (S L) h₂ = towerObj k n B hB),
      IsMoveSequence pos S L h₁ h₂ F' ∧ F = eqToHom c₀ ≫ F' ≫ eqToHom cL := by
  have h : ∀ q, (hq : q ≤ N) → IsMoveSequence pos S (q + 1) (hS 0) (hS (q + 1))
      (eqToHom (towerObj_congr e₀ (hS 0) h₀) ≫
        (g ≫ seqComp (X := fun q => towerObj k n (X q) (hX q)) f q) ≫
          eqToHom (towerObj_congr (eX q hq).symm (hX q) (hS (q + 1)))) := by
    intro q
    induction q with
    | zero =>
      intro hq
      simpa [seqComp] using hg.isMoveSequence hS e₀ (eX 0 hq)
    | succ q ih =>
      intro hq
      simpa [seqComp] using IsMoveSequence.snoc_conj hS e₀ (eX q (by omega)) (eX (q + 1) hq)
        (ih (by omega)) (hf q hq)
  subst hL
  refine ⟨hS 0, hS (N + 2), _, towerObj_congr e₀.symm _ _, towerObj_congr eB _ _,
    IsMoveSequence.snoc_conj hS e₀ (eX N le_rfl) eB (h N le_rfl) hg', ?_⟩
  simp [hF]

/-- **Backwards through given towers**: a first move, the moves back along a sequence and a last
move are a movie. -/
theorem exists_isMoveSequence_backward {g : towerObj k n A₀ h₀ ⟶ towerObj k n (X N) (hX N)}
    {g' : towerObj k n (X 0) (hX 0) ⟶ towerObj k n B hB}
    {f' : ∀ q, towerObj k n (X (q + 1)) (hX (q + 1)) ⟶ towerObj k n (X q) (hX q)}
    {back : towerObj k n (X N) (hX N) ⟶ towerObj k n (X 0) (hX 0)}
    (hff : ∀ q < N, f q ≫ f' q = 𝟙 _)
    (hback : back ≫ seqComp (X := fun q => towerObj k n (X q) (hX q)) f N = 𝟙 _)
    (eX : ∀ j q, q + j = N → S (j + 1) = X q)
    (hg : IsStageMove (pos 0) A₀ (X N) h₀ (hX N) g)
    (hf : ∀ j q, q + (j + 1) = N →
      IsStageMove (pos (j + 1)) (X (q + 1)) (X q) (hX (q + 1)) (hX q) (f' q))
    (hg' : IsStageMove (pos (N + 1)) (X 0) B (hX 0) hB g')
    {F : towerObj k n A₀ h₀ ⟶ towerObj k n B hB} (hF : F = g ≫ back ≫ g') :
    ∃ (h₁ : towerAfter n (S 0) = b) (h₂ : towerAfter n (S L) = b)
      (F' : towerObj k n (S 0) h₁ ⟶ towerObj k n (S L) h₂)
      (c₀ : towerObj k n A₀ h₀ = towerObj k n (S 0) h₁)
      (cL : towerObj k n (S L) h₂ = towerObj k n B hB),
      IsMoveSequence pos S L h₁ h₂ F' ∧ F = eqToHom c₀ ≫ F' ≫ eqToHom cL := by
  have h : ∀ j q, (hq : q + j = N) → IsMoveSequence pos S (j + 1) (hS 0) (hS (j + 1))
      (eqToHom (towerObj_congr e₀ (hS 0) h₀) ≫
        (g ≫ back ≫ seqComp (X := fun q => towerObj k n (X q) (hX q)) f q) ≫
          eqToHom (towerObj_congr (eX j q hq).symm (hX q) (hS (j + 1)))) := by
    intro j
    induction j with
    | zero =>
      intro q hq
      obtain rfl : q = N := hq
      simpa [hback] using hg.isMoveSequence hS e₀ (eX 0 q rfl)
    | succ j ih =>
      intro q hq
      simpa [seqComp, hff q (by omega)] using IsMoveSequence.snoc_conj hS e₀
        (eX j (q + 1) (by omega)) (eX (j + 1) q hq) (ih (q + 1) (by omega)) (hf j q hq)
  subst hL
  refine ⟨hS 0, hS (N + 2), _, towerObj_congr e₀.symm _ _, towerObj_congr eB _ _,
    IsMoveSequence.snoc_conj hS e₀ (eX N 0 (Nat.zero_add N)) eB
      (h N 0 (Nat.zero_add N)) hg', ?_⟩
  simp [hF, seqComp]

end Chains

section Windows

variable {m m' c c' pos : ℕ} {B B₁ B₁' B' : List TowerStage} {hB : towerAfter m B = c}
  {hB₁ : towerAfter m B₁ = c} {hB₁' : towerAfter m' B₁' = c'} {hB' : towerAfter m' B' = c'}
  {S S₁ S' : List TowerStage} {hS : towerAfter n S = b} {hS₁ : towerAfter n S₁ = b}
  {hS' : towerAfter n S' = b}
  {g : towerArrow k m B hB ⟶ towerArrow k m B₁ hB₁}
  {g' : towerArrow k m' B₁' hB₁' ⟶ towerArrow k m' B' hB'}
  {f : towerArrow k n S hS ⟶ towerArrow k n S₁ hS₁}
  {f' : towerArrow k n S₁ hS₁ ⟶ towerArrow k n S' hS'}

/-- The lift of a map of three stages that is not zero is a local move. -/
theorem IsLift.isStageMove_of_length (h : IsLift pos g f) (hl : B.length = 3)
    (hl₁ : B₁.length = 3) (hg : g ≠ 0) : IsStageMove pos S S₁ hS hS₁ f := by
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hl
  obtain ⟨x', y', z', rfl⟩ := List.length_eq_three.1 hl₁
  exact h.isStageMove hg

/-- **Two maps of one window of three stages**, one of them invertible and neither zero, make one
local move. -/
theorem IsLift.isStageMove_comp_of_isIso (h : IsLift pos g f) (h' : IsLift pos g' f')
    (hl : B.length = 3) (hl₁ : B₁.length = 3) (hl₁' : B₁'.length = 3) (hl' : B'.length = 3)
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hiso : IsIso g ∨ IsIso g') :
    IsStageMove pos S S' hS hS' (f ≫ f') := by
  obtain ⟨pre, post, hpre, hpost, eS, eS₁, hlp, -⟩ := id h
  obtain ⟨pre', post', hpre', hpost', eS₁', eS', hlp', -⟩ := id h'
  obtain ⟨rfl, e⟩ := List.append_inj (eS₁.symm.trans eS₁') (hlp.trans hlp'.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e (hl₁.trans hl₁'.symm)
  obtain rfl : m = m' := hpre.symm.trans hpre'
  obtain rfl : c = c' := hB₁.symm.trans hB₁'
  refine (h.comp h').isStageMove_of_length hl hl' fun e0 => ?_
  rcases hiso with i | i
  · exact hg' (by simpa using e0)
  · exact hg (by simpa using e0)

/-- A lift into an equal tower. -/
theorem IsLift.comp_eqToHom (h : IsLift pos g f) {S₂ : List TowerStage} (e : S₁ = S₂)
    (hS₂ : towerAfter n S₂ = b) :
    IsLift pos g (f ≫ eqToHom (towerArrow_congr e hS₁ hS₂)) := by
  subst e
  simpa using h

/-- A lift out of an equal tower. -/
theorem IsLift.eqToHom_comp (h : IsLift pos g f) {S₀ : List TowerStage} (e : S₀ = S)
    (hS₀ : towerAfter n S₀ = b) :
    IsLift pos g (eqToHom (towerArrow_congr e hS₀ hS) ≫ f) := by
  subst e
  simpa using h

/-- The inverse of a lift of an isomorphism is the lift of the inverse. -/
theorem IsLift.inv (h : IsLift pos g f) [IsIso g] [IsIso f] : IsLift pos (inv g) (inv f) := by
  obtain ⟨pre, post, hpre, hpost, eS, eS₁, hlp, -⟩ := id h
  obtain ⟨X, hX⟩ := exists_isLift (hS := hS₁) (hS' := hS) (CategoryTheory.inv g) eS₁ eS hpre hpost
  rw [hlp] at hX
  obtain rfl : X = CategoryTheory.inv f := by
    refine IsIso.eq_inv_of_hom_inv_id ?_
    have h₁ := h.comp hX
    rw [IsIso.hom_inv_id] at h₁
    exact h₁.eq (hlp ▸ IsLift.id_lift eS hpre hpost)
  exact hX

end Windows

namespace TangleMarking

open PlanarPiece

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a : ℕ} {ha : a ≤ m i}
  (S : M.SoloMoves k m i a ha) {q : ℕ} (τ : Fin r → ℤ)

/-- **A slide of a turn alone** is the lift of an isomorphism of three stages, not zero. -/
theorem SoloMoves.exists_slideWindow (hq : q + 1 < (M.path i).length) :
    ∃ (m' c : ℕ) (B B' : List TowerStage) (hB : towerAfter m' B = c) (hB' : towerAfter m' B' = c)
      (G : towerArrow k m' B hB ⟶ towerArrow k m' B' hB'), B.length = 3 ∧ B'.length = 3 ∧
      IsIso G ∧ G ≠ 0 ∧ IsLift (2 * M.stepLevel i (q + 1)) G (S.run.slide q τ) := by
  have hP := M.isTurnOn_soloPairs (m := m) (i := i) ha ha (q + 1)
  obtain ⟨σ, hch, w, hw, hcirc⟩ := M.isTurnStepData_left (i := i) (β := absentTurn i m) ha ha
    (M.isTurnOn_absentTurn i m) (fun _ => ⟨ha, ha⟩) hq fun h => absurd h q.succ_ne_zero
  rw [if_neg q.succ_ne_zero] at hcirc
  have hc := hch (M.levelShift fun j => -τ j) (M.levelShift fun j => -τ j) fun _ _ _ => rfl
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hc.segment
  have hword : ∀ {N : ℕ} {x x' y : List PlanarPiece}, WordMove N x' y → CirclesIn N x y 0 →
      WordMove N x x' := by
    intro N x x' y h₁ h₂
    cases h₂
    exact h₁.symm
  have hfree := M.isCapsCups_step (i := i) hP.1 hP.2 hq hl fun t ht => by
    rcases ht with rfl | rfl
    · exact Or.inl ⟨rfl, min_eq_left hq.le⟩
    · exact Or.inr (Or.inl rfl)
  have hF : IsStageMove (2 * ((M.path i)[q + 1]).1) _ _ _ _ (S.run.slide q τ) :=
    M.stepLevel_eq hq ▸ S.isRun.slide_move q τ hq
  obtain ⟨pre, post, -, -, -, -, hb, hb'⟩ := hc.exists_window rfl hl
  obtain ⟨G, hG, hlift⟩ := hF.exists_configLift hc rfl hl rfl hb hb'
  obtain ⟨iso⟩ := nonempty_iso_slideBlock T.isPath hc hl (k := k) rfl hb hb' (hword hw hcirc) rfl
  have hiso := (hasFreeHom_slide T.isPath hc hl rfl hb hb' (hword hw hcirc) rfl
    hfree).1.isIso_of_ne_zero iso hG
  exact ⟨_, _, _, _, hb, hb', G, rfl, rfl, hiso, hG, by rw [M.stepLevel_eq hq]; exact hlift⟩

/-- **A slide back is a local move.** -/
theorem SoloMoves.slide_inv_move (hq : q + 1 < (M.path i).length) [IsIso (S.run.slide q τ)] :
    IsStageMove (2 * M.stepLevel i (q + 1)) _ _
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 2)).1
        (M.isTurnOn_soloPairs ha ha (q + 2)).2 τ)
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 1)).1
        (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ)
      (CategoryTheory.inv (S.run.slide q τ) :
        M.turnObj k (M.isTurnOn_soloPairs ha ha (q + 2)).1
            (M.isTurnOn_soloPairs ha ha (q + 2)).2 τ ⟶
          M.turnObj k (M.isTurnOn_soloPairs ha ha (q + 1)).1
            (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ) := by
  have := S.isRun.isIso_slide q τ hq
  obtain ⟨m', c, B, B', hB, hB', G, l, l', hiso, hG, hlift⟩ := S.exists_slideWindow τ hq
  refine hlift.inv.isStageMove_of_length l' l fun e => hG ?_
  rw [← Category.comp_id G, ← IsIso.inv_hom_id G, e, Limits.zero_comp, Limits.comp_zero]

/-- The configurations of a turn all the way round and of two parallels more, on the colours of
the latter. -/
theorem exists_fullTowers {α β : Turn r} (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
    (hL : α.reach = (M.path α.comp).length) (hβ0 : β.reach = 0) :
    IsConfig u T.layers (cableBase (addTwo m α.comp))
        (segmentBase T.layers (addTwo m α.comp)) (M.turnWords α β) ∧
      IsConfig u T.layers (cableBase (addTwo m α.comp))
        (segmentBase T.layers (addTwo m α.comp)) (fun _ => []) ∧
      ∀ τ : Fin r → ℤ, M.turnTower α β m τ = stateTower T.layers (cableBase (addTwo m α.comp))
          (segmentBase T.layers (addTwo m α.comp))
          (configPieces u T.layers (cableBase (addTwo m α.comp))
            (segmentBase T.layers (addTwo m α.comp)) (M.turnWords α β))
          (M.levelShift fun c => -τ c) ∧
        M.colourTower τ (addTwo m α.comp) = stateTower T.layers (cableBase (addTwo m α.comp))
          (segmentBase T.layers (addTwo m α.comp))
          (configPieces u T.layers (cableBase (addTwo m α.comp))
            (segmentBase T.layers (addTwo m α.comp)) fun _ => [])
          (M.levelShift fun c => -τ c) := by
  have hs := isTurnStep_addTwo m α.comp
  have hν := M.turnMultiplicity_full hL hβ0 hs
  have h := M.isConfig_turns hα hβ
  obtain ⟨-, h'⟩ := M.colourTower_eq_full hL hβ0 hs (fun _ => 0)
  rw [hν] at h h'
  refine ⟨isConfig_base h, isConfig_base h', fun τ => ⟨?_, ?_⟩⟩
  · rw [turnTower, hν]
    exact stateTower_configPieces_congr T.isPath rfl (odd_cableBase_update α.comp)
  · rw [(M.colourTower_eq_full hL hβ0 hs τ).1, hν]
    exact stateTower_configPieces_congr T.isPath rfl (odd_cableBase_update α.comp)

/-- The words through the last layer of the way of a turn all the way round close no circle,
with the turnback at the mark and without. -/
theorem isCapsCups_lastLayer {α β : Turn r} (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
    (hL : α.reach = (M.path α.comp).length) (hβ0 : β.reach = 0) {j : ℕ} {l : TangleLayer r}
    (hl : T.layers[j]? = some l) {W : ℕ × ℕ → List PlanarPiece}
    (hW : W = M.turnWords α β ∨ W = fun _ => []) :
    ∀ p ∈ layerThrough l
      (configPieces u T.layers (cableBase (addTwo m α.comp))
        (segmentBase T.layers (addTwo m α.comp)) W j)
      (configPieces u T.layers (cableBase (addTwo m α.comp))
        (segmentBase T.layers (addTwo m α.comp)) W (j + 1)), IsCapsCups p.1 p.2 := by
  have hs := isTurnStep_addTwo m α.comp
  have h2 := M.one_lt_length_path α.comp
  rcases hW with rfl | rfl
  · have h := M.isCapsCups_layerThrough hα hβ hl fun t ht h1 => by
      rcases ht with rfl | rfl <;> omega
    have hj := (List.getElem?_eq_some_iff.1 hl).1
    simp only [configPieces] at h ⊢
    rw [M.turnMultiplicity_full hL hβ0 hs] at h
    obtain ⟨e₁, e₂⟩ := sideMultiplicities_base (T := T) (m := m) (m' := addTwo m α.comp)
      (segmentBase T.layers (addTwo m α.comp)) hj.le
    obtain ⟨e₃, e₄⟩ := sideMultiplicities_base (T := T) (m := m) (m' := addTwo m α.comp)
      (segmentBase T.layers (addTwo m α.comp)) (show j + 1 ≤ T.layers.length from hj)
    rwa [e₁, e₂, e₃, e₄] at h
  · let α₀ : Turn r := ⟨α.comp, 0, 0, 0⟩
    have h₀ : M.IsTurnOn (addTwo m α.comp) α₀ := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have h := M.isCapsCups_layerThrough h₀ h₀ hl fun t ht h1 => by
      rcases ht with rfl | rfl <;> simp [α₀] at h1
    have eν : M.turnMultiplicity (addTwo m α.comp) α₀ α₀ =
        segmentBase T.layers (addTwo m α.comp) := by
      funext s
      simp [turnMultiplicity, turnExtra, α₀]
    have eW : M.turnWords α₀ α₀ = fun _ => [] := by
      funext Q
      simp [turnWords, turnCap, turnCup, α₀]
    rwa [eν, eW] at h

/-- The shift of a component one more is the shift of its level one less. -/
theorem levelShift_add_single (j : ℕ) :
    M.levelShift (fun c => -τ c) j = M.levelShift (fun c => -(τ + Pi.single i 1 : Fin r → ℤ) c) j +
      if (M.point i).1 = j then 1 else 0 := by
  conv_lhs => rw [show τ = τ + Pi.single i 1 - Pi.single i 1 from (add_sub_cancel_right _ _).symm]
  exact M.levelShift_sub_single _ j

/-- **The saddles at the mark** in the window of the last layer of the way: maps of three stages
that are not zero. -/
theorem SoloMoves.exists_markWindows (hq : q + 2 = (M.path i).length) :
    (∃ (m' c : ℕ) (B B' : List TowerStage) (hB : towerAfter m' B = c)
      (hB' : towerAfter m' B' = c) (G : towerArrow k m' B hB ⟶ towerArrow k m' B' hB'),
      B.length = 3 ∧ B'.length = 3 ∧ G ≠ 0 ∧ IsLift (2 * M.stepLevel i (q + 1)) G (S.up τ)) ∧
    ∃ (m' c : ℕ) (B B' : List TowerStage) (hB : towerAfter m' B = c)
      (hB' : towerAfter m' B' = c) (G : towerArrow k m' B hB ⟶ towerArrow k m' B' hB'),
      B.length = 3 ∧ B'.length = 3 ∧ G ≠ 0 ∧ IsLift (2 * M.stepLevel i (q + 1)) G (S.down τ) := by
  have hn : q + 1 < (M.path i).length := by omega
  have hα := (M.isTurnOn_soloPairs (m := m) (i := i) ha ha (M.lastStep i)).1
  have hβ := (M.isTurnOn_soloPairs (m := m) (i := i) ha ha (M.lastStep i)).2
  have hL : (M.soloPairs m i a a (M.lastStep i)).1.reach = (M.path i).length := by
    simp [leftPairs, runTurn, M.lastStep_eq i]
  obtain ⟨h, h', heq⟩ := exists_fullTowers (M := M) hα hβ hL rfl
  obtain ⟨l, hl⟩ : ∃ l, T.layers[((M.path i)[q + 1]).1]? = some l :=
    ⟨_, List.getElem?_eq_getElem (M.path_layer i hn).1⟩
  have hlev := (M.path_layer i hn).2 (Or.inr (by omega))
  rw [M.stepLevel_eq hn]
  have hfree := fun {W} => isCapsCups_lastLayer (M := M) (W := W) hα hβ hL rfl hl
  have hW : ∀ Q : ℕ × ℕ, Q.1 ≠ (M.point i).1 →
      M.turnWords (M.soloPairs m i a a (M.lastStep i)).1 (M.soloPairs m i a a (M.lastStep i)).2 Q =
        [] :=
    fun Q hQ => M.turnWords_full_off hL rfl fun e => hQ (congrArg Prod.fst e)
  constructor
  · have key : ∀ {X Y : List TowerStage} {hX : towerAfter u.length X = v.length}
        {hY : towerAfter u.length Y = v.length}
        {F : towerArrow k u.length X hX ⟶ towerArrow k u.length Y hY},
        IsTopMove (2 * (M.point i).1) F →
        X = stateTower T.layers (cableBase (addTwo m i)) (segmentBase T.layers (addTwo m i))
          (configPieces u T.layers (cableBase (addTwo m i)) (segmentBase T.layers (addTwo m i))
            (M.turnWords (M.soloPairs m i a a (M.lastStep i)).1
              (M.soloPairs m i a a (M.lastStep i)).2)) (M.levelShift fun c => -τ c) →
        Y = stateTower T.layers (cableBase (addTwo m i)) (segmentBase T.layers (addTwo m i))
          (configPieces u T.layers (cableBase (addTwo m i)) (segmentBase T.layers (addTwo m i))
            fun _ => []) (M.levelShift fun c => -(τ - Pi.single i 1 : Fin r → ℤ) c) →
        ∃ (m' c : ℕ) (B B' : List TowerStage) (hB : towerAfter m' B = c)
          (hB' : towerAfter m' B' = c) (G : towerArrow k m' B hB ⟶ towerArrow k m' B' hB'),
          B.length = 3 ∧ B'.length = 3 ∧ G ≠ 0 ∧ IsLift (2 * ((M.path i)[q + 1]).1) G F := by
      rintro _ _ _ _ F hF rfl rfl
      obtain ⟨d, hb, hb', Γ, hΓ, hlift⟩ := hF.exists_layerWindow h hl h' hlev hW (fun _ _ => rfl)
        (hfree (Or.inl rfl)) (hfree (Or.inr rfl))
        (fun j hj => by rw [M.levelShift_sub_single, if_neg (Ne.symm hj), add_zero])
        (by rw [M.levelShift_sub_single, if_pos rfl]; omega)
      exact ⟨_, _, _, _, hb, hb', Γ, rfl, rfl, hΓ, hlift⟩
    exact key (S.isTopMove_up τ) (heq τ).1 (heq _).2
  · have key : ∀ {X Y : List TowerStage} {hX : towerAfter u.length X = v.length}
        {hY : towerAfter u.length Y = v.length}
        {F : towerArrow k u.length X hX ⟶ towerArrow k u.length Y hY},
        IsTopMove (2 * (M.point i).1) F →
        X = stateTower T.layers (cableBase (addTwo m i)) (segmentBase T.layers (addTwo m i))
          (configPieces u T.layers (cableBase (addTwo m i)) (segmentBase T.layers (addTwo m i))
            fun _ => []) (M.levelShift fun c => -(τ + Pi.single i 1 : Fin r → ℤ) c) →
        Y = stateTower T.layers (cableBase (addTwo m i)) (segmentBase T.layers (addTwo m i))
          (configPieces u T.layers (cableBase (addTwo m i)) (segmentBase T.layers (addTwo m i))
            (M.turnWords (M.soloPairs m i a a (M.lastStep i)).1
              (M.soloPairs m i a a (M.lastStep i)).2)) (M.levelShift fun c => -τ c) →
        ∃ (m' c : ℕ) (B B' : List TowerStage) (hB : towerAfter m' B = c)
          (hB' : towerAfter m' B' = c) (G : towerArrow k m' B hB ⟶ towerArrow k m' B' hB'),
          B.length = 3 ∧ B'.length = 3 ∧ G ≠ 0 ∧ IsLift (2 * ((M.path i)[q + 1]).1) G F := by
      rintro _ _ _ _ F hF rfl rfl
      obtain ⟨d, hb, hb', Γ, hΓ, hlift⟩ := hF.exists_layerWindow h' hl h hlev (fun _ _ => rfl) hW
        (hfree (Or.inr rfl)) (hfree (Or.inl rfl))
        (fun j hj => by rw [levelShift_add_single (i := i) τ j, if_neg (Ne.symm hj), add_zero])
        (by rw [levelShift_add_single (i := i) τ _, if_pos rfl]; omega)
      exact ⟨_, _, _, _, hb, hb', Γ, rfl, rfl, hΓ, hlift⟩
    exact key (S.isTopMove_down τ) (heq _).2 (heq τ).1

/-- The last step of the way is that of a turn all the way round. -/
theorem fullTower_eq_last (hq : q + 2 = (M.path i).length) :
    M.turnTower (M.soloPairs m i a a (q + 2)).1 (M.soloPairs m i a a (q + 2)).2 m τ =
      M.turnTower (M.soloPairs m i a a (M.lastStep i)).1
        (M.soloPairs m i a a (M.lastStep i)).2 m τ := by
  rw [hq, M.lastStep_eq i]

/-- **The last slide and the saddle** are one local move. -/
theorem SoloMoves.slide_up_move (hq : q + 2 = (M.path i).length) :
    IsStageMove (2 * M.stepLevel i (q + 1)) _ _
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 1)).1
        (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ)
      (M.towerAfter_colourTower _ _)
      (S.run.slide q τ ≫ (eqToHom (towerArrow_congr (fullTower_eq_last τ hq) _ _) :
        M.turnObj k _ _ τ ⟶ M.fullObj k ha τ) ≫ S.up τ) := by
  obtain ⟨m', c, B, B', hB, hB', G, l, l', hiso, hG, hlift⟩ :=
    S.exists_slideWindow (q := q) τ (by omega)
  obtain ⟨⟨m₁, c₁, B₁, B₁', hB₁, hB₁', Γ, l₁, l₁', hΓ, hlift'⟩, -⟩ := S.exists_markWindows τ hq
  exact hlift.isStageMove_comp_of_isIso (hlift'.eqToHom_comp (fullTower_eq_last τ hq) _) l l' l₁
    l₁' hG hΓ (Or.inl hiso)

/-- **The saddle and the first slide back** are one local move. -/
theorem SoloMoves.down_slide_move (hq : q + 2 = (M.path i).length)
    [IsIso (S.run.slide q τ)] :
    IsStageMove (2 * M.stepLevel i (q + 1)) _ _ (M.towerAfter_colourTower _ _)
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 1)).1
        (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ)
      ((S.down τ ≫ (eqToHom (towerArrow_congr (fullTower_eq_last τ hq).symm _ _) :
        M.fullObj k ha τ ⟶ M.turnObj k _ _ τ)) ≫ CategoryTheory.inv (S.run.slide q τ) :
        M.colourArrow k (τ + Pi.single i 1) (addTwo m i) ⟶
          M.turnObj k (M.isTurnOn_soloPairs ha ha (q + 1)).1
            (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ) := by
  obtain ⟨m', c, B, B', hB, hB', G, l, l', hiso, hG, hlift⟩ :=
    S.exists_slideWindow (q := q) τ (by omega)
  obtain ⟨-, m₁, c₁, B₁, B₁', hB₁, hB₁', Γ, l₁, l₁', hΓ, hlift'⟩ := S.exists_markWindows τ hq
  refine IsLift.isStageMove_comp_of_isIso
    (hlift'.comp_eqToHom (fullTower_eq_last τ hq).symm _)
    hlift.inv l₁ l₁' l' l hΓ (fun e => hG ?_) (Or.inr inferInstance)
  rw [← Category.comp_id G, ← IsIso.inv_hom_id G, e, Limits.zero_comp, Limits.comp_zero]

end TangleMarking

end FoamCat

end

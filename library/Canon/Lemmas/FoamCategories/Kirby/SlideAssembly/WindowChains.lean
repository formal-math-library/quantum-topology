/-
Isomorphisms of windows carried along moves.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.PassWindows
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie

/-!
# Windows along moves

Maps of windows with retractions compose and extend to longer windows.  A move on one of two
towers that differ at a window, followed or preceded by the change of that window, is a move on
the other tower: it commutes with the change if it is away from the window, and joins with it to
a move of the longer window otherwise.

## Main definitions

* `FoamCat.IsWindowRetract`: lifts of a map of windows and of a retraction of it.
* `FoamCat.IsWindowIso`: lifts of isomorphisms of windows.

## Main results

* `FoamCat.IsWindowRetract.widen`: longer windows.
* `FoamCat.IsWindowRetract.isStageMove_of_source`: local moves.
* `FoamCat.exists_windowConjugate`: isomorphisms of windows carried back along changes.
* `FoamCat.exists_windowStep`: moves on two towers that differ at a window.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n b pos p l l' l'' : ℕ} {S S' S'' R R' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {hS'' : towerAfter n S'' = b}
  {hR : towerAfter n R = b} {hR' : towerAfter n R' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {f' : towerArrow k n S' hS' ⟶ towerArrow k n S hS}

/-- The lifts at `pos` of a map of windows of `l` and `l'` stages and of a retraction of it. -/
def IsWindowRetract (pos l l' : ℕ) (f : towerArrow k n S hS ⟶ towerArrow k n S' hS')
    (f' : towerArrow k n S' hS' ⟶ towerArrow k n S hS) : Prop :=
  ∃ (m c : ℕ) (B B' : List TowerStage) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (G : towerArrow k m B hB ⟶ towerArrow k m B' hB')
    (G' : towerArrow k m B' hB' ⟶ towerArrow k m B hB),
    B.length = l ∧ B'.length = l' ∧ G ≫ G' = 𝟙 _ ∧ IsLift pos G f ∧ IsLift pos G' f'

/-- `f` is the lift at `pos` of an isomorphism of windows of `l` and `l'` stages. -/
def IsWindowIso (pos l l' : ℕ) (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (m c : ℕ) (B B' : List TowerStage) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (G : towerArrow k m B hB ⟶ towerArrow k m B' hB'),
    B.length = l ∧ B'.length = l' ∧ IsIso G ∧ IsLift pos G f

/-- A longer cut around a cut. -/
theorem exists_longerCut {pre B post : List TowerStage} (eS : S = pre ++ (B ++ post)) {lo L : ℕ}
    (h₁ : lo ≤ pre.length) (h₂ : pre.length + B.length ≤ lo + L) (h₃ : lo + L ≤ S.length) :
    ∃ A P U R, pre = A ++ P ∧ post = U ++ R ∧ A.length = lo ∧
      P.length + B.length + U.length = L := by
  have hlen := congrArg List.length eS
  simp only [List.length_append] at hlen
  exact ⟨pre.take lo, pre.drop lo, post.take (lo + L - (pre.length + B.length)),
    post.drop (lo + L - (pre.length + B.length)), (List.take_append_drop _ _).symm,
    (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩

namespace IsWindowRetract

/-- **They compose.** -/
theorem comp {g : towerArrow k n S' hS' ⟶ towerArrow k n S'' hS''}
    {g' : towerArrow k n S'' hS'' ⟶ towerArrow k n S' hS'} (h : IsWindowRetract pos l l' f f')
    (h' : IsWindowRetract pos l' l'' g g') :
    IsWindowRetract pos l l'' (f ≫ g) (g' ≫ f') := by
  obtain ⟨m, c, B, B', hB, hB', G, G', hl, hl', e, hG, hG'⟩ := h
  obtain ⟨m₁, c₁, C, C', hC, hC', H, H', hk, hk', e', hH, hH'⟩ := h'
  obtain ⟨pre, post, hpre, -, -, eS', hlp, -⟩ := id hG
  obtain ⟨pre₁, post₁, hpre₁, -, eS₁, -, hlp₁, -⟩ := id hH
  obtain ⟨rfl, e₁⟩ := List.append_inj (eS'.symm.trans eS₁) (hlp.trans hlp₁.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (hl'.trans hk.symm)
  obtain rfl : m = m₁ := hpre.symm.trans hpre₁
  obtain rfl : c = c₁ := hB'.symm.trans hC
  refine ⟨m, c, B, C', hB, hC', G ≫ H, H' ≫ G', hl, hk', ?_, hG.comp hH, hH'.comp hG'⟩
  rw [Category.assoc, reassoc_of% e', e]

/-- **A longer window.** -/
theorem widen (h : IsWindowRetract pos l l' f f') {lo L L' : ℕ} (h₁ : lo ≤ pos)
    (h₂ : pos + l ≤ lo + L) (h₃ : lo + L ≤ S.length) (hL : L' + l = L + l') :
    IsWindowRetract lo L L' f f' := by
  obtain ⟨m, c, B, B', hB, hB', G, G', hlB, hlB', e, hG, hG'⟩ := h
  obtain ⟨pre, post, hpre, hpost, eS, eS', hlp, -⟩ := id hG
  obtain ⟨A, P, U, R, rfl, rfl, hA, hU⟩ :=
    exists_longerCut eS (lo := lo) (L := L) (by omega) (by omega) h₃
  simp only [List.length_append, hA] at hlp
  obtain ⟨a, hAn⟩ : ∃ a, towerAfter n A = a := ⟨_, rfl⟩
  obtain ⟨d, hUd⟩ : ∃ d, towerAfter c U = d := ⟨_, rfl⟩
  have hP : towerAfter a P = m := by rwa [towerAfter_append, hAn] at hpre
  have u₁ := hG.to_extendAbove (U := U) (pre := A ++ P) (post := R) hUd (by rw [eS]; simp)
    (by simp [hA, hlp])
  have u₂ := hG'.to_extendAbove (U := U) (pre := A ++ P) (post := R) hUd (by rw [eS']; simp)
    (by simp [hA, hlp])
  rw [← hlp] at u₁ u₂
  have v₁ := u₁.to_extendBelow (P := P) (pre := A) (post := R) hP (by rw [eS]; simp) hA rfl hAn
  have v₂ := u₂.to_extendBelow (P := P) (pre := A) (post := R) hP (by rw [eS']; simp) hA rfl hAn
  exact ⟨a, d, P ++ (B ++ U), P ++ (B' ++ U), _, _, _, _, by simp; omega, by simp; omega,
    by rw [extendBelow_comp, extendAbove_comp, e, extendAbove_id, extendBelow_id], v₁, v₂⟩

/-- A local move at the window of the source shows that neither map of the windows vanishes. -/
theorem isStageMove_of_source {Y : List TowerStage} {hY : towerAfter n Y = b}
    (h : IsWindowRetract pos 3 3 f f')
    (hF : (∃ F : towerArrow k n S hS ⟶ towerArrow k n Y hY, IsStageMove pos S Y hS hY F) ∨
      ∃ F : towerArrow k n Y hY ⟶ towerArrow k n S hS, IsStageMove pos Y S hY hS F) :
    IsStageMove pos S S' hS hS' f ∧ IsStageMove pos S' S hS' hS f' := by
  obtain ⟨m, c, B, B', hB, hB', G, G', hlB, hlB', e, hG, hG'⟩ := h
  obtain ⟨pre, post, hpre, hpost, eS, -, hlp, -⟩ := id hG
  have key : ¬ (𝟙 (towerArrow k m B hB) = 0) := by
    intro h0
    rcases hF with ⟨F, hF⟩ | ⟨F, hF⟩ <;>
      obtain ⟨x, y, z, x', y', z', m₁, c₁, hC, hC', g, hg, hlift⟩ := hF.exists_isLift <;>
      obtain ⟨pre₁, post₁, hpre₁, -, eT, eT', hlp₁, -⟩ := id hlift
    · obtain ⟨rfl, e₁⟩ := List.append_inj (eS.symm.trans eT) (hlp.trans hlp₁.symm)
      obtain ⟨rfl, -⟩ := List.append_inj e₁ (hlB.trans rfl)
      obtain rfl : m = m₁ := hpre.symm.trans hpre₁
      obtain rfl : c = c₁ := hB.symm.trans hC
      exact hg (by rw [← Category.id_comp g, h0, Limits.zero_comp])
    · obtain ⟨rfl, e₁⟩ := List.append_inj (eS.symm.trans eT') (hlp.trans hlp₁.symm)
      obtain ⟨rfl, -⟩ := List.append_inj e₁ (hlB.trans rfl)
      obtain rfl : m = m₁ := hpre.symm.trans hpre₁
      obtain rfl : c = c₁ := hB.symm.trans hC'
      exact hg (by rw [← Category.comp_id g, h0, Limits.comp_zero])
  exact ⟨hG.isStageMove_of_length hlB hlB' fun h0 => key (by rw [← e, h0, Limits.zero_comp]),
    hG'.isStageMove_of_length hlB' hlB fun h0 => key (by rw [← e, h0, Limits.comp_zero])⟩

end IsWindowRetract

namespace IsWindowIso

/-- The lift is an isomorphism. -/
theorem isIso (h : IsWindowIso pos l l' f) : IsIso f := by
  obtain ⟨m, c, B, B', hB, hB', G, -, -, hG, hlift⟩ := h
  exact hlift.isIso

/-- The inverse is one. -/
theorem inv [IsIso f] (h : IsWindowIso pos l l' f) :
    IsWindowIso pos l' l (CategoryTheory.inv f) := by
  obtain ⟨m, c, B, B', hB, hB', G, hl, hl', hG, hlift⟩ := h
  exact ⟨m, c, B', B, hB', hB, CategoryTheory.inv G, hl', hl, inferInstance, hlift.inv⟩

/-- With its inverse it is a retraction. -/
theorem retract [IsIso f] (h : IsWindowIso pos l l' f) :
    IsWindowRetract pos l l' f (CategoryTheory.inv f) := by
  obtain ⟨m, c, B, B', hB, hB', G, hl, hl', hG, hlift⟩ := h
  exact ⟨m, c, B, B', hB, hB', G, CategoryTheory.inv G, hl, hl', IsIso.hom_inv_id G, hlift,
    hlift.inv⟩

/-- With its inverse it is a retraction of the inverse. -/
theorem retract_symm [IsIso f] (h : IsWindowIso pos l l' f) :
    IsWindowRetract pos l' l (CategoryTheory.inv f) f := by
  simpa using h.inv.retract

/-- **They compose.** -/
theorem comp {g : towerArrow k n S' hS' ⟶ towerArrow k n S'' hS''}
    (h : IsWindowIso pos l l' f) (h' : IsWindowIso pos l' l'' g) :
    IsWindowIso pos l l'' (f ≫ g) := by
  obtain ⟨m, c, B, B', hB, hB', G, hl, hl', hG, hlift⟩ := h
  obtain ⟨m₁, c₁, C, C', hC, hC', H, hk, hk', hH, hlift'⟩ := h'
  obtain ⟨pre, post, hpre, -, -, eS', hlp, -⟩ := id hlift
  obtain ⟨pre₁, post₁, hpre₁, -, eS₁, -, hlp₁, -⟩ := id hlift'
  obtain ⟨rfl, e₁⟩ := List.append_inj (eS'.symm.trans eS₁) (hlp.trans hlp₁.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (hl'.trans hk.symm)
  obtain rfl : m = m₁ := hpre.symm.trans hpre₁
  obtain rfl : c = c₁ := hB'.symm.trans hC
  exact ⟨m, c, B, C', hB, hC', G ≫ H, hl, hk', inferInstance, hlift.comp hlift'⟩

/-- **A longer window.** -/
theorem widen (h : IsWindowIso pos l l' f) {lo L L' : ℕ} (h₁ : lo ≤ pos)
    (h₂ : pos + l ≤ lo + L) (h₃ : lo + L ≤ S.length) (hL : L' + l = L + l') :
    IsWindowIso lo L L' f := by
  obtain ⟨m, c, B, B', hB, hB', G, hlB, hlB', hiso, hG⟩ := h
  obtain ⟨pre, post, hpre, -, eS, eS', hlp, -⟩ := id hG
  obtain ⟨A, P, U, R, rfl, rfl, hA, hU⟩ :=
    exists_longerCut eS (lo := lo) (L := L) (by omega) (by omega) h₃
  simp only [List.length_append, hA] at hlp
  obtain ⟨a, hAn⟩ : ∃ a, towerAfter n A = a := ⟨_, rfl⟩
  obtain ⟨d, hUd⟩ : ∃ d, towerAfter c U = d := ⟨_, rfl⟩
  have hP : towerAfter a P = m := by rwa [towerAfter_append, hAn] at hpre
  have u := hG.to_extendAbove (U := U) (pre := A ++ P) (post := R) hUd (by rw [eS]; simp)
    (by simp [hA, hlp])
  rw [← hlp] at u
  have v := u.to_extendBelow (P := P) (pre := A) (post := R) hP (by rw [eS]; simp) hA rfl hAn
  refine ⟨a, d, P ++ (B ++ U), P ++ (B' ++ U), _, _, _, by simp; omega, by simp; omega, ?_, v⟩
  simp only [extendBelow, extendAbove]
  infer_instance

/-- Renaming the towers keeps a lift of an isomorphism of windows one. -/
theorem conj_eqToHom (h : IsWindowIso pos l l' f) (e : R = S) (e' : S' = R')
    (hR : towerAfter n R = b) (hR' : towerAfter n R' = b) :
    IsWindowIso pos l l' (eqToHom (towerArrow_congr e hR hS) ≫ f ≫
      eqToHom (towerArrow_congr e' hS' hR')) := by
  subst e e'
  simpa using h

end IsWindowIso

/-- **Windows with isotopic words and equal shifts** have an isomorphism. -/
theorem exists_windowIso {m c : ℕ} {pre post B B' : List TowerStage}
    (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (hw : IsotopyMove m (stagesWord B) (stagesWord B'))
    (hh : 2 * stagesHShift B + wordCrossings (stagesWord B) =
      2 * stagesHShift B' + wordCrossings (stagesWord B'))
    (hq : stagesQShift B - stagesQShift B' = stagesHShift B - stagesHShift B')
    (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post)) (hpre : towerAfter n pre = m)
    (hpost : towerAfter c post = b) :
    ∃ f : towerArrow k n S hS ⟶ towerArrow k n S' hS',
      IsWindowIso pre.length B.length B'.length f := by
  obtain ⟨G⟩ := nonempty_iso_stages (k := k) hw hB hB' hh hq
  let j : towerArrow k m B hB ≅ towerArrow k m B' hB' := tangleKomIso G
  obtain ⟨f, hf⟩ := exists_isLift j.hom (hS := hS) (hS' := hS') eS eS' hpre hpost
  exact ⟨f, m, c, B, B', hB, hB', j.hom, rfl, rfl, Iso.isIso_hom j, hf⟩

/-- A cut of a list below another. -/
theorem exists_cut_below {α : Type*} {A B Q P X : List α} (e : A ++ (B ++ Q) = P ++ X)
    (h : A.length + B.length ≤ P.length) : ∃ mid, P = A ++ (B ++ mid) ∧ Q = mid ++ X := by
  rw [← List.append_assoc] at e
  rcases List.append_eq_append_iff.1 e with ⟨mid, rfl, rfl⟩ | ⟨mid, hm, rfl⟩
  · exact ⟨mid, by simp, rfl⟩
  · have := congrArg List.length hm
    simp only [List.length_append] at this
    obtain rfl : mid = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by simpa using hm.symm, by simp⟩

/-- A cut of a list above another. -/
theorem exists_cut_above {α : Type*} {A X P Y : List α} (e : A ++ X = P ++ Y)
    (h : P.length ≤ A.length) : ∃ mid, A = P ++ mid ∧ Y = mid ++ X := by
  rcases List.append_eq_append_iff.1 e with ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
  · simp only [List.length_append] at h
    obtain rfl : mid = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by simp, by simp⟩
  · exact ⟨mid, rfl, rfl⟩

/-- **An isomorphism of windows carried back along a change**: on two towers that differ in three
stages it commutes with the change away from them and joins with the changes otherwise. -/
theorem exists_windowConjugate {pos' : ℕ} {A₁ Q₁ : List TowerStage} {x y z x' y' z' : TowerStage}
    {C : towerArrow k n S hS ⟶ towerArrow k n R hR}
    {C₀ : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'}
    {g : towerArrow k n R hR ⟶ towerArrow k n R' hR'}
    (eS₁ : S = A₁ ++ ([x, y, z] ++ Q₁)) (eS'₁ : S' = A₁ ++ ([x', y', z'] ++ Q₁))
    (hA₁ : A₁.length = pos) (hC : IsWindowIso p l l' C) (hC₀ : IsWindowIso p l l' C₀)
    (hg : IsWindowIso pos' 3 3 g)
    (hp : pos + 3 ≤ p ∧ pos' = pos ∨ p + l ≤ pos ∧ pos' + l = pos + l' ∨
      pos ≤ p ∧ p + l ≤ pos + 3 ∧ pos ≤ pos' ∧ pos' + l ≤ pos + l') :
    ∃ (u : towerArrow k n S hS ⟶ towerArrow k n S' hS')
      (C₁ : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'),
      IsWindowIso pos 3 3 u ∧ IsWindowIso p l l' C₁ ∧ u ≫ C₁ = C ≫ g := by
  rcases hp with ⟨hle, rfl⟩ | ⟨hle, hshift⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · -- the move is below the window
    obtain ⟨mC, cC, J, W, hJ, hW, GC, hlJ, hlW, hGC, hliftC⟩ := hC
    obtain ⟨P, Q, hP, hQ, eS, eR, hlP, -⟩ := id hliftC
    obtain ⟨mG, cG, B, B', hB, hB', G, hlB, hlB', hG, hliftG⟩ := hg
    obtain ⟨A, Q₂, hA, -, eR₂, eR'₂, hlA, -⟩ := id hliftG
    obtain ⟨m₀, c₀, J₀, W₀, _, _, _, hlJ₀, hlW₀, -, hlift₀⟩ := hC₀
    obtain ⟨P₀, Q₀, -, -, eS'₀, eR'₀, hlP₀, -⟩ := id hlift₀
    obtain ⟨mid, rfl, rfl⟩ := exists_cut_below (eR₂.symm.trans eR) (by omega)
    -- the windows of the other two towers
    have e₁ : A₁ ++ ([x, y, z] ++ Q₁) = A ++ (B ++ (mid ++ (J ++ Q))) :=
      eS₁.symm.trans (eS.trans (by simp))
    obtain ⟨rfl, e₁'⟩ := List.append_inj e₁ (by omega)
    obtain ⟨rfl, rfl⟩ := List.append_inj e₁' (by simp [hlB])
    have e₂ : P₀ ++ (W₀ ++ Q₀) = (A₁ ++ (B' ++ mid)) ++ (W ++ Q) :=
      eR'₀.symm.trans (eR'₂.trans (by simp))
    obtain ⟨rfl, e₂'⟩ := List.append_inj e₂ (by simp at hlP ⊢; omega)
    obtain ⟨rfl, rfl⟩ := List.append_inj e₂' (by omega)
    have e₃ : A₁ ++ ([x', y', z'] ++ (mid ++ (J ++ Q₀))) =
        A₁ ++ (B' ++ (mid ++ (J₀ ++ Q₀))) :=
      eS'₁.symm.trans (eS'₀.trans (by simp))
    obtain ⟨rfl, e₄⟩ := List.append_inj (List.append_cancel_left e₃) (by simp [hlB'])
    obtain rfl : J = J₀ := List.append_cancel_right (List.append_cancel_left e₄)
    have hpost : towerAfter cG (mid ++ (J ++ Q₀)) = b := by
      have := hS
      rwa [eS₁, towerAfter_append, hA, towerAfter_append, hB] at this
    obtain ⟨U, hU⟩ := exists_isLift G (hS := hS) (hS' := hS') eS₁ eS'₁ hA hpost
    have hpre : towerAfter n (A₁ ++ ([x', y', z'] ++ mid)) = mC := by
      rw [← hP, towerAfter_append, hA, towerAfter_append, hB']
      conv_rhs => rw [towerAfter_append, hA, towerAfter_append, hB]
    obtain ⟨V, hV⟩ := exists_isLift GC (hS := hS') (hS' := hR') eS'₀ eR'₀ hpre hQ
    rw [hlA] at hU
    rw [show (A₁ ++ ([x', y', z'] ++ mid)).length = p by simp at hlP ⊢; omega] at hV
    exact ⟨U, V, ⟨_, _, _, _, hB, hB', G, hlB, hlB', hG, hU⟩,
      ⟨_, _, _, _, hJ, hW, GC, hlJ, hlW, hGC, hV⟩,
      hU.comm_shift hV hliftC hliftG (by omega) (by omega)⟩
  · -- the move is above the window
    obtain ⟨mC, cC, J, W, hJ, hW, GC, hlJ, hlW, hGC, hliftC⟩ := hC
    obtain ⟨P, Q, hP, hQ, eS, eR, hlP, -⟩ := id hliftC
    obtain ⟨mG, cG, B, B', hB, hB', G, hlB, hlB', hG, hliftG⟩ := hg
    obtain ⟨A, Q₂, hA, hQ₂, eR₂, eR'₂, hlA, -⟩ := id hliftG
    obtain ⟨m₀, c₀, J₀, W₀, _, _, _, hlJ₀, hlW₀, -, hlift₀⟩ := hC₀
    obtain ⟨P₀, Q₀, -, -, eS'₀, eR'₀, hlP₀, -⟩ := id hlift₀
    obtain ⟨mid, rfl, rfl⟩ := exists_cut_above (P := P ++ W)
      (Y := Q) (eR₂.symm.trans (eR.trans (List.append_assoc _ _ _).symm)) (by simp; omega)
    have e₁ : A₁ ++ ([x, y, z] ++ Q₁) = (P ++ (J ++ mid)) ++ (B ++ Q₂) :=
      eS₁.symm.trans (eS.trans (by simp))
    obtain ⟨rfl, e₁'⟩ := List.append_inj e₁ (by simp at hlA ⊢; omega)
    obtain ⟨rfl, rfl⟩ := List.append_inj e₁' (by simp [hlB])
    have e₂ : P₀ ++ (W₀ ++ Q₀) = P ++ (W ++ (mid ++ (B' ++ Q₁))) :=
      eR'₀.symm.trans (eR'₂.trans (by simp))
    obtain ⟨rfl, e₂'⟩ := List.append_inj e₂ (by omega)
    obtain ⟨rfl, rfl⟩ := List.append_inj e₂' (by omega)
    have e₃ : (P₀ ++ (J ++ mid)) ++ ([x', y', z'] ++ Q₁) = (P₀ ++ (J₀ ++ mid)) ++ (B' ++ Q₁) :=
      eS'₁.symm.trans (eS'₀.trans (by simp))
    obtain ⟨e₄, e₅⟩ := List.append_inj e₃ (by simp [hlJ, hlJ₀])
    obtain rfl : J = J₀ := List.append_cancel_right (List.append_cancel_left e₄)
    obtain rfl : [x', y', z'] = B' := List.append_cancel_right e₅
    have hpre : towerAfter n (P₀ ++ (J ++ mid)) = mG := by
      rw [← hA, towerAfter_append, hP, towerAfter_append, hJ]
      conv_rhs => rw [List.append_assoc, towerAfter_append, hP, towerAfter_append, hW]
    obtain ⟨U, hU⟩ := exists_isLift G (hS := hS) (hS' := hS') eS₁ eS'₁ hpre hQ₂
    have hpost : towerAfter cC (mid ++ ([x', y', z'] ++ Q₁)) = b := by
      have := hR'
      rwa [eR'₀, towerAfter_append, hP, towerAfter_append, hW] at this
    obtain ⟨V, hV⟩ := exists_isLift GC (hS := hS') (hS' := hR') eS'₀ eR'₀ hP hpost
    rw [show (P₀ ++ (J ++ mid)).length = pos by simp at hA₁ ⊢; omega] at hU
    rw [hlP] at hV
    exact ⟨U, V, ⟨_, _, _, _, hB, hB', G, hlB, hlB', hG, hU⟩,
      ⟨_, _, _, _, hJ, hW, GC, hlJ, hlW, hGC, hV⟩,
      (hliftC.comm_shift hliftG hU hV (by omega) (by omega)).symm⟩
  · -- the move meets the window
    have := hC₀.isIso
    have hlen : pos + 3 ≤ S.length ∧ S'.length = S.length := by
      simp [eS₁, eS'₁]; omega
    have hlR : R.length + l = S.length + l' ∧ R'.length + l = S'.length + l' := by
      constructor
      · obtain ⟨_, _, J, W, _, _, _, hJ, hW, -, hl⟩ := hC
        obtain ⟨P, Q, -, -, eS, eR, -, -⟩ := hl
        simp [eS, eR]; omega
      · obtain ⟨_, _, J, W, _, _, _, hJ, hW, -, hl⟩ := hC₀
        obtain ⟨P, Q, -, -, eS, eR, -, -⟩ := hl
        simp [eS, eR]; omega
    obtain ⟨L, hL⟩ : ∃ L, L + l = 3 + l' := ⟨3 + l' - l, by omega⟩
    have w₁ := hC.widen (lo := pos) (L := 3) (L' := L) h₁ (by omega) hlen.1 hL
    have w₂ := hg.widen (lo := pos) (L := L) (L' := L) h₃ (by omega) (by omega) rfl
    have w₃ := hC₀.inv.widen (lo := pos) (L := L) (L' := 3) h₁ (by omega) (by omega) (by omega)
    exact ⟨(C ≫ g) ≫ inv C₀, C₀, (w₁.comp w₂).comp w₃, hC₀, by simp⟩

/-- **A move on two towers that differ at a window**: away from the window it commutes with the
change; next to it it joins with the changes to a move of three stages. -/
theorem exists_windowStep {pos' : ℕ} {F : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {C : towerArrow k n S hS ⟶ towerArrow k n R hR}
    {C₀ : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'}
    {g : towerArrow k n R hR ⟶ towerArrow k n R' hR'}
    (hF : IsStageMove pos S S' hS hS' F) (hC : IsWindowIso p 1 3 C)
    (hC₀ : IsWindowIso p 1 3 C₀) (hg : IsWindowIso pos' 3 3 g)
    (hp : pos + 3 ≤ p ∧ pos' = pos ∨ p + 1 ≤ pos ∧ pos' = pos + 2 ∨
      pos ≤ p ∧ p ≤ pos + 2 ∧ pos ≤ pos' ∧ pos' ≤ pos + 2) :
    ∃ (u : towerArrow k n S hS ⟶ towerArrow k n S' hS')
      (C₁ : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'),
      IsWindowIso pos 3 3 u ∧ IsWindowIso p 1 3 C₁ ∧ u ≫ C₁ = C ≫ g := by
  obtain ⟨x, y, z, x', y', z', mF, cF, hFB, hFB', gF, -, hlF⟩ := hF.exists_isLift
  obtain ⟨A₁, Q₁, -, -, eS₁, eS'₁, hA₁, -⟩ := id hlF
  exact exists_windowConjugate eS₁ eS'₁ hA₁ hC hC₀ hg (by omega)

end FoamCat

end

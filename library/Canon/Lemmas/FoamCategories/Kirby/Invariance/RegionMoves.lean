/-
Local moves and dots commute with region maps.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionMaps

/-!
# Moves and dots around a region

A local move or a dot below or above a region sees the same stages in the two towers that a region
map joins.  So the one on the first tower passes the region map to the one on the second, up to a
unit for moves with spanned windows, and exactly for dots.

## Main results

* `FoamCat.IsRegionMap.exists_common_below`, `FoamCat.IsRegionMap.exists_common_above`: common
  windows.
* `FoamCat.IsRegionMap.eqUpToUnit_move`: local moves outside the region.
* `FoamCat.IsRegionMap.comm_dot`: dots outside the region.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b lo d d' : ℕ}

/-- The maps between the windows of a lift are the multiples of one. -/
def HasSpannedWindow {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} (pos : ℕ) (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') :
    Prop :=
  ∃ (x y z x' y' z' : TowerStage) (m c : ℕ) (hB : towerAfter m [x, y, z] = c)
    (hB' : towerAfter m [x', y', z'] = c)
    (g : towerArrow k m [x, y, z] hB ⟶ towerArrow k m [x', y', z'] hB'),
    IsLift pos g f ∧ g ≠ 0 ∧
      ∃ D : towerArrow k m [x, y, z] hB ⟶ towerArrow k m [x', y', z'] hB',
        ∀ u, ∃ a : k, u = a • D

/-- **A local move between free windows has a spanned window.** -/
theorem IsStageMove.hasSpannedWindow {pos : ℕ} {S S' pre post : List TowerStage}
    {x y z x' y' z' : TowerStage} (e : S = pre ++ x :: y :: z :: post)
    (e' : S' = pre ++ x' :: y' :: z' :: post) (hl : pre.length = pos)
    {hB : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]}
    (hfree : HasFreeHom (towerComplex k (towerAfter n pre) [x, y, z])
      (castTop hB (towerComplex k (towerAfter n pre) [x', y', z'])))
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsStageMove pos S S' hS hS' f) :
    HasSpannedWindow pos f := by
  obtain ⟨a, a₂, a₃, a', a₂', a₃', m, c, hA, hA', g, hg, hlift⟩ := h.exists_isLift
  obtain ⟨pre₁, post₁, hpre, -, eS, eS', hl₁, -⟩ := id hlift
  obtain ⟨rfl, u₁⟩ := List.append_inj (e.symm.trans eS) (hl.trans hl₁.symm)
  have u₂ := List.append_cancel_left (e'.symm.trans eS')
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at u₁ u₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u₁
  obtain ⟨rfl, rfl, rfl, -⟩ := u₂
  subst hpre hA
  obtain ⟨D, hD, -⟩ := hfree
  exact ⟨x, y, z, x', y', z', _, _, rfl, hA', g, hlift, hg, D, hD⟩

namespace IsRegionMap

variable {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {E : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- Below the region the two towers have common windows. -/
theorem exists_common_below (hE : IsRegionMap lo d d' E) {P P' W W' R R' : List TowerStage}
    (eS : S = P ++ (W ++ R)) (eS' : S' = P' ++ (W' ++ R')) (hp : P'.length = P.length)
    (hw : W'.length = W.length) (h₁ : 1 ≤ P.length) (h₂ : P.length + W.length ≤ lo + 1) :
    W' = W ∧ towerAfter n P' = towerAfter n P := by
  obtain ⟨h, s, h', s', pre, mid, mid', post, -, -, -, -, -, -, rfl, e', -, hlo, -⟩ := hE
  rw [e'] at eS'
  obtain ⟨y, A, rfl⟩ := List.exists_cons_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁)
  obtain ⟨y', A', rfl⟩ := List.exists_cons_of_length_pos (l := P') (by simp [hp])
  simp only [List.cons_append, List.cons.injEq] at eS eS'
  obtain ⟨rfl, eS⟩ := eS
  obtain ⟨rfl, eS'⟩ := eS'
  simp only [List.length_cons, Nat.succ.injEq] at hp h₂
  have e₁ := congrArg (List.take (A.length + W.length)) eS
  have e₂ := congrArg (List.take (A.length + W.length)) eS'
  rw [List.take_append_of_le_length (by omega), ← List.append_assoc,
    List.take_left' (by simp [hp, hw])] at e₁ e₂
  obtain ⟨rfl, rfl⟩ := List.append_inj (e₁.symm.trans e₂) hp.symm
  exact ⟨rfl, by rw [towerAfter_stage_cons, towerAfter_stage_cons n (straightStage h s)]; rfl⟩

/-- Above the region the two towers have common windows, moved by the difference of the middle
parts. -/
theorem exists_common_above (hE : IsRegionMap lo d d' E) {P P' W W' R R' : List TowerStage}
    (eS : S = P ++ (W ++ R)) (eS' : S' = P' ++ (W' ++ R')) (hp : P'.length + d = P.length + d')
    (hw : W'.length = W.length) (h₁ : lo + d + 1 ≤ P.length) :
    W' = W ∧ towerAfter n P' = towerAfter n P := by
  obtain ⟨h, s, h', s', pre, mid, mid', post, m, c, hpre, hmid, hmid', -, rfl, e', -, rfl, rfl,
    rfl, -⟩ := hE
  rw [e'] at eS'
  have cut : ∀ {x : TowerStage} {md P₀ U : List TowerStage} (_ : towerAfter m (x :: md) = c)
      (_ : straightStage x.1 x.2.1 = x) (_ : x :: (pre ++ (md ++ post)) = P₀ ++ U)
      (_ : pre.length + md.length + 1 ≤ P₀.length), ∃ A, P₀ = x :: (pre ++ (md ++ A)) ∧
        post = A ++ U ∧ towerAfter n P₀ = towerAfter c A := by
    intro x md P₀ U hx hstr e₀ hP₀
    have h₀ : (x :: (pre ++ md)) ++ post = P₀ ++ U := by simpa using e₀
    rcases List.append_eq_append_iff.1 h₀ with ⟨A, rfl, rfl⟩ | ⟨A, hA, rfl⟩
    · refine ⟨A, by simp, rfl, ?_⟩
      rw [towerAfter_append, towerAfter_stage_cons, towerAfter_append, ← hx,
        towerAfter_stage_cons m, ← hstr, ← hpre]
      rfl
    · have := congrArg List.length hA
      simp only [List.length_cons, List.length_append] at this
      obtain rfl : A = [] := List.length_eq_zero_iff.1 (by omega)
      refine ⟨[], by simpa using hA.symm, by simp, ?_⟩
      rw [show P₀ = x :: (pre ++ md) by simpa using hA.symm, towerAfter_stage_cons,
        towerAfter_append, ← hx, towerAfter_stage_cons m, ← hstr, ← hpre]
      rfl
  obtain ⟨A, rfl, eA, hA⟩ := cut hmid rfl eS (by omega)
  obtain ⟨A', rfl, eA', hA'⟩ := cut hmid' rfl eS' (by omega)
  simp only [List.length_cons, List.length_append] at hp
  obtain ⟨rfl, e₁⟩ := List.append_inj (eA.symm.trans eA') (by omega)
  exact ⟨(List.append_inj e₁ hw.symm).1.symm, hA'.trans hA.symm⟩

variable {S₂ S₂' : List TowerStage} {hS₂ : towerAfter n S₂ = b} {hS₂' : towerAfter n S₂' = b}
  {E₂ : towerArrow k n S₂ hS₂ ⟶ towerArrow k n S₂' hS₂'}
  {f : towerArrow k n S hS ⟶ towerArrow k n S₂ hS₂}
  {f' : towerArrow k n S' hS' ⟶ towerArrow k n S₂' hS₂'} {pos pos' : ℕ}

/-- **A local move outside the region passes up to a unit.**  One at the bottom needs that the
stage there stays. -/
theorem eqUpToUnit_move (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂)
    (hf : HasSpannedWindow pos f) (hf' : HasSpannedWindow pos' f')
    (hhead : S₂.head? = S.head?) (hhead' : S₂'.head? = S'.head?)
    (hpos : (pos + 3 ≤ lo + 1 ∧ pos' = pos) ∨ (lo + d + 1 ≤ pos ∧ pos' + d = pos + d')) :
    EqUpToUnit k (f ≫ E₂) (E ≫ f') := by
  obtain ⟨x, y, z, x₂, y₂, z₂, m, c, hB, hB₂, g, hg, hg0, hD⟩ := hf
  obtain ⟨x', y', z', x₂', y₂', z₂', m', c', hB', hB₂', g', hg', hg0', hD'⟩ := hf'
  obtain ⟨P, R, hP, hR, eS, eS₂, hl, -⟩ := id hg
  obtain ⟨P', R', hP', hR', eS', eS₂', hl', -⟩ := id hg'
  rcases hpos with ⟨hlow, rfl⟩ | ⟨hhigh, hshift⟩
  · rcases Nat.eq_zero_or_pos pos' with rfl | h₁
    · -- at the bottom
      obtain rfl : P = [] := List.length_eq_zero_iff.1 hl
      obtain rfl : P' = [] := List.length_eq_zero_iff.1 hl'
      obtain rfl : n = m := hP
      obtain rfl : n = m' := hP'
      rw [eS, eS₂] at hhead
      rw [eS', eS₂'] at hhead'
      simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq]
        at hhead hhead'
      have hU : ∀ {T T' : List TowerStage} {hT : towerAfter n T = b} {hT' : towerAfter n T' = b}
          {F : towerArrow k n T hT ⟶ towerArrow k n T' hT'} {u v w u' v' w' : TowerStage}
          {Q Q' : List TowerStage}, IsRegionMap lo d d' F → T = [u, v, w] ++ Q →
          T' = [u', v', w'] ++ Q' → v' = v ∧ w' = w := by
        intro T T' hT hT' F u v w u' v' w' Q Q' hF eT eT'
        have := (hF.exists_common_below (P := [u]) (P' := [u']) (W := [v, w]) (W' := [v', w'])
          (by simpa using eT) (by simpa using eT') rfl rfl le_rfl (by simpa using hlow)).1
        simpa using this
      obtain ⟨rfl, rfl⟩ := hU hE eS eS'
      obtain ⟨rfl, rfl⟩ := hU hE₂ eS₂ eS₂'
      obtain rfl : c = c' := by
        rw [← hB, ← hB', towerAfter_stage_cons, towerAfter_stage_cons n x']
        obtain ⟨h, s, h', s', _, _, _, _, _, _, _, _, _, _, e, e', -⟩ := id hE
        rw [(List.cons.inj (eS.symm.trans e)).1, (List.cons.inj (eS'.symm.trans e')).1]
        rfl
      exact eqUpToUnit_bottom hE hE₂ hhead hhead' hg hg' (by simpa using hlow) rfl hg0 hg0' hD
    · -- below the region
      obtain ⟨e₁, hP₁⟩ := hE.exists_common_below (P := P) (P' := P') (W := [x, y, z])
        (W' := [x', y', z']) eS eS' (hl'.trans hl.symm) rfl (by omega) (by simpa [hl] using hlow)
      obtain ⟨e₂, -⟩ := hE₂.exists_common_below (P := P) (P' := P') (W := [x₂, y₂, z₂])
        (W' := [x₂', y₂', z₂']) eS₂ eS₂' (hl'.trans hl.symm) rfl (by omega)
        (by simpa [hl] using hlow)
      simp only [List.cons.injEq, and_true] at e₁ e₂
      obtain ⟨rfl, rfl, rfl⟩ := e₁
      obtain ⟨rfl, rfl, rfl⟩ := e₂
      obtain rfl : m = m' := by rw [← hP, ← hP', hP₁]
      obtain rfl : c = c' := hB.symm.trans hB'
      obtain ⟨D, hD⟩ := hD
      obtain ⟨a, ha⟩ := hD g
      obtain ⟨a', ha'⟩ := hD g'
      have ha0 : a' ≠ 0 := fun h0 => hg0' (by rw [ha', h0, zero_smul])
      have hr : a / a' ≠ 0 := div_ne_zero (fun h0 => hg0 (by rw [ha, h0, zero_smul])) ha0
      have e₀ : g = (a / a') • g' := by rw [ha', smul_smul, div_mul_cancel₀ a ha0, ← ha]
      have hf₀ := hg'.smul (a / a')
      rw [← e₀] at hf₀
      refine (eqUpToUnit_below hE hE₂ hg hf₀ (by omega) (by simpa using hlow) rfl hg0
        ⟨D, hD⟩).trans ⟨Units.mk0 _ hr, ?_⟩
      rw [Units.val_mk0, Linear.comp_smul]
  · -- above the region
    obtain ⟨e₁, hP₁⟩ := hE.exists_common_above (P := P) (P' := P') (W := [x, y, z])
      (W' := [x', y', z']) eS eS' (by omega) rfl (by omega)
    obtain ⟨e₂, -⟩ := hE₂.exists_common_above (P := P) (P' := P') (W := [x₂, y₂, z₂])
      (W' := [x₂', y₂', z₂']) eS₂ eS₂' (by omega) rfl (by omega)
    simp only [List.cons.injEq, and_true] at e₁ e₂
    obtain ⟨rfl, rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl, rfl⟩ := e₂
    obtain rfl : m = m' := by rw [← hP, ← hP', hP₁]
    obtain rfl : c = c' := hB.symm.trans hB'
    obtain ⟨D, hD⟩ := hD
    obtain ⟨a, ha⟩ := hD g
    obtain ⟨a', ha'⟩ := hD g'
    have ha0 : a' ≠ 0 := fun h0 => hg0' (by rw [ha', h0, zero_smul])
    have hr : a / a' ≠ 0 := div_ne_zero (fun h0 => hg0 (by rw [ha, h0, zero_smul])) ha0
    have e₀ : g = (a / a') • g' := by rw [ha', smul_smul, div_mul_cancel₀ a ha0, ← ha]
    have hf₀ := hg'.smul (a / a')
    rw [← e₀] at hf₀
    refine ⟨Units.mk0 _ hr, ?_⟩
    rw [comm_above hE hE₂ hg hf₀ hhigh hshift, Units.val_mk0, Linear.comp_smul]

/-- A dot map is the lift of the dot of one stage. -/
theorem _root_.FoamCat.IsDotMap.exists_isLift {T T' : List TowerStage} {hT : towerAfter n T = b}
    {hT' : towerAfter n T' = b} {F : towerArrow k n T hT ⟶ towerArrow k n T' hT'} {p : ℕ}
    (H : IsDotMap p pos T T' hT hT' F) :
    ∃ (P R : List TowerStage) (a q : ℤ) (m : ℕ) (_ : towerAfter n P = m) (hp : p < m)
      (hx : towerAfter m [(a, q, [])] = m) (hy : towerAfter m [(a, q + 2, [])] = m),
      P.length = pos ∧ T = P ++ ([(a, q, [])] ++ R) ∧ IsLift pos
        (blockClass (B := [(a, q, [])]) (B' := [(a, q + 2, [])]) hx hy (hy.trans hx.symm)
          (oneSummandHom a (strandDot k _ ⟨p, hp⟩ q))) F := by
  obtain ⟨P, R, a, q, hp, eT, eT', hR, h₁, h₁', hl, rfl⟩ := H.eq_extend
  refine ⟨P, R, a, q, _, rfl, hp, rfl, rfl, hl, eT, P, R, rfl, hR, eT, eT', hl, rfl⟩

/-- **A dot outside the region passes exactly.** -/
theorem comm_dot (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂) {p : ℕ}
    (hf : IsDotMap p pos S S₂ hS hS₂ f) (hf' : IsDotMap p pos' S' S₂' hS' hS₂' f')
    (hpos : (1 ≤ pos ∧ pos ≤ lo ∧ pos' = pos) ∨ (lo + d + 1 ≤ pos ∧ pos' + d = pos + d')) :
    f ≫ E₂ = E ≫ f' := by
  obtain ⟨P, R, a, q, m, hP, hp, hx, hy, hl, eS, hg⟩ := hf.exists_isLift
  obtain ⟨P', R', a', q', m', hP', hp', hx', hy', hl', eS', hg'⟩ := hf'.exists_isLift
  obtain ⟨e, hP₁⟩ : [(a', q', [])] = [((a, q, []) : TowerStage)] ∧
      towerAfter n P' = towerAfter n P := by
    rcases hpos with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂⟩
    · exact hE.exists_common_below eS eS' (hl'.trans hl.symm) rfl (by omega)
        (by simpa [hl] using h₂)
    · exact hE.exists_common_above eS eS' (by omega) rfl (by omega)
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl : m = m' := by rw [← hP, ← hP', hP₁]
  rcases hpos with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂⟩
  · exact comm_below_single hE hE₂ hg hg' h₁ h₂
  · exact comm_above hE hE₂ hg hg' h₁ h₂

end IsRegionMap

end FoamCat

end

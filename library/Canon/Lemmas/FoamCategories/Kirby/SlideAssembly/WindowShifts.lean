/-
Quantum shifts moved inside a window.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.FreeWindows

/-!
# Shifts moved inside a window

Three stages of a tower may share their total quantum shift out anew through an isomorphism of
windows.  A free move of three other stages, or of three stages that meet them in one, is a free
move of the tower with the new shifts.

## Main results

* `FoamCat.IsFreeLift.exists_reshift`: **free moves at new shifts**.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b pos p : ℕ}

/-- Towers with the same word end on as many strands. -/
theorem towerAfter_congr_stagesWord {S S' : List TowerStage} (e : stagesWord S = stagesWord S') :
    towerAfter n S = towerAfter n S' := by
  rw [← wordAfter_stagesWord, ← wordAfter_stagesWord, e]

/-- **Stages with one word and equal total shifts** are isomorphic. -/
theorem exists_isIso_reshift {m c : ℕ} {B B' : List TowerStage} (hB : towerAfter m B = c)
    (hw : stagesWord B' = stagesWord B) (hh : stagesHShift B' = stagesHShift B)
    (hq : stagesQShift B' = stagesQShift B) :
    ∃ (hB' : towerAfter m B' = c) (G : towerArrow k m B hB ⟶ towerArrow k m B' hB'), IsIso G := by
  have hB' : towerAfter m B' = c := (towerAfter_congr_stagesWord hw).trans hB
  obtain ⟨G⟩ := nonempty_iso_stages (k := k) (hw ▸ IsotopyMove.refl _ _) hB hB' (by rw [hh, hw])
    (by omega)
  let j : towerArrow k m B hB ≅ towerArrow k m B' hB' := tangleKomIso G
  exact ⟨hB', j.hom, Iso.isIso_hom j⟩

variable {S S' R R' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {hR : towerAfter n R = b} {hR' : towerAfter n R' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- The window of a free lift at a given cut. -/
theorem IsFreeLift.exists_cutWindow {l : ℕ} (h : IsFreeLift pos l f)
    {A B B' Q : List TowerStage} (eS : S = A ++ (B ++ Q)) (eS' : S' = A ++ (B' ++ Q))
    (hA : A.length = pos) (hlB : B.length = l) :
    ∃ (m c : ℕ) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
      (G : towerArrow k m B hB ⟶ towerArrow k m B' hB'), towerAfter n A = m ∧
      towerAfter c Q = b ∧ HasFreeHom (k := k) (towerArrow k m B hB) (towerArrow k m B' hB') ∧
      G ≠ 0 ∧ IsLift pos G f := by
  obtain ⟨m, c, W, W', hW, hW', G, hlW, -, hfree, hG, hlift⟩ := h
  obtain ⟨P, U, hP, hU, eT, eT', hlP, -⟩ := id hlift
  obtain ⟨rfl, e⟩ := List.append_inj (eS.symm.trans eT) (hA.trans hlP.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e (hlB.trans hlW.symm)
  obtain rfl := List.append_cancel_right (List.append_cancel_left (eS'.symm.trans eT'))
  exact ⟨m, c, hW, hW', G, hP, hU, hfree, hG, hlift⟩

/-- The strands above a cut. -/
theorem towerAfter_post {m c : ℕ} {A B Q : List TowerStage} (h : towerAfter n (A ++ (B ++ Q)) = b)
    (hA : towerAfter n A = m) (hB : towerAfter m B = c) : towerAfter c Q = b := by
  rwa [towerAfter_append, hA, towerAfter_append, hB] at h

/-- **Towers that differ by a reshift of a window** have an isomorphism of the windows. -/
theorem exists_windowIso_reshift {A B B' U : List TowerStage} (eS : S = A ++ (B ++ U))
    (eR : R = A ++ (B' ++ U)) (hA : A.length = p) (hw : stagesWord B' = stagesWord B)
    (hh : stagesHShift B' = stagesHShift B) (hq : stagesQShift B' = stagesQShift B) :
    ∃ C : towerArrow k n S hS ⟶ towerArrow k n R hR, IsWindowIso p B.length B'.length C := by
  obtain ⟨m, hm⟩ : ∃ m, towerAfter n A = m := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, towerAfter m B = c := ⟨_, rfl⟩
  obtain ⟨hc', G, hG⟩ := exists_isIso_reshift (k := k) hc hw hh hq
  obtain ⟨C, hC⟩ := exists_isLift G (hS := hS) (hS' := hR) eS eR hm
    (towerAfter_post (eS ▸ hS) hm hc)
  exact ⟨C, _, _, _, _, hc, hc', G, rfl, rfl, hG, hA ▸ hC⟩

variable {P P' Q Q' : List TowerStage} {X Y Z X' Y' Z' : TowerStage} {α β γ : ℤ}

/-- **A free move at new shifts**: if the three stages at `p` keep their total shift, a free move
away from them, or meeting them in one stage, is a free move of the towers with the new shifts,
through isomorphisms of the three stages. -/
theorem IsFreeLift.exists_reshift (h : IsFreeLift pos 3 f) (hd : α + β + γ = 0)
    (eS : S = P ++ ([X, Y, Z] ++ Q)) (eS' : S' = P' ++ ([X', Y', Z'] ++ Q'))
    (hP : P.length = p) (hP' : P'.length = p)
    (eR : R = P ++ ([X.addShift 0 α, Y.addShift 0 β, Z.addShift 0 γ] ++ Q))
    (eR' : R' = P' ++ ([X'.addShift 0 α, Y'.addShift 0 β, Z'.addShift 0 γ] ++ Q'))
    (hp : pos + 2 ≤ p ∨ p + 2 ≤ pos) :
    ∃ (T : towerArrow k n S hS ⟶ towerArrow k n R hR)
      (T' : towerArrow k n S' hS' ⟶ towerArrow k n R' hR')
      (g : towerArrow k n R hR ⟶ towerArrow k n R' hR'),
      IsWindowIso p 3 3 T ∧ IsWindowIso p 3 3 T' ∧ IsFreeLift pos 3 g ∧ f ≫ T' = T ≫ g := by
  obtain ⟨_, _, B, B', _, _, _, hlB, hlB', -, -, hlift⟩ := id h
  obtain ⟨A, U, -, -, eT, eT', hlA, -⟩ := hlift
  obtain hlo | hlo | hhi | hhi : pos + 3 ≤ p ∨ pos + 2 = p ∨ pos = p + 2 ∨ p + 3 ≤ pos := by omega
  · -- the move is below the shifts
    obtain ⟨mid, rfl, rfl⟩ := FoamCat.exists_cut_below (eT.symm.trans eS) (by omega)
    obtain ⟨eP', e⟩ := List.append_inj
      (show P' ++ ([X', Y', Z'] ++ Q') = (A ++ (B' ++ mid)) ++ ([X, Y, Z] ++ Q) by
        rw [← eS', eT']; simp) (by simp at hP ⊢; omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    subst eP'
    obtain ⟨m, c, hB, hB', G, hA, -, hfree, hG, hGl⟩ := h.exists_cutWindow eT eT' hlA hlB
    obtain ⟨d, hd'⟩ : ∃ d, towerAfter n (A ++ (B ++ mid)) = d := ⟨_, rfl⟩
    have hd'' : towerAfter n (A ++ (B' ++ mid)) = d := by
      rw [← hd', towerAfter_append, hA, towerAfter_append, hB', towerAfter_append, hA,
        towerAfter_append, hB]
    obtain ⟨e', hW⟩ : ∃ e', towerAfter d [X', Y', Z'] = e' := ⟨_, rfl⟩
    have hQ := towerAfter_post (eS ▸ hS) hd' hW
    obtain ⟨hW', GT, hGT⟩ := exists_isIso_reshift (k := k) hW
      (B' := [X'.addShift 0 α, Y'.addShift 0 β, Z'.addShift 0 γ])
      (by simp [stagesWord, TowerStage.addShift])
      (by simp [stagesHShift, TowerStage.addShift])
      (by simp [stagesQShift, TowerStage.qShift, TowerStage.addShift]; omega)
    obtain ⟨T, hT⟩ := exists_isLift GT (hS := hS) (hS' := hR) eS eR hd' hQ
    obtain ⟨T', hT'⟩ := exists_isLift GT (hS := hS') (hS' := hR') eS' eR' hd'' hQ
    obtain ⟨g, hg⟩ := exists_isLift G (hS := hR) (hS' := hR') (pre := A)
      (post := mid ++ ([X'.addShift 0 α, Y'.addShift 0 β, Z'.addShift 0 γ] ++ Q'))
      (by rw [eR]; simp) (by rw [eR']; simp) hA
      (towerAfter_post (n := n) (A := A) (B := B) (by rw [← hR, eR]; simp) hA hB)
    rw [hP] at hT
    rw [hP'] at hT'
    rw [hlA] at hg
    exact ⟨T, T', g, ⟨_, _, _, _, hW, hW', GT, rfl, rfl, hGT, hT⟩,
      ⟨_, _, _, _, hW, hW', GT, rfl, rfl, hGT, hT'⟩,
      ⟨_, _, _, _, hB, hB', G, hlB, hlB', hfree, hG, hg⟩,
      hGl.comm_shift hT' hT hg (by omega) (by omega)⟩
  · -- it meets them in their lowest stage
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hlB
    obtain ⟨x', y', z', rfl⟩ := List.length_eq_three.1 hlB'
    obtain ⟨rfl, e⟩ := List.append_inj
      (show P ++ ([X, Y, Z] ++ Q) = (A ++ [x, y]) ++ (z :: U) by rw [← eS, eT]; simp)
      (by simp; omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, e⟩ := List.append_inj
      (show P' ++ ([X', Y', Z'] ++ Q') = (A ++ [x', y']) ++ (z' :: Y :: Z :: Q) by
        rw [← eS', eT']; simp)
      (by simp; omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨M, hMe⟩ : ∃ M, M = A ++ ([x, y, X.addShift 0 α] ++
      straightStage 0 (-α) :: Y' :: Z' :: Q') := ⟨_, rfl⟩
    obtain ⟨M', hMe'⟩ : ∃ M, M = A ++ ([x', y', X'.addShift 0 α] ++
      straightStage 0 (-α) :: Y' :: Z' :: Q') := ⟨_, rfl⟩
    have hM : towerAfter n M = b := by
      rw [← hS]; apply towerAfter_congr_stagesWord; rw [hMe, eS]
      simp [stagesWord, TowerStage.addShift]
    have hM' : towerAfter n M' = b := by
      rw [← hS']; apply towerAfter_congr_stagesWord; rw [hMe', eS']
      simp [stagesWord, TowerStage.addShift]
    -- the lowest stage split
    obtain ⟨C, hC⟩ : ∃ C : towerArrow k n S hS ⟶ towerArrow k n M hM, IsWindowIso p 1 2 C :=
      exists_windowIso_reshift (A := A ++ [x, y]) (B := [X])
        (B' := [X.addShift 0 α, straightStage 0 (-α)]) (U := Y' :: Z' :: Q') (by rw [eS]; simp)
        (by rw [hMe]; simp) (by simp; omega) (by simp [stagesWord, TowerStage.addShift])
        (by simp [stagesHShift, TowerStage.addShift])
        (by simp [stagesQShift, TowerStage.qShift, TowerStage.addShift])
    obtain ⟨C', hC'⟩ : ∃ C : towerArrow k n S' hS' ⟶ towerArrow k n M' hM',
        IsWindowIso p 1 2 C :=
      exists_windowIso_reshift (A := A ++ [x', y']) (B := [X'])
        (B' := [X'.addShift 0 α, straightStage 0 (-α)]) (U := Y' :: Z' :: Q') (by rw [eS']; simp)
        (by rw [hMe']; simp) (by simp; omega) (by simp [stagesWord, TowerStage.addShift])
        (by simp [stagesHShift, TowerStage.addShift])
        (by simp [stagesQShift, TowerStage.qShift, TowerStage.addShift])
    have hlS : pos + 3 ≤ S.length ∧ pos + 3 ≤ S'.length := by simp [eT, eT']; omega
    have := hC.isIso
    obtain ⟨ψ, hψe⟩ : ∃ ψ, ψ = inv C ≫ f ≫ C' := ⟨_, rfl⟩
    have h₃ : IsFreeLift pos 3 ψ := by
      have h₄ := h.conj
        (hC.widen (lo := pos) (L := 3) (L' := 4) (by omega) (by omega) hlS.1 (by omega))
        (hC'.widen (lo := pos) (L := 3) (L' := 4) (by omega) (by omega) hlS.2 (by omega))
      rw [← hψe] at h₄
      exact h₄.dropAbove (post := Y' :: Z' :: Q') hMe hMe' hlA rfl rfl
    obtain ⟨m, c, hB, hB', G, hA, hU, hfree, hG, hGl⟩ := h₃.exists_cutWindow hMe hMe' hlA rfl
    obtain ⟨d, hW⟩ : ∃ d, towerAfter c [straightStage 0 (-α), Y', Z'] = d := ⟨_, rfl⟩
    obtain ⟨hW', GT, hGT⟩ := exists_isIso_reshift (k := k) hW
      (B' := [Y'.addShift 0 β, Z'.addShift 0 γ]) (by simp [stagesWord, TowerStage.addShift])
      (by simp [stagesHShift, TowerStage.addShift])
      (by simp [stagesQShift, TowerStage.qShift, TowerStage.addShift]; omega)
    have hd' : towerAfter n (A ++ [x, y, X.addShift 0 α]) = c := by
      rw [towerAfter_append, hA, hB]
    have hd'' : towerAfter n (A ++ [x', y', X'.addShift 0 α]) = c := by
      rw [towerAfter_append, hA, hB']
    have hQ := towerAfter_post (A := []) (B := [straightStage 0 (-α), Y', Z']) (Q := Q')
      (by simpa using hU) rfl hW
    obtain ⟨D, hD⟩ := exists_isLift GT (hS := hM) (hS' := hR) (by rw [hMe]; simp)
      (by rw [eR]; simp) hd' hQ
    obtain ⟨D', hD'⟩ := exists_isLift GT (hS := hM') (hS' := hR') (by rw [hMe']; simp)
      (by rw [eR']; simp) hd'' hQ
    obtain ⟨g, hg⟩ := exists_isLift G (hS := hR) (hS' := hR') (pre := A)
      (post := Y'.addShift 0 β :: Z'.addShift 0 γ :: Q') (by rw [eR]; simp) (by rw [eR']; simp) hA
      (towerAfter_post (n := n) (A := A) (B := [x, y, X.addShift 0 α])
        (by rw [← hR, eR]; simp) hA hB)
    rw [show (A ++ [x, y, X.addShift 0 α]).length = p + 1 by simp; omega] at hD
    rw [show (A ++ [x', y', X'.addShift 0 α]).length = p + 1 by simp; omega] at hD'
    rw [hlA] at hg
    have wD : IsWindowIso (p + 1) 3 2 D := ⟨_, _, _, _, hW, hW', GT, rfl, rfl, hGT, hD⟩
    have wD' : IsWindowIso (p + 1) 3 2 D' := ⟨_, _, _, _, hW, hW', GT, rfl, rfl, hGT, hD'⟩
    have hlS₀ : p + 3 ≤ S.length ∧ p + 3 ≤ S'.length ∧ p + 4 ≤ M.length ∧ p + 4 ≤ M'.length := by
      simp [eS, eS', hMe, hMe']; omega
    refine ⟨C ≫ D, C' ≫ D', g,
      (hC.widen (lo := p) (L := 3) (L' := 4) le_rfl (by omega) hlS₀.1 (by omega)).comp
        (wD.widen (lo := p) (L := 4) (L' := 3) (by omega) (by omega) hlS₀.2.2.1 (by omega)),
      (hC'.widen (lo := p) (L := 3) (L' := 4) le_rfl (by omega) hlS₀.2.1 (by omega)).comp
        (wD'.widen (lo := p) (L := 4) (L' := 3) (by omega) (by omega) hlS₀.2.2.2 (by omega)),
      ⟨_, _, _, _, hB, hB', G, rfl, rfl, hfree, hG, hg⟩, ?_⟩
    rw [Category.assoc, ← hGl.comm_shift hD' hD hg (by simp) (by simp; omega), hψe]
    simp
  · -- it meets them in their highest stage
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hlB
    obtain ⟨x', y', z', rfl⟩ := List.length_eq_three.1 hlB'
    obtain ⟨e₁, e⟩ := List.append_inj
      (show (P ++ [X, Y]) ++ (Z :: Q) = A ++ (x :: y :: z :: U) by simpa using eS.symm.trans eT)
      (by simp; omega)
    subst e₁
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨e₁, e⟩ := List.append_inj
      (show (P' ++ [X', Y']) ++ (Z' :: Q') = (P ++ [X, Y]) ++ (x' :: y' :: z' :: U) by
        simpa using eS'.symm.trans eT')
      (by simp; omega)
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, e₂⟩ := List.append_inj e₁ (by omega)
    simp only [List.cons.injEq, and_true] at e₂
    obtain ⟨rfl, rfl⟩ := e₂
    obtain ⟨M, hMe⟩ : ∃ M, M = (P' ++ [X', Y']) ++
      (straightStage 0 (-γ) :: ([Z.addShift 0 γ, y, z] ++ U)) := ⟨_, rfl⟩
    obtain ⟨M', hMe'⟩ : ∃ M, M = (P' ++ [X', Y']) ++
      (straightStage 0 (-γ) :: ([Z'.addShift 0 γ, y', z'] ++ U)) := ⟨_, rfl⟩
    have hM : towerAfter n M = b := by
      rw [← hS]; apply towerAfter_congr_stagesWord; rw [hMe, eS]
      simp [stagesWord, TowerStage.addShift]
    have hM' : towerAfter n M' = b := by
      rw [← hS']; apply towerAfter_congr_stagesWord; rw [hMe', eS']
      simp [stagesWord, TowerStage.addShift]
    -- the highest stage split
    obtain ⟨C, hC⟩ : ∃ C : towerArrow k n S hS ⟶ towerArrow k n M hM,
        IsWindowIso (p + 2) 1 2 C :=
      exists_windowIso_reshift (A := P' ++ [X', Y']) (B := [Z])
        (B' := [straightStage 0 (-γ), Z.addShift 0 γ]) (U := y :: z :: U) (by rw [eS]; simp)
        (by rw [hMe]; simp) (by simp; omega) (by simp [stagesWord, TowerStage.addShift])
        (by simp [stagesHShift, TowerStage.addShift])
        (by simp [stagesQShift, TowerStage.qShift, TowerStage.addShift])
    obtain ⟨C', hC'⟩ : ∃ C : towerArrow k n S' hS' ⟶ towerArrow k n M' hM',
        IsWindowIso (p + 2) 1 2 C :=
      exists_windowIso_reshift (A := P' ++ [X', Y']) (B := [Z'])
        (B' := [straightStage 0 (-γ), Z'.addShift 0 γ]) (U := y' :: z' :: U) (by rw [eS']; simp)
        (by rw [hMe']; simp) (by simp; omega) (by simp [stagesWord, TowerStage.addShift])
        (by simp [stagesHShift, TowerStage.addShift])
        (by simp [stagesQShift, TowerStage.qShift, TowerStage.addShift])
    have hlS : pos + 3 ≤ S.length ∧ pos + 3 ≤ S'.length := by simp [eT, eT']; omega
    have := hC.isIso
    obtain ⟨ψ, hψe⟩ : ∃ ψ, ψ = inv C ≫ f ≫ C' := ⟨_, rfl⟩
    have h₃ : IsFreeLift (pos + 1) 3 ψ := by
      have h₄ := h.conj
        (hC.widen (lo := pos) (L := 3) (L' := 4) (by omega) (by omega) hlS.1 (by omega))
        (hC'.widen (lo := pos) (L := 3) (L' := 4) (by omega) (by omega) hlS.2 (by omega))
      rw [← hψe] at h₄
      exact h₄.dropBelow hMe hMe' hlA rfl rfl
    obtain ⟨m, c, hB, hB', G, hA, hU, hfree, hG, hGl⟩ := h₃.exists_cutWindow
      (A := P' ++ [X', Y', straightStage 0 (-γ)]) (B := [Z.addShift 0 γ, y, z])
      (B' := [Z'.addShift 0 γ, y', z']) (Q := U) (by rw [hMe]; simp) (by rw [hMe']; simp)
      (by simp; omega) rfl
    obtain ⟨d₀, hd₀⟩ : ∃ d₀, towerAfter n P' = d₀ := ⟨_, rfl⟩
    have hW : towerAfter d₀ [X', Y', straightStage 0 (-γ)] = m := by
      rwa [towerAfter_append, hd₀] at hA
    obtain ⟨hW', GT, hGT⟩ := exists_isIso_reshift (k := k) hW
      (B' := [X'.addShift 0 α, Y'.addShift 0 β]) (by simp [stagesWord, TowerStage.addShift])
      (by simp [stagesHShift, TowerStage.addShift])
      (by simp [stagesQShift, TowerStage.qShift, TowerStage.addShift]; omega)
    obtain ⟨D, hD⟩ := exists_isLift GT (hS := hM) (hS' := hR) (pre := P')
      (post := [Z.addShift 0 γ, y, z] ++ U) (by rw [hMe]; simp) (by rw [eR]; simp) hd₀
      (by rw [towerAfter_append, hB]; exact hU)
    obtain ⟨D', hD'⟩ := exists_isLift GT (hS := hM') (hS' := hR') (pre := P')
      (post := [Z'.addShift 0 γ, y', z'] ++ U) (by rw [hMe']; simp) (by rw [eR']; simp) hd₀
      (by rw [towerAfter_append, hB']; exact hU)
    obtain ⟨g, hg⟩ := exists_isLift G (hS := hR) (hS' := hR')
      (pre := P' ++ [X'.addShift 0 α, Y'.addShift 0 β]) (post := U) (by rw [eR]; simp)
      (by rw [eR']; simp) (by rw [towerAfter_append, hd₀]; exact hW') hU
    rw [hP'] at hD hD'
    rw [show (P' ++ [X'.addShift 0 α, Y'.addShift 0 β]).length = pos by simp; omega] at hg
    have wD : IsWindowIso p 3 2 D := ⟨_, _, _, _, hW, hW', GT, rfl, rfl, hGT, hD⟩
    have wD' : IsWindowIso p 3 2 D' := ⟨_, _, _, _, hW, hW', GT, rfl, rfl, hGT, hD'⟩
    have hlS₀ : p + 3 ≤ S.length ∧ p + 3 ≤ S'.length ∧ p + 4 ≤ M.length ∧ p + 4 ≤ M'.length := by
      simp [eS, eS', hMe, hMe']; omega
    refine ⟨C ≫ D, C' ≫ D', g,
      (hC.widen (lo := p) (L := 3) (L' := 4) (by omega) (by omega) hlS₀.1 (by omega)).comp
        (wD.widen (lo := p) (L := 4) (L' := 3) le_rfl (by omega) hlS₀.2.2.1 (by omega)),
      (hC'.widen (lo := p) (L := 3) (L' := 4) (by omega) (by omega) hlS₀.2.1 (by omega)).comp
        (wD'.widen (lo := p) (L := 4) (L' := 3) le_rfl (by omega) hlS₀.2.2.2 (by omega)),
      ⟨_, _, _, _, hB, hB', G, rfl, rfl, hfree, hG, hg⟩, ?_⟩
    rw [Category.assoc, hD.comm_shift hg hGl hD' (by simp) (by simp; omega), hψe]
    simp
  · -- the move is above the shifts
    obtain ⟨mid, rfl, rfl⟩ := FoamCat.exists_cut_above (P := P ++ [X, Y, Z]) (Y := Q)
      (eT.symm.trans (eS.trans (List.append_assoc _ _ _).symm)) (by simp; omega)
    obtain ⟨rfl, e⟩ := List.append_inj
      (show P' ++ ([X', Y', Z'] ++ Q') = P ++ ([X, Y, Z] ++ (mid ++ (B' ++ U))) by
        rw [← eS', eT']; simp) (by omega)
    obtain ⟨e₁, rfl⟩ := List.append_inj e rfl
    simp only [List.cons.injEq, and_true] at e₁
    obtain ⟨rfl, rfl, rfl⟩ := e₁
    obtain ⟨m, c, hB, hB', G, hA, hU, hfree, hG, hGl⟩ := h.exists_cutWindow eT eT' hlA hlB
    obtain ⟨d, hd'⟩ : ∃ d, towerAfter n P' = d := ⟨_, rfl⟩
    obtain ⟨e', hW⟩ : ∃ e', towerAfter d [X', Y', Z'] = e' := ⟨_, rfl⟩
    obtain ⟨hW', GT, hGT⟩ := exists_isIso_reshift (k := k) hW
      (B' := [X'.addShift 0 α, Y'.addShift 0 β, Z'.addShift 0 γ])
      (by simp [stagesWord, TowerStage.addShift])
      (by simp [stagesHShift, TowerStage.addShift])
      (by simp [stagesQShift, TowerStage.qShift, TowerStage.addShift]; omega)
    obtain ⟨T, hT⟩ := exists_isLift GT (hS := hS) (hS' := hR) eS eR hd'
      (towerAfter_post (eS ▸ hS) hd' hW)
    obtain ⟨T', hT'⟩ := exists_isLift GT (hS := hS') (hS' := hR') eS' eR' hd'
      (towerAfter_post (eS' ▸ hS') hd' hW)
    obtain ⟨g, hg⟩ := exists_isLift G (hS := hR) (hS' := hR')
      (pre := P' ++ ([X'.addShift 0 α, Y'.addShift 0 β, Z'.addShift 0 γ] ++ mid)) (post := U)
      (by rw [eR]; simp) (by rw [eR']; simp)
      (by rw [← hA]; apply towerAfter_congr_stagesWord; simp [stagesWord, TowerStage.addShift]) hU
    rw [hP'] at hT hT'
    rw [show (P' ++ ([X'.addShift 0 α, Y'.addShift 0 β, Z'.addShift 0 γ] ++ mid)).length = pos by
      simp at hlA ⊢; omega] at hg
    exact ⟨T, T', g, ⟨_, _, _, _, hW, hW', GT, rfl, rfl, hGT, hT⟩,
      ⟨_, _, _, _, hW, hW', GT, rfl, rfl, hGT, hT'⟩,
      ⟨_, _, _, _, hB, hB', G, hlB, hlB', hfree, hG, hg⟩,
      (hT.comm_shift hg hGl hT' (by simp) (by simp; omega)).symm⟩

end FoamCat

end

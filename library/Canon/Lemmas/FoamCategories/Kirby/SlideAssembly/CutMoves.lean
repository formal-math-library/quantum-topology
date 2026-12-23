/-
Moves of a tower in the tower cut at a level.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.StraightHops
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PieceSquares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains

/-!
# Moves in cut towers

A cut replaces one junction by three stages, two of them straight, through an isomorphism of
windows.  A map of three stages whose classes are free on it is such a map after the cut as well:
away from the cut it is the same map, and next to it the two straight stages may be left out of
the window, as putting straight stages beside some stages is bijective on their maps.

## Main definitions

* `FoamCat.IsFreeLift`: lifts of maps of windows that span the maps there.

## Main results

* `FoamCat.IsFreeLift.conj`: conjugates by isomorphisms of the windows.
* `FoamCat.IsFreeLift.dropAbove`, `FoamCat.IsFreeLift.dropBelow`: straight stages left out.
* `FoamCat.IsFreeLift.exists_cut_away`, `FoamCat.IsFreeLift.exists_cut_below`,
  `FoamCat.IsFreeLift.exists_cut_above`: **moves of cut towers**.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b pos p l l' : ℕ} {S S' R R' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {hR : towerAfter n R = b}
  {hR' : towerAfter n R' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- Free maps carried through a bijection that respects scalars. -/
theorem hasFreeHom_of_bijective {x y x' y' : ℕ} {X Y : (⟨x⟩ : TangleBicat k) ⟶ ⟨y⟩}
    {X' Y' : (⟨x'⟩ : TangleBicat k) ⟶ ⟨y'⟩} {φ : (X ⟶ Y) → (X' ⟶ Y')}
    (hb : Function.Bijective φ) (hsmul : ∀ (c : k) g, φ (c • g) = c • φ g)
    (h : HasFreeHom (k := k) X' Y') : HasFreeHom (k := k) X Y := by
  obtain ⟨D, hs, hf⟩ := h
  obtain ⟨D₀, rfl⟩ := hb.2 D
  have h0 : φ 0 = 0 := by
    have := hsmul 0 0
    rwa [zero_smul, zero_smul] at this
  exact ⟨D₀, fun g => (hs (φ g)).imp fun c hc => hb.1 (hc.trans (hsmul c D₀).symm),
    fun c hc => hf c ((hsmul c D₀).symm.trans ((congrArg φ hc).trans h0))⟩

/-- `f` is the lift at `pos` of a map of windows of `l` stages that is not zero and on which the
maps there are free. -/
def IsFreeLift (pos l : ℕ) (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (m c : ℕ) (B B' : List TowerStage) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (G : towerArrow k m B hB ⟶ towerArrow k m B' hB'), B.length = l ∧ B'.length = l ∧
      HasFreeHom (k := k) (towerArrow k m B hB) (towerArrow k m B' hB') ∧ G ≠ 0 ∧ IsLift pos G f

namespace IsFreeLift

/-- Renaming the towers. -/
theorem conj_eqToHom (h : IsFreeLift pos l f) (e : R = S) (e' : S' = R') :
    IsFreeLift pos l (eqToHom (towerArrow_congr e hR hS) ≫ f ≫
      eqToHom (towerArrow_congr e' hS' hR')) := by
  subst e e'
  simpa using h

/-- **Conjugates by isomorphisms of the windows.** -/
theorem conj (h : IsFreeLift pos l f) {C : towerArrow k n S hS ⟶ towerArrow k n R hR}
    {C₀ : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'} [IsIso C]
    (hC : IsWindowIso pos l l' C) (hC₀ : IsWindowIso pos l l' C₀) :
    IsFreeLift pos l' (inv C ≫ f ≫ C₀) := by
  obtain ⟨m, c, B, B', hB, hB', G, hlB, hlB', hfree, hG, hlift⟩ := h
  obtain ⟨m₁, c₁, J, W, hJ, hW, A, hlJ, hlW, hA, hliftC⟩ := hC
  obtain ⟨m₂, c₂, J', W', hJ', hW', A', hlJ', hlW', hA', hliftC₀⟩ := hC₀
  obtain ⟨pre, post, hpre, -, eS, eS', hlp, -⟩ := id hlift
  obtain ⟨P₁, Q₁, hP₁, -, eS₁, -, hlP₁, -⟩ := id hliftC
  obtain ⟨P₂, Q₂, hP₂, -, eS₂, -, hlP₂, -⟩ := id hliftC₀
  obtain ⟨rfl, e₁⟩ := List.append_inj (eS.symm.trans eS₁) (hlp.trans hlP₁.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (hlB.trans hlJ.symm)
  obtain ⟨rfl, e₂⟩ := List.append_inj (eS'.symm.trans eS₂) (hlp.trans hlP₂.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₂ (hlB'.trans hlJ'.symm)
  obtain rfl : m = m₁ := hpre.symm.trans hP₁
  obtain rfl : m = m₂ := hpre.symm.trans hP₂
  obtain rfl : c = c₁ := hB.symm.trans hJ
  obtain rfl : c = c₂ := hB'.symm.trans hJ'
  refine ⟨m, c, W, W', hW, hW', inv A ≫ G ≫ A', hlW, hlW', ?_, fun h0 => hG ?_,
    hliftC.inv.comp (hlift.comp hliftC₀)⟩
  · refine hasFreeHom_of_bijective (φ := fun g => A ≫ g ≫ inv A') ?_ (fun s g => by simp) hfree
    exact ((asIso A).symm.homCongr (asIso A').symm).bijective
  · have := congrArg (fun g => A ≫ g ≫ inv A') h0
    simpa using this

/-- **Straight strands above left out of the window.** -/
theorem dropAbove (h : IsFreeLift pos (l + 1) f) {x y : ℤ}
    {pre B B' post : List TowerStage} (eS : S = pre ++ (B ++ straightStage x y :: post))
    (eS' : S' = pre ++ (B' ++ straightStage x y :: post)) (hl : pre.length = pos)
    (hlB : B.length = l) (hlB' : B'.length = l) : IsFreeLift pos l f := by
  obtain ⟨m, c, W, W', hW, hW', G, hlW, hlW', hfree, hG, hlift⟩ := h
  obtain ⟨P, Q, -, -, eT, eT', hlP, -⟩ := id hlift
  obtain ⟨rfl, e⟩ := List.append_inj (eS.symm.trans eT) (hl.trans hlP.symm)
  rw [show B ++ straightStage x y :: post = (B ++ [straightStage x y]) ++ post by simp] at e
  obtain ⟨rfl, rfl⟩ := List.append_inj e (by simp [hlB, hlW])
  have e' := List.append_cancel_left (eS'.symm.trans eT')
  rw [show B' ++ straightStage x y :: post = (B' ++ [straightStage x y]) ++ post by simp] at e'
  obtain rfl := List.append_cancel_right e'
  have hc : towerAfter c [straightStage x y] = c := rfl
  have drop : ∀ {A : List TowerStage}, towerAfter m (A ++ [straightStage x y]) = c →
      towerAfter m A = c := fun {A} h => by
    rw [towerAfter_append] at h
    exact h
  have hb := extendAbove_straight_bijective (k := k) x y hc (drop hW) (drop hW') hW hW'
  obtain ⟨g, rfl⟩ := hb.2 G
  refine ⟨m, c, B, B', drop hW, drop hW', g, hlB, hlB', ?_, fun h0 => hG ?_, ?_⟩
  · exact hasFreeHom_of_bijective hb (fun s g => extendAbove_smul _ _ _ _ _ _ s g) hfree
  · simp [h0, extendAbove]
  · exact hlift.of_extendAbove hc rfl rfl (by simp)

/-- **Straight strands below left out of the window.** -/
theorem dropBelow (h : IsFreeLift pos (l + 1) f) {x y : ℤ}
    {pre B B' post : List TowerStage} (eS : S = pre ++ (straightStage x y :: (B ++ post)))
    (eS' : S' = pre ++ (straightStage x y :: (B' ++ post))) (hl : pre.length = pos)
    (hlB : B.length = l) (hlB' : B'.length = l) : IsFreeLift (pos + 1) l f := by
  obtain ⟨m, c, W, W', hW, hW', G, hlW, hlW', hfree, hG, hlift⟩ := h
  obtain ⟨P, Q, -, -, eT, eT', hlP, -⟩ := id hlift
  obtain ⟨rfl, e⟩ := List.append_inj (eS.symm.trans eT) (hl.trans hlP.symm)
  rw [← List.cons_append] at e
  obtain ⟨rfl, rfl⟩ := List.append_inj e (by simp [hlB, hlW])
  have e' := List.append_cancel_left (eS'.symm.trans eT')
  rw [← List.cons_append] at e'
  obtain rfl := List.append_cancel_right e'
  have hm : towerAfter m [straightStage x y] = m := rfl
  have drop : ∀ {A : List TowerStage}, towerAfter m (straightStage x y :: A) = c →
      towerAfter m A = c := fun {A} h => by
    rw [towerAfter_stage_cons] at h
    exact h
  have hb := extendBelow_straight_bijective (k := k) x y hm (drop hW) (drop hW') hW hW'
  obtain ⟨g, rfl⟩ := hb.2 G
  refine ⟨m, c, B, B', drop hW, drop hW', g, hlB, hlB', ?_, fun h0 => hG ?_, ?_⟩
  · exact hasFreeHom_of_bijective hb (fun s g => extendBelow_smul _ _ _ _ _ _ s g) hfree
  · simp [h0, extendBelow]
  · exact hlift.of_extendBelow hm rfl rfl (by simp)

variable {C : towerArrow k n S hS ⟶ towerArrow k n R hR}

/-- **A move away from the cut** is the same move of the cut towers. -/
theorem exists_cut_away {pos' : ℕ} (h : IsFreeLift pos 3 f) (hC : IsWindowIso p 1 3 C)
    {A B B' Q A' Q' : List TowerStage} (eS : S = A ++ (B ++ Q)) (eS' : S' = A ++ (B' ++ Q))
    (eR : R = A' ++ (B ++ Q')) (eR' : R' = A' ++ (B' ++ Q'))
    (hlA : A.length = pos) (hlA' : A'.length = pos') (hlB : B.length = 3) (hlB' : B'.length = 3)
    (hp : pos + 3 ≤ p ∧ pos' = pos ∨ p + 1 ≤ pos ∧ pos' = pos + 2) :
    ∃ (C₁ : towerArrow k n S' hS' ⟶ towerArrow k n R' hR')
      (ψ : towerArrow k n R hR ⟶ towerArrow k n R' hR'),
      IsWindowIso p 1 3 C₁ ∧ IsFreeLift pos' 3 ψ ∧ f ≫ C₁ = C ≫ ψ := by
  obtain ⟨m, c, B₀, B₀', hB, hB', G, hlB₀, hlB₀', hfree, hG, hf⟩ := h
  obtain ⟨mC, cC, J, W, hJ, hW, GC, hlJ, hlW, hGC, hlC⟩ := hC
  obtain ⟨A₀, Q₀, hA, hQ, eT, eT', hlA₀, -⟩ := id hf
  obtain ⟨rfl, e⟩ := List.append_inj (eS.symm.trans eT) (hlA.trans hlA₀.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e (hlB.trans hlB₀.symm)
  obtain rfl : B' = B₀' := List.append_cancel_right
    (List.append_cancel_left (eS'.symm.trans eT'))
  obtain ⟨P, QC, hP, hQC, eSC, eRC, hlP, -⟩ := id hlC
  rcases hp with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
  · -- the move is below the cut
    obtain ⟨mid, rfl, rfl⟩ := exists_cut_below (eS.symm.trans eSC) (by omega)
    have e₂ : A' ++ (B ++ Q') = A ++ (B ++ (mid ++ (W ++ QC))) :=
      eR.symm.trans (eRC.trans (by simp))
    obtain ⟨rfl, rfl⟩ := cut_unique e₂ (by omega)
    have hpre : towerAfter n (A' ++ (B' ++ mid)) = mC := by
      rw [← hP, towerAfter_append, hA, towerAfter_append, hB']
      conv_rhs => rw [towerAfter_append, hA, towerAfter_append, hB]
    obtain ⟨C₁, hC₁⟩ := exists_isLift GC (hS := hS') (hS' := hR') (pre := A' ++ (B' ++ mid))
      (post := QC) (by rw [eS']; simp) (by rw [eR']; simp) hpre hQC
    obtain ⟨ψ, hψ⟩ := exists_isLift G (hS := hR) (hS' := hR') eR eR' hA
      (by have := hR; rwa [eR, towerAfter_append, hA, towerAfter_append, hB] at this)
    rw [hlA'] at hψ
    rw [show (A' ++ (B' ++ mid)).length = p by simp at hlP ⊢; omega] at hC₁
    exact ⟨C₁, ψ, ⟨_, _, _, _, hJ, hW, GC, hlJ, hlW, hGC, hC₁⟩,
      ⟨_, _, _, _, hB, hB', G, hlB, hlB', hfree, hG, hψ⟩,
      hf.comm_shift hC₁ hlC hψ (by omega) (by omega)⟩
  · -- the move is above the cut
    obtain ⟨mid, rfl, rfl⟩ := exists_cut_above (P := P ++ J) (Y := QC)
      (eS.symm.trans (eSC.trans (List.append_assoc _ _ _).symm)) (by simp; omega)
    have e₂ : A' ++ (B ++ Q') = (P ++ (W ++ mid)) ++ (B ++ Q) :=
      eR.symm.trans (eRC.trans (by simp))
    obtain ⟨rfl, rfl⟩ := cut_unique e₂ (by simp at hlA ⊢; omega)
    have hpost : towerAfter cC (mid ++ (B' ++ Q')) = b := by
      have := hS'
      rwa [eS', List.append_assoc, List.append_assoc, towerAfter_append, hP,
        towerAfter_append, hJ] at this
    have hA' : towerAfter n (P ++ (W ++ mid)) = m := by
      rw [← hA, towerAfter_append, hP, towerAfter_append, hW]
      conv_rhs => rw [List.append_assoc, towerAfter_append, hP, towerAfter_append, hJ]
    obtain ⟨C₁, hC₁⟩ := exists_isLift GC (hS := hS') (hS' := hR') (pre := P)
      (post := mid ++ (B' ++ Q')) (by rw [eS']; simp) (by rw [eR']; simp) hP hpost
    obtain ⟨ψ, hψ⟩ := exists_isLift G (hS := hR) (hS' := hR') eR eR' hA' hQ
    rw [hlA'] at hψ
    rw [hlP] at hC₁
    exact ⟨C₁, ψ, ⟨_, _, _, _, hJ, hW, GC, hlJ, hlW, hGC, hC₁⟩,
      ⟨_, _, _, _, hB, hB', G, hlB, hlB', hfree, hG, hψ⟩,
      (hlC.comm_shift hψ hf hC₁ (by omega) (by omega)).symm⟩

variable {C₀ : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'} {x y x' y' : ℤ}

/-- **A move below the junction of the cut**, with the two straight stages of the cut left
out. -/
theorem exists_cut_below (h : IsFreeLift pos 3 f) (hp : pos + 2 = p)
    (hC : IsWindowIso p 1 3 C) (hC₀ : IsWindowIso p 1 3 C₀)
    {A D D' Q : List TowerStage}
    (eR : R = A ++ (D ++ straightStage x y :: straightStage x' y' :: Q))
    (eR' : R' = A ++ (D' ++ straightStage x y :: straightStage x' y' :: Q))
    (hlA : A.length = pos) (hlD : D.length = 3) (hlD' : D'.length = 3) :
    ∃ ψ : towerArrow k n R hR ⟶ towerArrow k n R' hR',
      IsFreeLift pos 3 ψ ∧ f ≫ C₀ = C ≫ ψ := by
  have hl : pos + 3 ≤ S.length ∧ pos + 3 ≤ S'.length := by
    obtain ⟨_, _, B, B', _, _, _, e, e', -, -, hlift⟩ := h
    obtain ⟨_, _, -, -, eS, eS', rfl, -⟩ := hlift
    constructor <;> simp [eS, eS'] <;> omega
  have := hC.isIso
  refine ⟨inv C ≫ f ≫ C₀, ?_, by simp⟩
  have h₅ := h.conj (hC.widen (lo := pos) (L := 3) (L' := 5) (by omega) (by omega) hl.1 (by omega))
    (hC₀.widen (lo := pos) (L := 3) (L' := 5) (by omega) (by omega) hl.2 (by omega))
  have h₄ : IsFreeLift pos 4 (inv C ≫ f ≫ C₀) :=
    h₅.dropAbove (B := D ++ [straightStage x y]) (B' := D' ++ [straightStage x y]) (x := x')
      (y := y') (post := Q) (by simp [eR]) (by simp [eR']) hlA (by simp [hlD]) (by simp [hlD'])
  exact h₄.dropAbove eR eR' hlA hlD hlD'

/-- **A move above the junction of the cut**, with the two straight stages of the cut left
out. -/
theorem exists_cut_above (h : IsFreeLift p 3 f)
    (hC : IsWindowIso p 1 3 C) (hC₀ : IsWindowIso p 1 3 C₀)
    {A D D' Q : List TowerStage}
    (eR : R = A ++ (straightStage x y :: straightStage x' y' :: (D ++ Q)))
    (eR' : R' = A ++ (straightStage x y :: straightStage x' y' :: (D' ++ Q)))
    (hlA : A.length = p) (hlD : D.length = 3) (hlD' : D'.length = 3) :
    ∃ ψ : towerArrow k n R hR ⟶ towerArrow k n R' hR',
      IsFreeLift (p + 2) 3 ψ ∧ f ≫ C₀ = C ≫ ψ := by
  have hl : p + 3 ≤ S.length ∧ p + 3 ≤ S'.length := by
    obtain ⟨_, _, B, B', _, _, _, e, e', -, -, hlift⟩ := h
    obtain ⟨_, _, -, -, eS, eS', rfl, -⟩ := hlift
    constructor <;> simp [eS, eS'] <;> omega
  have := hC.isIso
  refine ⟨inv C ≫ f ≫ C₀, ?_, by simp⟩
  have h₅ := h.conj (hC.widen (lo := p) (L := 3) (L' := 5) le_rfl (by omega) hl.1 (by omega))
    (hC₀.widen (lo := p) (L := 3) (L' := 5) le_rfl (by omega) hl.2 (by omega))
  have h₄ : IsFreeLift (p + 1) 4 (inv C ≫ f ≫ C₀) :=
    h₅.dropBelow (B := straightStage x' y' :: D) (B' := straightStage x' y' :: D') (x := x)
      (y := y) (post := Q) (by simp [eR]) (by simp [eR']) hlA (by simp [hlD]) (by simp [hlD'])
  exact h₄.dropBelow (pre := A ++ [straightStage x y]) (x := x') (y := y') (post := Q)
    (by simp [eR]) (by simp [eR'])
    (by simp [hlA]) hlD hlD'

end IsFreeLift

end FoamCat

end

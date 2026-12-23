/-
Free windows of cuts, and steps off a site across them.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.FreeWindows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherCuts

/-!
# Steps across cuts

Where the maps of a window are free on one, its isomorphisms from a given window agree up to
units, and so do free maps between given windows.  So the square of a step and the cuts of a
junction at its two states commutes up to a unit, whether the step is away from the junction or
next to it.  Off a site the three stages of a word that closes no circle are such a window, and
with the straight word they cut the junction.

## Main definitions

* `FoamCat.HasFreeWindow`: a window on which the maps are free on one.

## Main results

* `FoamCat.IsFreeLift.eqUpToUnit`, `FoamCat.HasFreeWindow.eqUpToUnit`: uniqueness up to units.
* `FoamCat.IsFreeLift.eqUpToUnit_cut`: **the square of a step and two cuts**.
* `FoamCat.IsOffSite.hasFreeWindow`, `FoamCat.IsOffSite.exists_straightCut`: off a site.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b pos pos' p l l' : ℕ} {S S' R R' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {hR : towerAfter n R = b}
  {hR' : towerAfter n R' = b}
  {f g : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- **Free maps between two windows agree up to units.** -/
theorem IsFreeLift.eqUpToUnit (hf : IsFreeLift pos l f) (hg : IsFreeLift pos l g) :
    EqUpToUnit k f g := by
  obtain ⟨m, c, B, B', hB, hB', G, hlB, hlB', hfree, hG, hlf⟩ := hf
  obtain ⟨m₁, c₁, D, D', hD, hD', G₁, hlD, hlD', -, hG₁, hlg⟩ := hg
  obtain ⟨P, Q, hP, -, eS, eS', hlP, -⟩ := id hlf
  obtain ⟨P₁, Q₁, hP₁, -, eS₁, eS₁', hlP₁, -⟩ := id hlg
  obtain ⟨rfl, e⟩ := List.append_inj (eS.symm.trans eS₁) (hlP.trans hlP₁.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e (hlB.trans hlD.symm)
  obtain rfl : B' = D' :=
    List.append_cancel_right (List.append_cancel_left (eS'.symm.trans eS₁'))
  obtain rfl : m = m₁ := hP.symm.trans hP₁
  obtain rfl : c = c₁ := hB.symm.trans hD
  exact hlf.eqUpToUnit hlg (hfree.eqUpToUnit hG hG₁)

variable (k) in
/-- **The maps of the window** of `l` stages at `pos` in the tower `S` are free on one. -/
def HasFreeWindow (n pos l : ℕ) (S : List TowerStage) : Prop :=
  ∃ (pre B post : List TowerStage) (m c : ℕ) (hB : towerAfter m B = c),
    S = pre ++ (B ++ post) ∧ pre.length = pos ∧ B.length = l ∧ towerAfter n pre = m ∧
      HasFreeHom (k := k) (towerArrow k m B hB) (towerArrow k m B hB)

namespace HasFreeWindow

/-- An isomorphism of windows from a free window is a free map. -/
theorem isFreeLift (h : HasFreeWindow k n pos l S) (hf : IsWindowIso pos l l f) :
    IsFreeLift pos l f := by
  obtain ⟨pre, B, post, m, c, hB, e, hl, hlB, hpre, hfree⟩ := h
  exact hf.isFreeLift e hl hlB hpre hB hfree

/-- **Isomorphisms into a free window agree up to units.** -/
theorem eqUpToUnit (h : HasFreeWindow k n pos l' S') (hf : IsWindowIso pos l l' f)
    (hg : IsWindowIso pos l l' g) : EqUpToUnit k f g := by
  obtain ⟨pre, B, post, m, c, hB, e, hl, hlB, hpre, hfree⟩ := id h
  have := hg.isIso
  have key := (h.isFreeLift (hg.inv.comp hf)).eqUpToUnit
    (h.isFreeLift (IsWindowIso.refl e hl hlB hpre hB))
  simpa using key.comp_left g

end HasFreeWindow

/-- **The square of a step and two cuts.**  A free map `f` of three stages and one of the cut
towers at the same stages commute up to a unit with the cuts, if the window of the second cut is
free; for a step next to the junction the two stages of the cut between them are straight. -/
theorem IsFreeLift.eqUpToUnit_cut (hf : IsFreeLift pos 3 f)
    {C : towerArrow k n S hS ⟶ towerArrow k n R hR}
    {C' : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'}
    {F : towerArrow k n R hR ⟶ towerArrow k n R' hR'} (hF : IsFreeLift pos' 3 F)
    (hC : IsWindowIso p 1 3 C) (hC' : IsWindowIso p 1 3 C') (h' : HasFreeWindow k n p 3 R')
    (hp : pos + 3 ≤ p ∧ pos' = pos ∨ p + 1 ≤ pos ∧ pos' = pos + 2 ∨
      ∃ (x y x' y' : ℤ) (A Q : List TowerStage),
        R = A ++ (straightStage x y :: straightStage x' y' :: Q) ∧
          (pos + 2 = p ∧ pos' = pos ∧ A.length = pos + 3 ∨
            pos = p ∧ pos' = pos + 2 ∧ A.length = pos)) :
    EqUpToUnit k (f ≫ C') (C ≫ F) := by
  obtain ⟨m, c, B, B', hB, hB', G, hlB, hlB', -, -, hlf⟩ := id hf
  obtain ⟨P, Q, -, -, eS, eS', hlP, -⟩ := id hlf
  obtain ⟨m₁, c₁, D, D', hD, hD', G₁, hlD, hlD', -, -, hlF⟩ := id hF
  obtain ⟨P₁, Q₁, -, -, eR, eR', hlP₁, -⟩ := id hlF
  -- away from the junction
  have away : ∀ (hp : pos + 3 ≤ p ∧ pos' = pos ∨ p + 1 ≤ pos ∧ pos' = pos + 2)
      {A' Q' A₂ Q₂ : List TowerStage}, R = A' ++ (B ++ Q') → R' = A₂ ++ (B' ++ Q₂) →
      A'.length = pos' → A₂.length = pos' → EqUpToUnit k (f ≫ C') (C ≫ F) := by
    intro hp A' Q' A₂ Q₂ e e' hA hA₂
    obtain ⟨rfl, e₁⟩ := List.append_inj (eR.symm.trans e) (hlP₁.trans hA.symm)
    obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (hlD.trans hlB.symm)
    obtain ⟨rfl, e₂⟩ := List.append_inj (eR'.symm.trans e') (hlP₁.trans hA₂.symm)
    obtain ⟨rfl, -⟩ := List.append_inj e₂ (hlD'.trans hlB'.symm)
    obtain ⟨C₁, ψ, hC₁, hψ, hcomm⟩ :=
      hf.exists_cut_away hC eS eS' eR eR' hlP hlP₁ hlB hlB' hp
    have a := ((h'.eqUpToUnit hC' hC₁).comp_left f)
    have b := ((hψ.eqUpToUnit hF).comp_left C)
    rw [hcomm] at a
    exact a.trans b
  obtain ⟨mC, cC, J, W, hJ, hW, GC, hlJ, hlW, -, hlC⟩ := id hC
  obtain ⟨PC, QC, -, -, eSC, eRC, hlPC, -⟩ := id hlC
  obtain ⟨mC', cC', J', W', hJ', hW', GC', hlJ', hlW', -, hlC'⟩ := id hC'
  obtain ⟨PC', QC', -, -, eSC', eRC', hlPC', -⟩ := id hlC'
  rcases hp with ⟨hle, rfl⟩ | ⟨hle, rfl⟩ | ⟨x, y, x', y', A, Q₀, eA, hA⟩
  · obtain ⟨mid, rfl, -⟩ := FoamCat.exists_cut_below (eS.symm.trans eSC) (by omega)
    obtain ⟨mid', rfl, -⟩ := FoamCat.exists_cut_below (eS'.symm.trans eSC') (by omega)
    exact away (Or.inl ⟨hle, rfl⟩) (eRC.trans (by simp; rfl)) (eRC'.trans (by simp; rfl)) hlP hlP
  · obtain ⟨mid, e₁, rfl⟩ := FoamCat.exists_cut_above (P := PC ++ J) (Y := QC)
      (eS.symm.trans (eSC.trans (List.append_assoc _ _ _).symm)) (by simp; omega)
    obtain ⟨mid', e₀, rfl⟩ := FoamCat.exists_cut_above (P := PC' ++ J') (Y := QC')
      (eS'.symm.trans (eSC'.trans (List.append_assoc _ _ _).symm)) (by simp; omega)
    refine away (Or.inr ⟨hle, rfl⟩) (A' := PC ++ W ++ mid) (A₂ := PC' ++ W' ++ mid')
      (Q' := Q) (Q₂ := Q) (by rw [eRC]; simp) (by rw [eRC']; simp)
      (by have := congrArg List.length e₁; simp at this hlP ⊢; omega) ?_
    have := congrArg List.length e₀
    simp at this hlP ⊢
    omega
  · rcases hA with ⟨hpp, rfl, hA⟩ | ⟨rfl, rfl, hA⟩
    · obtain ⟨e₁, rfl⟩ : P₁ ++ D = A ∧ Q₁ = straightStage x y :: straightStage x' y' :: Q₀ :=
        List.append_inj (by rw [List.append_assoc]; exact eR.symm.trans eA) (by simp; omega)
      subst e₁
      obtain ⟨ψ, hψ, hcomm⟩ := hf.exists_cut_below hpp hC hC' eR eR' hlP₁ hlD hlD'
      rw [hcomm]
      exact (hψ.eqUpToUnit hF).comp_left C
    · obtain ⟨mid, e₁, e₂⟩ := FoamCat.exists_cut_above (eR.symm.trans eA) (by omega)
      rcases mid with _ | ⟨a, _ | ⟨a', _ | ⟨a'', mid⟩⟩⟩
      all_goals have hlen := congrArg List.length e₁
      all_goals simp at hlen
      all_goals try omega
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e₂
      obtain ⟨rfl, rfl, -⟩ := e₂
      subst e₁
      obtain ⟨ψ, hψ, hcomm⟩ := hf.exists_cut_above hC hC' (x := x) (y := y) (x' := x') (y' := y')
        (A := A) (Q := Q₁) (by rw [eR]; simp) (by rw [eR']; simp) hA hlD hlD'
      rw [hcomm]
      exact (hψ.eqUpToUnit hF).comp_left C

namespace IsOffSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {base : Option (Fin r) → ℕ}
  {j P₀ n₁ n₂ : ℕ} {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece}
  (h : IsOffSite u T.layers base j P₀ n₁ n₂ ν W)

include h

/-- **The stages of a word without circles are a free window.** -/
theorem hasFreeWindow (above : Bool) (q : ℕ → ℤ) (g g₀ : ℤ) {β : List PlanarPiece}
    (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β) (hc : IsCapsCups (n₁ + n₂) β) :
    HasFreeWindow k u.length (2 * j) 3
      (offSiteTower u T.layers base j P₀ ν W above q g g₀ β) := by
  obtain ⟨pre, post, m, c, hl, hpre, -, hw⟩ := h.exists_rowWindows q q fun _ _ => rfl
  obtain ⟨eb, win⟩ := hw above q (Or.inl rfl) g₀
  obtain ⟨hR, -, -⟩ := h.valid_rows above
  obtain ⟨hB, e⟩ := win g β hβ
  obtain ⟨-, -, D, hD⟩ := PassRows.exists_smoothings (k := k) hR hβ hc
  obtain ⟨p₁, p₂⟩ := hR.planar_rows n₁ n₂ n₁ n₂
  have pm := (p₁.append (hR.planar_middle hβ)).append p₂
  subst eb
  obtain rfl : (sideTops ((offSiteRows u T.layers base j P₀ ν W above).high n₁ n₂)).sum = c :=
    (towerAfter_planarWindow p₁ (hR.planar_middle hβ) p₂).symm.trans hB
  exact ⟨pre, _, post, _, _, hB, e, hl, rfl, hpre, hasFreeHom_planarWindow hB pm hD⟩

/-- **The straight word cuts the junction.** -/
theorem exists_straightCut (above : Bool) {L q : ℕ → ℤ} {g₀ w : ℤ}
    (hq : ∀ l, l ≠ j → L l = q l) (hj : L j = q j + g₀ + w) :
    ∃ C : h.stateArrow k L ⟶ h.offArrow k above q w g₀ (planar_nil (n₁ + n₂)),
      IsWindowIso (2 * j) 1 3 C := by
  obtain ⟨g₁, rfl⟩ : ∃ g₁, w = -g₁ := ⟨-w, (neg_neg w).symm⟩
  obtain ⟨e, hei, he⟩ := h.exists_collapse (k := k) above L g₁
  obtain ⟨pre, post, m, c, hl, hpre, -, hw⟩ := h.exists_rowWindows L L fun _ _ => rfl
  obtain ⟨-, win⟩ := hw above L (Or.inl rfl) g₁
  obtain ⟨hB, eS⟩ := win (-g₁) [] (planar_nil _)
  obtain ⟨hSt, G, hG, hle⟩ := he.exists_window hl hpre hB eS
  obtain ⟨φ, hφ, -⟩ := h.exists_transfer (k := k) above above hq
    (g₀ := g₁) (g₀₁ := g₀) (by omega)
  have he' : IsWindowIso (2 * j) 3 1 e := ⟨_, _, _, _, hB, hSt, G, rfl, rfl, hG, hle⟩
  exact ⟨inv e ≫ φ (-g₁) [] (planar_nil _), he'.inv.comp (hφ _ _ _)⟩

end IsOffSite

end FoamCat

end

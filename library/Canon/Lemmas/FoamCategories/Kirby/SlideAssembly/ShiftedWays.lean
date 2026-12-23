/-
Chains of straddled states at other shifts.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherWindows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledWay
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowShifts

/-!
# Ways at other shifts

The shifts of a straddled state may be shared out anew between the two junctions and the middle
stage at the cut.  A chain of steps and slides is then, through isomorphisms of these three
stages, a chain at the new shifts up to a unit: the slides lie away from the middle stage, and the
steps across the cut absorb the isomorphisms.

## Main results

* `FoamCat.TangleMarking.IsBandSite.IsStraddledChain.exists_reshift`: **chains at other shifts**.
* `FoamCat.TangleMarking.IsBandSite.exists_reshiftedDeath`: **rings dying at other shifts**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ}

/-- Two shifts of a tower with a middle stage that agree off the cut differ in three stages. -/
theorem middleTower_reshift {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {μ : ℕ × ℕ → ℕ} {P P' : ℕ → List (ℕ × List PlanarPiece)} {q q' s s' : ℕ → ℤ} {j : ℕ}
    (γ γ' : TowerStage) (hj : j ≤ ls.length) (hq : ∀ l < j, s l = q l)
    (hq' : ∀ l, j < l → s' l = q' l) :
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧
      middleTower ls base μ P q γ P' q' j =
        pre ++ ([stateStage ls base P q j, γ, stateStage ls base P' q' j] ++ post) ∧
      middleTower ls base μ P s γ' P' s' j =
        pre ++ ([(stateStage ls base P q j).addShift 0 (s j - q j), γ',
          (stateStage ls base P' q' j).addShift 0 (s' j - q' j)] ++ post) := by
  refine ⟨(List.range j).flatMap (stateLevel ls base μ P q),
    (ls[j]?).elim [] (fun l => [layerStage μ l j]) ++
      (List.range' (j + 1) (ls.length - j)).flatMap (stateLevel ls base μ P' q'),
    length_flatMap_stateLevel hj, ?_, ?_⟩
  all_goals
    rw [middleTower, take_stateTower hj, drop_stateTower hj,
      show ls.length + 1 - j = ls.length - j + 1 by omega, List.range'_succ, List.flatMap_cons]
  · simp [stateLevel]
  · rw [List.flatMap_congr fun l hl => stateLevel_congr rfl (hq l (List.mem_range.1 hl))
        fun _ => rfl,
      List.flatMap_congr fun l hl => stateLevel_congr rfl
        (hq' l (by have := (List.mem_range'_1.1 hl).1; omega)) fun _ => rfl]
    simp [stateLevel, stateStage, TowerStage.addShift, TowerStage.hShift, TowerStage.qShift,
      TowerStage.word, add_assoc, add_sub_cancel]
    rfl

namespace TangleMarking

variable {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ}

namespace IsBandSite

variable (h : M.IsBandSite m i a P₀) {q q' p p' : ℕ → ℤ} {g g' : ℤ} {β : List PlanarPiece}
  {hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
    (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β}
  (hq : ∀ l < (M.point i).1, p l = q l) (hq' : ∀ l, (M.point i).1 < l → p' l = q' l)
  (hd : q (M.point i).1 + g + q' (M.point i).1 = p (M.point i).1 + g' + p' (M.point i).1)

include h hq hq' hd

/-- **A slide at other shifts.** -/
theorem exists_slideReshift {x : ℕ} {hst : IsPassState (M.path i).length x true}
    {hst' : IsPassState (M.path i).length (x + 1) false}
    {w : h.straddledArrow k hst q q' g hβ ⟶ h.straddledArrow k hst' q q' g hβ}
    {w' : h.straddledArrow k hst p p' g' hβ ⟶ h.straddledArrow k hst' p p' g' hβ}
    (hw : IsFreeLift (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 w)
    (hw' : IsFreeLift (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 w') :
    ∃ (S : h.straddledArrow k hst q q' g hβ ⟶ h.straddledArrow k hst p p' g' hβ)
      (S' : h.straddledArrow k hst' q q' g hβ ⟶ h.straddledArrow k hst' p p' g' hβ),
      IsWindowIso (2 * (M.point i).1) 3 3 S ∧ IsWindowIso (2 * (M.point i).1) 3 3 S' ∧
        EqUpToUnit k (w ≫ S') (S ≫ w') := by
  obtain ⟨pre, post, hl, e₁, e₂⟩ := middleTower_reshift (base := cableBase m)
    (μ := M.reachedMultiplicity m i x) (P := M.straddleLower m i a x true)
    (P' := M.straddleUpper m i a x true) (0, g, (M.passRows m i a P₀ x true).middle β)
    (0, g', (M.passRows m i a P₀ x true).middle β) h.lt.le hq hq'
  obtain ⟨pre', post', hl', e₁', e₂'⟩ := middleTower_reshift (base := cableBase m)
    (μ := M.reachedMultiplicity m i (x + 1)) (P := M.straddleLower m i a (x + 1) false)
    (P' := M.straddleUpper m i a (x + 1) false) (0, g, (M.passRows m i a P₀ (x + 1) false).middle β)
    (0, g', (M.passRows m i a P₀ (x + 1) false).middle β) h.lt.le hq hq'
  obtain ⟨S, S', f, hS, hS', hf, e⟩ := hw.exists_reshift
    (α := p (M.point i).1 - q (M.point i).1) (β := g' - g)
    (γ := p' (M.point i).1 - q' (M.point i).1)
    (hR := h.towerAfter_straddledTower hst hβ p p' g')
    (hR' := h.towerAfter_straddledTower hst' hβ p p' g') (by omega) e₁ e₁' hl hl'
    (e₂.trans (by simp [TowerStage.addShift])) (e₂'.trans (by simp [TowerStage.addShift]))
    (by split <;> omega)
  exact ⟨S, S', hS, hS', (EqUpToUnit.of_eq e).trans ((hf.eqUpToUnit hw').comp_left S)⟩

/-- **A chain at other shifts**: through isomorphisms of the three stages at the cut it is the
chain at the new shifts up to a unit, whatever the first of them. -/
theorem IsStraddledChain.exists_reshift {hst : IsPassState (M.path i).length 1 false}
    {S : h.straddledArrow k hst q q' g hβ ⟶ h.straddledArrow k hst p p' g' hβ}
    (hS : IsWindowIso (2 * (M.point i).1) 3 3 S) :
    ∀ {y : ℕ} {hst' : IsPassState (M.path i).length y false}
      {χ : h.straddledArrow k hst q q' g hβ ⟶ h.straddledArrow k hst' q q' g hβ}
      {χ' : h.straddledArrow k hst p p' g' hβ ⟶ h.straddledArrow k hst' p p' g' hβ},
      h.IsStraddledChain k hβ y χ → h.IsStraddledChain k hβ y χ' →
      ∃ S' : h.straddledArrow k hst' q q' g hβ ⟶ h.straddledArrow k hst' p p' g' hβ,
        IsWindowIso (2 * (M.point i).1) 3 3 S' ∧ EqUpToUnit k (χ ≫ S') (S ≫ χ')
  | 0, _, _, _, hχ, _ => hχ.elim
  | 1, _, _, _, hχ, hχ' => by
    obtain rfl := hχ
    obtain rfl := hχ'
    exact ⟨S, hS, .of_eq (by simp)⟩
  | y + 2, _, _, _, ⟨_, _, ψ, t, w, hψ, _, ht, _, hw, rfl⟩,
      ⟨_, _, ψ', t', w', hψ', _, ht', _, hw', rfl⟩ => by
    obtain ⟨S₁, hS₁, e₁⟩ := exists_reshift hS (y := y + 1) hψ hψ'
    obtain ⟨S₂, S₃, hS₂, hS₃, e₂⟩ := h.exists_slideReshift hq hq' hd hw hw'
    have := hS₁.isIso
    have et : EqUpToUnit k (inv S₁ ≫ t ≫ S₂) t' :=
      ((ht.comp_iso hS₂).iso_comp hS₁.inv).eqUpToUnit ht'
    refine ⟨S₃, hS₃, ?_⟩
    have h₁ : EqUpToUnit k ((ψ ≫ t ≫ w) ≫ S₃) (ψ ≫ t ≫ S₂ ≫ w') := by
      simpa using (e₂.comp_left t).comp_left ψ
    have h₂ : EqUpToUnit k (ψ ≫ t ≫ S₂ ≫ w') ((ψ ≫ S₁) ≫ t' ≫ w') := by
      simpa using (et.comp_right w').comp_left (ψ ≫ S₁)
    exact h₁.trans (h₂.trans (by simpa using e₁.comp_right (t' ≫ w')))

omit hq hq' hd

/-- **A ring dying, at any shifts of the straddled states**: a map at the cut, a chain backwards,
a death in the window of the first segment and a change of the shifts at the cut. -/
theorem exists_reshiftedDeath {hn : M.IsSiteWord m i P₀ β} {W : List PlanarPiece}
    {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W}
    (hc : IsCapsCups h.siteWidth (M.ringWord m i a P₀ β))
    (lβ : HasLoops k (M.siteStrands m i) (β.map (PlanarPiece.move (M.siteOffset m i P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands m i) ((M.startWord m i a P₀ (M.ringWord m i a P₀ β)).map
      (PlanarPiece.move (M.siteOffset m i P₀))) 1)
    (lW : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      (W.map (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    (lW' : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      ((M.endWord m i a P₀ (M.ringWord m i a P₀ β)).map
        (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    {hst : IsPassState (M.path i).length 1 false}
    {hsL : IsPassState (M.path i).length (M.path i).length false}
    {s s' : ℕ → ℤ} {g₁ : ℤ} (hs : ∀ l < (M.point i).1, s l = q l)
    (hs' : ∀ l, (M.point i).1 < l → s' l = q' l)
    (hd : s (M.point i).1 + g₁ + s' (M.point i).1 =
      q (M.point i).1 + g + q' (M.point i).1 + 1)
    {f : h.update.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g hn}
    (hf : h.IsRingDeath hn (h.planar_ringWord hβ) hW f) :
    let up := M.runsUp (M.point i)
    let j := (M.point i).1
    ∃ (e : h.update.siteArrow k q q' g hW ⟶ h.straddledArrow k hsL s s' g₁ hβ)
      (χ : h.straddledArrow k hst s s' g₁ hβ ⟶ h.straddledArrow k hsL s s' g₁ hβ)
      (_ : IsIso χ)
      (d : h.straddledArrow k hst s s' g₁ hβ ⟶
        h.siteArrow k (startShift (!up) j (-1) s) (startShift up j (-1) s') g₁ hn)
      (σ : h.siteArrow k (startShift (!up) j (-1) s) (startShift up j (-1) s') g₁ hn ⟶
        h.siteArrow k q q' g hn),
      IsFreeLift (2 * j) 3 e ∧ h.IsStraddledChain k hβ (M.path i).length χ ∧
      IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 d ∧
      IsWindowIso (2 * j) 3 3 σ ∧ EqUpToUnit k f (e ≫ inv χ ≫ d ≫ σ) := by
  intro up j
  have hd' : s j + g₁ + s' j = q j + g + q' j + 1 := hd
  obtain ⟨e, χ, hχi, d, σ, he, hχ, hd₁, hσ, hf'⟩ :=
    h.exists_straddledDeath (hβ := hβ) (hst := hst) (hsL := hsL) hc lβ lβ' lW lW' hf
  obtain ⟨κ₀, hκ₀⟩ := h.exists_straddleIso (k := k) h.passStart s s' g₁ hβ
  obtain ⟨-, χ', -, -, hχ', -, -⟩ := h.exists_straddledChain (hβ := hβ) hc (hst := hst)
    (hst' := hsL) hκ₀ le_rfl (h.isWayChain_wayFamily k s s' g₁ _ (h.planar_ringWord hβ))
  have := IsStraddledChain.isIso h (hβ := hβ) hχ'
  -- the death at the new shifts
  obtain ⟨pre, post, hl, e₁, e₂⟩ := middleTower_reshift (base := cableBase m)
    (μ := M.reachedMultiplicity m i 1) (P := M.straddleLower m i a 1 false)
    (P' := M.straddleUpper m i a 1 false)
    (0, g + 1, (M.passRows m i a P₀ 1 false).middle β)
    (0, g₁, (M.passRows m i a P₀ 1 false).middle β) h.lt.le hs hs'
  obtain ⟨pre', post', hl', e₁', e₂'⟩ := middleTower_reshift (base := cableBase m)
    (μ := segmentBase T.layers m)
    (P := lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) j)
    (P' := upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) j)
    (q := startShift (!up) j (-1) q) (q' := startShift up j (-1) q')
    (s := startShift (!up) j (-1) s) (s' := startShift up j (-1) s')
    (0, g + 1, β.map (PlanarPiece.move (M.siteOffset m i P₀)))
    (0, g₁, β.map (PlanarPiece.move (M.siteOffset m i P₀))) h.lt.le
    (fun l hl => by cases up <;> simp [startShift, Function.update_of_ne (show l ≠ j from hl.ne),
      hs l hl])
    (fun l hl => by cases up <;> simp [startShift, Function.update_of_ne (show l ≠ j from hl.ne'),
      hs' l hl])
  obtain ⟨S, S', d', hS, hS', hd', ed⟩ := hd₁.exists_reshift (α := s j - q j)
    (β := g₁ - (g + 1)) (γ := s' j - q' j)
    (hR := h.towerAfter_straddledTower hst hβ s s' g₁)
    (hR' := h.towerAfter_siteTower (startShift (!up) j (-1) s) (startShift up j (-1) s') g₁ hn)
    (by omega) e₁ e₁' hl hl' (e₂.trans (by simp [TowerStage.addShift, j]))
    (e₂'.trans (by cases up <;> simp [TowerStage.addShift, startShift, j]))
    (by split <;> omega)
  have := hS.isIso
  have := hS'.isIso
  obtain ⟨S₁, hS₁, eχ⟩ := IsStraddledChain.exists_reshift h hs hs' (g := g + 1) (g' := g₁)
    (by omega) hS hχ hχ'
  have := hS₁.isIso
  refine ⟨e ≫ S₁, χ', inferInstance, d', inv S' ≫ σ, he.comp_iso hS₁, hχ', hd',
    hS'.inv.comp hσ, hf'.trans ?_⟩
  obtain ⟨c, hc'⟩ := eχ
  have key : inv χ = (c : k)⁻¹ • (S₁ ≫ inv χ' ≫ inv S) := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [Linear.comp_smul, reassoc_of% hc', Linear.smul_comp, smul_smul,
      inv_mul_cancel₀ c.ne_zero, one_smul]
    simp
  have ed' : d ≫ σ = S ≫ d' ≫ inv S' ≫ σ := by
    rw [← Category.assoc S, ← ed]
    simp
  refine ⟨c⁻¹, ?_⟩
  rw [key, Linear.smul_comp, Linear.comp_smul, ed']
  simp [Units.val_inv_eq_inv_val]

end IsBandSite

end TangleMarking

end FoamCat

end

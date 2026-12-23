/-
Dots of the stack of a site that agree behind a map of its middle stage.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteShares
import Canon.Lemmas.FoamCategories.Kirby.Invariance.StraightHops

/-!
# Dots of the stack before a map of the middle stage

The maps between two windows of straight stages around planar words, the degree being the
greatest, are the multiples of one map of the middle stage followed by a sharing of shifts.  So
two end dots of such a window agree before a map of the middle stage to a word on which their
points carry one dot: for a band and straight strands, the dots at the two ends of an arc of the
straight strands.

## Main results

* `FoamCat.windowEndDot_middle_eq`: in the window.
* `FoamCat.TangleMarking.IsBandSite.exists_isSiteDot`: dots of the stack exist.
* `FoamCat.TangleMarking.IsBandSite.IsSiteDot.comp_eq`: in the towers of a site.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- **End dots agree before a map of the middle stage**, where their points carry one dot after
it. -/
theorem windowEndDot_middle_eq {k : Type} [Field k] {n : ℕ} {w w₁ : List PlanarPiece}
    (hw : IsPlanarWord n n w) (hw₁ : IsPlanarWord n n w₁) {qx g qz rx g' rz g₁ : ℤ}
    (ht : IsTopPair (planarObj k hw g') (planarObj k hw₁ g₁)) {y y' : Fin (n + n)}
    (hy : ∀ z, stageDot (k := k) 0 z w₁ hw₁.after y = stageDot 0 z w₁ hw₁.after y')
    (e : rz + g' + rx = qz + g + qx + 2)
    (U : towerArrow k n [((0 : ℤ), g', w)] hw.after ⟶
      towerArrow k n [((0 : ℤ), g₁, w₁)] hw₁.after) :
    let E := extendBelow [straightStage 0 rx] (wordAfter_straight n)
      (towerAfter_upperPair 0 0 hw.after (wordAfter_straight n) g' rz)
      (towerAfter_upperPair 0 0 hw₁.after (wordAfter_straight n) g₁ rz)
      (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight n) hw.after
        (wordAfter_straight n) rx g' rz)
      (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight n) hw₁.after
        (wordAfter_straight n) rx g₁ rz)
      (extendAbove (B := [((0 : ℤ), g', w)]) (B' := [((0 : ℤ), g₁, w₁)]) [straightStage 0 rz]
        hw.after hw₁.after (wordAfter_straight n) _ _ U)
    windowEndDot (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight n) hw.after
        (wordAfter_straight n) (qx := qx) (qy := g) (qz := qz) y e ≫ E =
      windowEndDot (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight n) hw.after
        (wordAfter_straight n) y' e ≫ E := by
  intro E
  have leave : ∀ y, LeavesAt (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight n)
      hw.after (wordAfter_straight n) y y := fun y => by
    obtain ⟨z, rfl⟩ := (boundaryEquiv _ _).surjective y
    rcases z with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact leavesAt_strandAfter_below _ _ _ _ _ _ (show Fits _ [] from trivial) hz hz rfl
    · exact leavesAt_strandAfter_above _ _ _ _ _ _ (show Fits _ [] from trivial) hz hz rfl
  -- the middle dot and a sharing
  have split : ∀ y, windowEndDot (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight n)
      hw.after (wordAfter_straight n) (qx := qx) (qy := g) (qz := qz) y e =
      innerDot (0 : ℤ) 0 0 (wordAfter_straight n) hw.after (wordAfter_straight n) qx g qz y ≫
        (windowShareIso (0 : ℤ) 0 0 (wordAfter_straight n) hw.after (wordAfter_straight n)
          (show rz + g' + rx = qz + (g + 2) + qx by omega)).hom := fun y => by
    rw [(leave y).windowEndDot_eq, windowEndDot_share (qx' := qx) (qy' := g) (qz' := qz) _ _ _ _ _
      _ y _ e rfl (by omega), windowShareIso_self, Iso.refl_hom, Category.id_comp]
  let γ := g₁ + g - g'
  let R₁ := windowShareIso (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight n)
    hw₁.after (wordAfter_straight n) (qx := qx) (qy := γ + 2) (qz := qz) (rx := rx) (ry := g₁)
    (rz := rz) (by simp only [γ]; omega)
  have hlo := towerAfter_upperPair (w := w) (v := []) 0 0 hw.after (wordAfter_straight n) (g + 2) qz
  have hlo₁ := towerAfter_upperPair (w := w₁) (v := []) 0 0 hw₁.after (wordAfter_straight n)
    (γ + 2) qz
  obtain ⟨K, hK⟩ := (extendBelow_straight_bijective (k := k) (0 : ℤ) qx (wordAfter_straight n)
    hlo hlo₁
    (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight n) hw.after
      (wordAfter_straight n) qx (g + 2) qz)
    (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight n) hw₁.after
      (wordAfter_straight n) qx (γ + 2) qz)).2
    ((windowShareIso (0 : ℤ) 0 0 (wordAfter_straight n) hw.after (wordAfter_straight n)
      (show rz + g' + rx = qz + (g + 2) + qx by omega)).hom ≫ E ≫ R₁.inv)
  obtain ⟨V, rfl⟩ := (extendAbove_straight_bijective (k := k) (0 : ℤ) qz (wordAfter_straight n)
    (B := [((0 : ℤ), g + 2, w)]) (B' := [((0 : ℤ), γ + 2, w₁)]) hw.after hw₁.after hlo hlo₁).2 K
  have ht₀ : IsTopPair (planarObj k hw g) (planarObj k hw₁ γ) := by
    show g - γ = _
    rw [show g - γ = g' - g₁ by simp only [γ]; omega]
    exact ht
  have ht₂ : IsTopPair (planarObj k hw (g + 2)) (planarObj k hw₁ (γ + 2)) := by
    show g + 2 - (γ + 2) = _
    rw [show g + 2 - (γ + 2) = g' - g₁ by simp only [γ]; omega]
    exact ht
  obtain ⟨s, rfl⟩ := exists_eq_smul_topClass 0 ht₂ V
  have same : stageDot (k := k) 0 g w hw.after y ≫ (s • topClass 0 ht₂) =
      stageDot 0 g w hw.after y' ≫ (s • topClass 0 ht₂) := by
    rw [Linear.comp_smul, Linear.comp_smul, stageDot_topClass 0 ht₀ ht₂,
      stageDot_topClass 0 ht₀ ht₂, hy]
  have hE : (windowShareIso (k := k) (0 : ℤ) 0 0 (wordAfter_straight n) hw.after
      (wordAfter_straight n) (show rz + g' + rx = qz + (g + 2) + qx by omega)).hom ≫ E =
      extendBelow [straightStage 0 qx] (wordAfter_straight n) hlo hlo₁ _ _
        (extendAbove (B := [((0 : ℤ), g + 2, w)]) (B' := [((0 : ℤ), γ + 2, w₁)])
          [straightStage 0 qz] hw.after hw₁.after (wordAfter_straight n) hlo hlo₁
          (s • topClass 0 ht₂)) ≫ R₁.hom := by
    dsimp only at hK
    rw [← cancel_mono R₁.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hK.symm
  have fold : ∀ y, innerDot (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight n) hw.after
      (wordAfter_straight n) qx g qz y ≫
      extendBelow [straightStage 0 qx] (wordAfter_straight n) hlo hlo₁
        (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight n) hw.after
          (wordAfter_straight n) qx (g + 2) qz)
        (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight n) hw₁.after
          (wordAfter_straight n) qx (γ + 2) qz)
        (extendAbove (B := [((0 : ℤ), g + 2, w)]) (B' := [((0 : ℤ), γ + 2, w₁)])
          [straightStage 0 qz] hw.after hw₁.after (wordAfter_straight n) hlo hlo₁
          (s • topClass 0 ht₂)) =
      extendBelow [straightStage 0 qx] (wordAfter_straight n)
        (towerAfter_upperPair 0 0 hw.after (wordAfter_straight n) g qz) hlo₁
        (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight n) hw.after
          (wordAfter_straight n) qx g qz)
        (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight n) hw₁.after
          (wordAfter_straight n) qx (γ + 2) qz)
        (extendAbove (B := [((0 : ℤ), g, w)]) (B' := [((0 : ℤ), γ + 2, w₁)])
          [straightStage 0 qz] hw.after hw₁.after (wordAfter_straight n)
          (towerAfter_upperPair 0 0 hw.after (wordAfter_straight n) g qz) hlo₁
          (stageDot 0 g w hw.after y ≫ (s • topClass 0 ht₂))) := fun y =>
    (extendBelow_comp [straightStage 0 qx] (wordAfter_straight n) _ hlo hlo₁ _ _ _ _ _).trans
      (congrArg (extendBelow [straightStage 0 qx] (wordAfter_straight n) _ _ _ _)
        (extendAbove_comp (B := [((0 : ℤ), g, w)]) (B' := [((0 : ℤ), g + 2, w)])
          (B'' := [((0 : ℤ), γ + 2, w₁)]) [straightStage 0 qz] _ _ _ _ _ _ _ _ _))
  rw [split, split, Category.assoc, Category.assoc, hE]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R₁.hom) ((fold y).trans
    ((congrArg (fun f => extendBelow _ _ _ _ _ _ (extendAbove _ _ _ _ _ _ f)) same).trans
      (fold y').symm))).trans (Category.assoc _ _ _))

namespace TangleMarking.IsBandSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ} (h : M.IsBandSite m i a P₀)
  {q q' p p' : ℕ → ℤ} {g g' g₁ : ℤ} {β β₁ : List PlanarPiece}
  {hβ : M.IsSiteWord m i P₀ β} {hβ₁ : M.IsSiteWord m i P₀ β₁}

/-- **Dots of the stack exist** between shifts that agree off the level. -/
theorem exists_isSiteDot (hlo : ∀ l < (M.point i).1, q l = p l)
    (hhi : ∀ l, (M.point i).1 < l → q' l = p' l)
    (e : p' (M.point i).1 + g' + p (M.point i).1 = q' (M.point i).1 + g + q (M.point i).1 + 2)
    (y : Fin (M.siteStrands m i + M.siteStrands m i)) :
    ∃ D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ, h.IsSiteDot y D := by
  obtain ⟨pre, post, hl, hpre, hpost, eS, eS'⟩ := h.exists_shiftWindow hlo hhi
  obtain ⟨D, hD⟩ := exists_isLift
    (windowEndDot (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
      (wordAfter_straight _) y e)
    (hS := h.towerAfter_siteTower q q' g hβ) (hS' := h.towerAfter_siteTower p p' g' hβ)
    (eS g β) (eS' g' β) hpre hpost
  exact ⟨D, e, hl ▸ hD⟩

variable {h}

/-- **Dots of the stack agree before a map of the middle stage** to a word on which their points
carry one dot. -/
theorem IsSiteDot.comp_eq {y y' : Fin (M.siteStrands m i + M.siteStrands m i)}
    {D D' : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ} (hD : h.IsSiteDot y D)
    (hD' : h.IsSiteDot y' D') (ht : IsTopPair (planarObj k hβ g') (planarObj k hβ₁ g₁))
    (hy : ∀ z, stageDot (k := k) 0 z (β₁.map (PlanarPiece.move (M.siteOffset m i P₀))) hβ₁.after y =
      stageDot 0 z _ hβ₁.after y')
    {U : siteStage k g' hβ ⟶ siteStage k g₁ hβ₁}
    {F : h.siteArrow k p p' g' hβ ⟶ h.siteArrow k p p' g₁ hβ₁}
    (hF : IsLift (2 * (M.point i).1 + 1) U F) : D ≫ F = D' ≫ F := by
  obtain ⟨e, lD⟩ := hD
  obtain ⟨_, lD'⟩ := hD'
  obtain ⟨pre, post, hl, hpre, hpost, eS, -⟩ := h.exists_shiftWindow (q := p) (q' := p') (p := p)
    (p' := p') (fun _ _ => rfl) fun _ _ => rfl
  have key := windowEndDot_middle_eq hβ hβ₁ (qx := q (M.point i).1) (qz := q' (M.point i).1)
    (rx := p (M.point i).1) (rz := p' (M.point i).1) (g := g) ht hy e U
  obtain ⟨F', hF'⟩ := exists_isLift
    (extendBelow [straightStage 0 (p (M.point i).1)] (wordAfter_straight _)
      (towerAfter_upperPair 0 0 hβ.after (wordAfter_straight _) g' (p' (M.point i).1))
      (towerAfter_upperPair 0 0 hβ₁.after (wordAfter_straight _) g₁ (p' (M.point i).1))
      (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight _) hβ.after
        (wordAfter_straight _) (p (M.point i).1) g' (p' (M.point i).1))
      (towerAfter_triple (u := []) (v := []) 0 0 0 (wordAfter_straight _) hβ₁.after
        (wordAfter_straight _) (p (M.point i).1) g₁ (p' (M.point i).1))
      (extendAbove (B := [((0 : ℤ), g', β.map (PlanarPiece.move (M.siteOffset m i P₀)))])
        (B' := [((0 : ℤ), g₁, β₁.map (PlanarPiece.move (M.siteOffset m i P₀)))])
        [straightStage 0 (p' (M.point i).1)] hβ.after hβ₁.after (wordAfter_straight _) _ _ U))
    (hS := h.towerAfter_siteTower p p' g' hβ)
    (hS' := h.towerAfter_siteTower p p' g₁ hβ₁) (eS g' β) (eS g₁ β₁) hpre hpost
  rw [hl] at hF'
  have h₁ := IsLift.of_extendBelow (k := k) (P := [straightStage 0 (p (M.point i).1)])
    (B := [((0 : ℤ), g', β.map (PlanarPiece.move (M.siteOffset m i P₀))),
      (0, p' (M.point i).1, [])])
    (B' := [((0 : ℤ), g₁, β₁.map (PlanarPiece.move (M.siteOffset m i P₀))),
      (0, p' (M.point i).1, [])])
    (hB := towerAfter_upperPair 0 0 hβ.after (wordAfter_straight _) g' _)
    (hB' := towerAfter_upperPair 0 0 hβ₁.after (wordAfter_straight _) g₁ _)
    (g := extendAbove (B := [((0 : ℤ), g', β.map (PlanarPiece.move (M.siteOffset m i P₀)))])
      (B' := [((0 : ℤ), g₁, β₁.map (PlanarPiece.move (M.siteOffset m i P₀)))])
      [straightStage 0 (p' (M.point i).1)] hβ.after hβ₁.after (wordAfter_straight _) _ _ U)
    hF' (wordAfter_straight _) rfl rfl (by simp)
  have h₂ := IsLift.of_extendAbove (k := k) (U := [straightStage 0 (p' (M.point i).1)])
    (B := [((0 : ℤ), g', β.map (PlanarPiece.move (M.siteOffset m i P₀)))])
    (B' := [((0 : ℤ), g₁, β₁.map (PlanarPiece.move (M.siteOffset m i P₀)))])
    (hB := hβ.after) (hB' := hβ₁.after) (g := U) h₁ (wordAfter_straight _) rfl rfl (by simp)
  rw [hF.eq h₂]
  exact (key ▸ lD.comp hF').eq (lD'.comp hF')

end TangleMarking.IsBandSite

end FoamCat

end

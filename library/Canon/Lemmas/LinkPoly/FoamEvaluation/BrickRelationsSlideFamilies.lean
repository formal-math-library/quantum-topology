/-
Dual families pass through slides of brick webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSlide
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebLegs
import Canon.Lemmas.LinkPoly.FoamEvaluation.UnimodularRelation

/-!
# The slide relation

A slide changes the height at one brick, and every family goes by a step to the family of the slid
height that agrees with it away from that brick.  Every two pigments of which one moves have two
legs, so all these steps have degree zero, and the foams of the step match the colourings.

* `GlFoam.Brick.isStep_slideEquiv`, `GlFoam.Brick.eq_slideEquiv_of_isStep`: the steps of a slide.
* `GlFoam.Brick.stepEuler_slide`: their Euler characteristics vanish.
* `GlFoam.Brick.exists_matchesColourings_slide`: the foams of a slide match the colourings.
* `GlFoam.Brick.hasDualFamilies_slide`, `GlFoam.Brick.hasIntegralSplitting_slide`: the slide
  relation on dual families and on integral splittings.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Brick

open FoamBetween

variable {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {i j : ℤ}

/-- A family and the slid one differ by a step at the middle brick. -/
theorem isStep_slideEquiv (hc : CanSlide H i j) (h : HeightFamily H N) :
    IsStep (i, j + 1) h.1 (slideEquiv hc h).1 ∨ IsStep (i, j + 1) (slideEquiv hc h).1 h.1 := by
  have hoff : ∀ a r, r ≠ (i, j + 1) → (slideEquiv hc h).1 a r = h.1 a r := fun a r hr => by
    rw [slideEquiv_apply, copyValue_apply, if_neg hr]
  have hval : ∀ a, (slideEquiv hc h).1 a (i, j + 1) = h.1 a (i, j) := fun a => by
    rw [slideEquiv_apply, copyValue_apply, if_pos rfl]
  rcases (H (i, j) - H (i, j + 1)).sign_trichotomy with e | e | e
  rotate_left 2
  · refine Or.inr fun a => ⟨fun r hr => (hoff a r hr).symm, ?_⟩
    have := slid_sub_self_mem h i j a
    rw [e] at this
    rw [hval]
    omega
  all_goals
    refine Or.inl fun a => ⟨hoff a, ?_⟩
    have := slid_sub_self_mem h i j a
    rw [e] at this
    rw [hval]
    omega

/-- The steps of a slide only join a family with the slid one. -/
theorem eq_slideEquiv_of_isStep (hc : CanSlide H i j) {h : HeightFamily H N}
    {h' : HeightFamily (slid H i j) N}
    (hs : IsStep (i, j + 1) h.1 h'.1 ∨ IsStep (i, j + 1) h'.1 h.1) : h' = slideEquiv hc h := by
  refine Subtype.ext (funext fun a => Finsupp.ext fun r => ?_)
  have hoff : ∀ r, r ≠ (i, j + 1) → h'.1 a r = h.1 a r := fun r hr =>
    hs.elim (fun hs => (hs a).1 r hr) fun hs => ((hs a).1 r hr).symm
  rw [slideEquiv_apply, copyValue_apply]
  split_ifs with hr
  · subst hr
    have hlevel := h'.2.jump_eq_zero a (s := ((i, j + 1), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply])
    simp only [jump, leftBrick, rightBrick, show j + 1 - 1 = j by ring, sub_eq_zero] at hlevel
    rw [hlevel, hoff _ (by simp)]
  · exact hoff r hr

/-- The surfaces of the steps of a slide have Euler characteristic zero. -/
theorem stepEuler_slide (hc : CanSlide H i j) (h : HeightFamily H N) (a b : Fin N) :
    stepEuler (i, j + 1) h.1 (slideEquiv hc h).1 a b = 0 := by
  simp only [stepEuler, slideEquiv_apply, copyValue_apply, if_true]
  split_ifs with e
  · rfl
  · rw [h.legCount_slide hc e]
    rfl

/-- The foams of a slide that changes the height match the colourings. -/
theorem exists_matchesColourings_slide (hS : HasStepFoams N) (hc : CanSlide H i j)
    (hd : ¬ H (i, j) = H (i, j + 1)) :
    ∃ f g s e, MatchesColourings (N := N) (Γ := web H) (Γ' := web (slid H i j)) f g s e := by
  classical
  set m := (H (i, j) - H (i, j + 1)).natAbs
  have hm : 0 < m := by omega
  have hH : slid H i j = H + Finsupp.single (i, j + 1) (m : ℤ) ∨
      H = slid H i j + Finsupp.single (i, j + 1) (m : ℤ) := by
    rcases Int.natAbs_eq (H (i, j) - H (i, j + 1)) with e | e
    · exact Or.inl (congrArg (fun z => H + Finsupp.single (i, j + 1) z) e)
    · refine Or.inr ?_
      rw [slid, copyValue, show H (i, j) - H (i, j + 1) = -(m : ℤ) from e, add_assoc,
        ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, add_zero]
  obtain ⟨W, hW⟩ := hS H (slid H i j) (i, j + 1) m hm hH
  obtain ⟨W', hW'⟩ := hS (slid H i j) H (i, j + 1) m hm hH.symm
  have hoff : ∀ (h : HeightFamily H N) x r, r ≠ (i, j + 1) →
      (slideEquiv hc h).1 x r = h.1 x r := fun h x r hr => by
    rw [slideEquiv_apply, copyValue_apply, if_neg hr]
  obtain ⟨e, he⟩ : ∃ e : {γ // (web H).IsColouring (N := N) γ} ≃
      {γ // (web (slid H i j)).IsColouring (N := N) γ}, ∀ (h : HeightFamily H N) hh,
        (e ⟨familyColouring H h.1, hh⟩).1 = familyColouring (slid H i j) (slideEquiv hc h).1 :=
    ⟨(colouringEquiv H N).symm.trans ((slideEquiv hc).trans (colouringEquiv (slid H i j) N)),
      fun h hh => congrArg (fun h' => familyColouring (slid H i j) (slideEquiv hc h').1)
        ((colouringEquiv H N).symm_apply_apply h)⟩
  refine ⟨W 0, W' 0, 0, e, ?_, hW.isHomogeneous 0, hW'.isHomogeneous 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [moyEvaluation_slid hc, LaurentPolynomial.T_zero, one_mul]
  all_goals
    rintro ⟨γ, hγ⟩
    obtain ⟨h, rfl⟩ := exists_familyColouring_eq hγ
    have hs := isStep_slideEquiv hc h
    try rw [he h hγ]
  · intro hf hf'
    refine ⟨?_, ?_⟩
    · rw [hW.degree_eq 0 h _ hs hf hf']
      simp [stepEuler_slide hc h]
    · rw [hW'.degree_eq 0 _ h hs.symm hf' hf]
      simp only [stepEuler_comm (hoff h)]
      simp [stepEuler_slide hc h]
  · exact hW.exists_colouring h _ hs
  · exact hW'.exists_colouring _ h hs.symm
  · rintro ⟨γ', hγ'⟩ hne
    obtain ⟨h', rfl⟩ := exists_familyColouring_eq hγ'
    exact hW.colourMatrix_eq_zero 0 h h' fun hs' => hne (Subtype.ext ((congrArg
      (fun g => familyColouring (slid H i j) g.1) (eq_slideEquiv_of_isStep hc hs')).trans
        (he h hγ).symm))
  · rintro ⟨γ', hγ'⟩ hne
    obtain ⟨h', rfl⟩ := exists_familyColouring_eq hγ'
    exact hW'.colourMatrix_eq_zero 0 h' h fun hs' => hne (Subtype.ext ((congrArg
      (fun g => familyColouring (slid H i j) g.1) (eq_slideEquiv_of_isStep hc hs'.symm)).trans
        (he h hγ).symm))
  · intro hf hf' L _ φ hX
    obtain ⟨w, hw, hsq⟩ := hW.exists_weight h _ hs hf hf'
    obtain ⟨w', hw', hsq'⟩ := hW'.exists_weight _ h hs.symm hf' hf
    rw [hw 0, hw' 0, stepPower_zero, stepPower_zero, mul_one, mul_one]
    exact ⟨IsSpecialUnit.of_sq (specialValue_weight hX W hw).1
        (isSpecialUnit_webSquare hX hf) (isSpecialUnit_stepSquare hX _ _ _)
        (isSpecialUnit_webSquare hX hf') hsq,
      IsSpecialUnit.of_sq (specialValue_weight hX W' hw').1
        (isSpecialUnit_webSquare hX hf') (isSpecialUnit_stepSquare hX _ _ _)
        (isSpecialUnit_webSquare hX hf) hsq'⟩

/-- **The slide relation on dual families.** -/
theorem hasDualFamilies_slide (hS : HasStepFoams N) (hc : CanSlide H i j) :
    HasDualFamilies N (web H) ↔ HasDualFamilies N (web (slid H i j)) := by
  by_cases hd : H (i, j) = H (i, j + 1)
  · rw [slid, copyValue_eq_self hd.symm]
  obtain ⟨f, g, s, e, h⟩ := exists_matchesColourings_slide hS hc hd
  exact h.hasDualFamilies_iff

/-- **The slide relation on integral splittings.** -/
theorem hasIntegralSplitting_slide (hS : HasStepFoams N) (hc : CanSlide H i j) :
    HasIntegralSplitting N (web H) ↔ HasIntegralSplitting N (web (slid H i j)) := by
  by_cases hd : H (i, j) = H (i, j + 1)
  · rw [slid, copyValue_eq_self hd.symm]
  obtain ⟨f, g, s, e, h⟩ := exists_matchesColourings_slide hS hc hd
  exact h.hasIntegralSplitting_iff

end Brick

end GlFoam

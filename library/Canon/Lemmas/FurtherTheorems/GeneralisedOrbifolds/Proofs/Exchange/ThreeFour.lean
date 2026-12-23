/-
The balls of the pattern `{3, 4}` with any colours.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourMirror
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFour

/-!
# The balls of the pattern `{3, 4}` with any colours

Ten colours of triangles and five coupons that satisfy the identity of the pattern `{3, 4}` have
drawings in the ratio of that identity, in either sign.  The duals turned the other way are those
of the pivotal structure whose twist is the twist of the category.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasValue_threeFour`,
  `FurtherTheorems.GeneralisedOrbifolds.hasValue_threeFour_opposite`: the colours of the pattern.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.MoveBall

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The mirrored systems of the plan of `{3, 4}` are regular inside. -/
theorem isInnerRegular_threeFour_mirror (i : Bool) :
    ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).mirror.system false
      i).IsInnerRegular :=
  isInnerRegular_mirror_squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem
    (σ := true) (fun i _ hl w => det3_reslot_threeFour i hl w) i

/-- **The ball of `{3, 4}`.** -/
abbrev threeFourBall : PatternBall true {3, 4} :=
  planBall threeFour_places_mem true isInnerRegular_threeFour

/-- **The ball of `{3, 4}` in the opposite sign.** -/
abbrev threeFourBallMirror : PatternBall false {3, 4} :=
  planBallMirror threeFour_places_mem false isInnerRegular_threeFour_mirror

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [PivotalCategoryB C] {k : Type w} [Semiring k]
  [Linear k C] (hθ : TensorCat.IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality))
  {a b e f g q s t v z : C} {δ : k}

/-- **The colours of `{3, 4}`** from the identity of its coupons. -/
theorem hasValue_threeFour {t₁ : t ⊗ v ⟶ s ⊗ q} {t₂ : g ⊗ s ⟶ a ⊗ f} {t₃ : a ⊗ b ⟶ e ⊗ v}
    {u₁ : g ⊗ t ⟶ e ⊗ z} {u₂ : b ⊗ z ⟶ f ⊗ q}
    (hrel : (𝟙 (g ⊗ (t ⊗ (qᘁ : C))) ⊗≫
        ((g ⊗ t) ⊗ (qᘁ : C)) ◁ η_ v (vᘁ : C) ⊗≫
        (g ⊗ t) ◁ (β_ (qᘁ : C) v).hom ▷ (vᘁ : C) ⊗≫
        g ◁ t₁ ▷ ((qᘁ : C) ⊗ (vᘁ : C)) ⊗≫
        (g ⊗ s) ◁ @ExactPairing.evaluation C _ _ (qᘁ : C) q
            (leftDualPairing q) ▷ (vᘁ : C) ⊗≫
        t₂ ▷ (vᘁ : C) ⊗≫
        a ◁ (β_ f (vᘁ : C)).hom ⊗≫
        (a ⊗ (vᘁ : C)) ◁ η_ b (bᘁ : C) ▷ f ⊗≫
        a ◁ (β_ b (vᘁ : C)).inv ▷ ((bᘁ : C) ⊗ f) ⊗≫
        t₃ ▷ ((vᘁ : C) ⊗ ((bᘁ : C) ⊗ f)) ⊗≫
        e ◁ @ExactPairing.evaluation C _ _ (vᘁ : C) v
            (leftDualPairing v) ▷ ((bᘁ : C) ⊗ f) ⊗≫
        𝟙 (e ⊗ ((bᘁ : C) ⊗ f))) =
      δ • (𝟙 (g ⊗ (t ⊗ (qᘁ : C))) ⊗≫
        u₁ ▷ (qᘁ : C) ⊗≫
        e ◁ @ExactPairing.coevaluation C _ _ (bᘁ : C) b
            (leftDualPairing b) ▷ (z ⊗ (qᘁ : C)) ⊗≫
        (e ⊗ (bᘁ : C)) ◁ u₂ ▷ (qᘁ : C) ⊗≫
        (e ⊗ ((bᘁ : C) ⊗ f)) ◁ @ExactPairing.evaluation C _ _ (qᘁ : C) q
            (leftDualPairing q) ⊗≫
        𝟙 (e ⊗ ((bᘁ : C) ⊗ f)))) :
    threeFourBall.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₁, Arrow.mk t₃, Arrow.mk t₂, Arrow.mk u₁, Arrow.mk u₂] δ 1 := by
  obtain ⟨d, hd, hX, hg⟩ := exists_sideData
    (squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem) true
    (isMatching_triangleColours a b e f g q s t v z)
    (g := ![Arrow.mk t₁, Arrow.mk t₃, Arrow.mk t₂, Arrow.mk u₁, Arrow.mk u₂]) (by
      rintro (_ | _) l hl <;> fin_cases l <;>
        first | exact absurd hl (by decide) | exact ⟨rfl, rfl⟩)
  have hd' := isDrawable_threeFourPlan
  refine hasValue_plan hθ hd' threeFour_places_mem hd isOrdered_threeFourPlan
    isClear_threeFourPlan isInnerRegular_threeFour hX hg ?_
  rw [one_smul]
  have hgc : ∀ i l (hl : l ∈ sideSet ({3, 4} : Finset (Fin 5)) i), _ =
      Arrow.mk ((d i).coupon (slot hl)) :=
    fun i l hl => ((hg i (slot hl)).trans (by rw [missed_slot])).symm
  exact presentedVal_threeFourPlan (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (u₁ := u₁) (u₂ := u₂) _ _
    (PatternPlan.isRunning_cuts threeFour_places_mem hd')
    (PatternPlan.isRunning_cuts threeFour_places_mem hd') _ _
    (PatternPlan.seen_cuts threeFour_places_mem hd')
    (PatternPlan.seen_cuts threeFour_places_mem hd')
    (fun c => hX false c.1 c.2) (fun c => hX true c.1 c.2)
    (hgc false 3) (hgc false 4) (hgc true 0) (hgc true 2) (hgc true 1) hrel

/-- **The colours of `{3, 4}` in the opposite sign** from the identity of its coupons. -/
theorem hasValue_threeFour_opposite {t₁ : e ⊗ v ⟶ a ⊗ b} {t₂ : a ⊗ f ⟶ g ⊗ s}
    {t₃ : s ⊗ q ⟶ t ⊗ v} {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : e ⊗ z ⟶ g ⊗ t}
    (hrel : (𝟙 (e ⊗ ((bᘁ : C) ⊗ f)) ⊗≫
        e ◁ η_ v (vᘁ : C) ▷ ((bᘁ : C) ⊗ f) ⊗≫
        t₁ ▷ ((vᘁ : C) ⊗ ((bᘁ : C) ⊗ f)) ⊗≫
        a ◁ (β_ b (vᘁ : C)).hom ▷ ((bᘁ : C) ⊗ f) ⊗≫
        (a ⊗ (vᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (bᘁ : C) b
            (leftDualPairing b) ▷ f ⊗≫
        a ◁ (β_ f (vᘁ : C)).inv ⊗≫
        t₂ ▷ (vᘁ : C) ⊗≫
        (g ⊗ s) ◁ η_ q (qᘁ : C) ▷ (vᘁ : C) ⊗≫
        g ◁ t₃ ▷ ((qᘁ : C) ⊗ (vᘁ : C)) ⊗≫
        (g ⊗ t) ◁ (β_ (qᘁ : C) v).inv ▷ (vᘁ : C) ⊗≫
        ((g ⊗ t) ⊗ (qᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (vᘁ : C) v
            (leftDualPairing v) ⊗≫
        𝟙 (g ⊗ (t ⊗ (qᘁ : C)))) =
      δ • (𝟙 (e ⊗ ((bᘁ : C) ⊗ f)) ⊗≫
        (e ⊗ ((bᘁ : C) ⊗ f)) ◁ η_ q (qᘁ : C) ⊗≫
        (e ⊗ (bᘁ : C)) ◁ u₁ ▷ (qᘁ : C) ⊗≫
        e ◁ ε_ b (bᘁ : C) ▷ (z ⊗ (qᘁ : C)) ⊗≫
        u₂ ▷ (qᘁ : C) ⊗≫
        𝟙 (g ⊗ (t ⊗ (qᘁ : C))))) :
    threeFourBallMirror.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₃, Arrow.mk t₁, Arrow.mk t₂, Arrow.mk u₂, Arrow.mk u₁] δ 1 := by
  obtain ⟨d, hd, hX, hg⟩ := exists_sideData
    (squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).mirror false
    (isMatching_triangleColours a b e f g q s t v z)
    (g := ![Arrow.mk t₃, Arrow.mk t₁, Arrow.mk t₂, Arrow.mk u₂, Arrow.mk u₁]) (by
      rintro (_ | _) l hl <;> fin_cases l <;>
        first | exact absurd hl (by decide) | exact ⟨rfl, rfl⟩)
  have hreg' := isInnerRegular_threeFour_mirror
  have hd' := isDrawable_threeFourPlan
  refine hasValue_plan_mirror hθ (σ := true) hd' threeFour_places_mem hd isOrdered_threeFourPlan
    isClear_threeFourPlan isInnerRegular_threeFour hreg' hX hg ?_
  rw [one_smul]
  have h := isDrawnBy_data (d := withoutCoupons threeFour_places_mem d) hd' threeFour_places_mem hd
    isOrdered_threeFourPlan isClear_threeFourPlan isInnerRegular_threeFour
  refine presentedVal_threeFourPlan_mirror (k := k) _
    (PatternPlan.isRunning_cuts _ hd') (h true) (PatternPlan.seen_cuts _ hd') (hreg' true)
    (d true) (fun _ => rfl) (fun c => hX true c.1 c.2)
    (PatternPlan.isRunning_cuts _ hd') (h false) (PatternPlan.seen_cuts _ hd') (hreg' false)
    (d false) (fun _ => rfl) (fun c => hX false c.1 c.2)
    _ _ (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (u₁ := u₁) (u₂ := u₂) ?_ ?_ ?_ ?_ ?_ hrel
  all_goals
    refine ((hg _ _).trans ?_).symm
    first
      | rw [missed_threeLeg]; rfl
      | rw [missed_slot]; rfl

end FurtherTheorems.GeneralisedOrbifolds

end

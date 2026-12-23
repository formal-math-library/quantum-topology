/-
The balls of the pattern `{0, 1}` with any colours.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOne
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneMirror
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFour

/-!
# The balls of the pattern `{0, 1}` with any colours

Ten colours of triangles and five coupons that satisfy the identity of the pattern `{0, 1}` have
drawings in the ratio of that identity, in either sign.  The duals turned the other way are those
of the pivotal structure whose twist is the twist of the category.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasValue_zeroOne`,
  `FurtherTheorems.GeneralisedOrbifolds.hasValue_zeroOne_opposite`: the colours of the pattern.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.MoveBall
open DefectTQFT.MoveBall.PatternPlan (legAt missed_legAt)

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The systems of the plan of `{0, 1}` are regular inside. -/
theorem isInnerRegular_zeroOne (i : Bool) :
    ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true i).IsInnerRegular :=
  isInnerRegular_squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem true
    (fun i _ hl w => det3_reslot_zeroOne i hl w) i

/-- The mirrored systems of the plan of `{0, 1}` are regular inside. -/
theorem isInnerRegular_zeroOne_mirror (i : Bool) :
    ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).mirror.system false
      i).IsInnerRegular :=
  isInnerRegular_mirror_squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
    (σ := true) (fun i _ hl w => det3_reslot_zeroOne i hl w) i

/-- **The ball of `{0, 1}`.** -/
abbrev zeroOneBall : PatternBall true {0, 1} :=
  planBall zeroOne_places_mem true isInnerRegular_zeroOne

/-- **The ball of `{0, 1}` in the opposite sign.** -/
abbrev zeroOneBallMirror : PatternBall false {0, 1} :=
  planBallMirror zeroOne_places_mem false isInnerRegular_zeroOne_mirror

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [PivotalCategoryB C] {k : Type w} [Semiring k]
  [Linear k C] (hθ : TensorCat.IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality))
  {a b e f g q s t v z : C} {δ : k}

/-- **The colours of `{0, 1}`** from the identity of its coupons. -/
theorem hasValue_zeroOne {t₁ : e ⊗ z ⟶ g ⊗ t} {t₂ : g ⊗ s ⟶ a ⊗ f} {t₃ : f ⊗ q ⟶ b ⊗ z}
    {u₁ : s ⊗ q ⟶ t ⊗ v} {u₂ : e ⊗ v ⟶ a ⊗ b}
    (hrel : (𝟙 (e ⊗ ((tᘁ : C) ⊗ s)) ⊗≫
        (e ⊗ (tᘁ : C)) ◁ η_ z (zᘁ : C) ▷ s ⊗≫
        e ◁ (β_ z (tᘁ : C)).inv ▷ ((zᘁ : C) ⊗ s) ⊗≫
        t₁ ▷ ((tᘁ : C) ⊗ ((zᘁ : C) ⊗ s)) ⊗≫
        g ◁ @ExactPairing.evaluation C _ _ (tᘁ : C) t
            (leftDualPairing t) ▷ ((zᘁ : C) ⊗ s) ⊗≫
        g ◁ (β_ (zᘁ : C) s).hom ⊗≫
        t₂ ▷ (zᘁ : C) ⊗≫
        ((a ⊗ f) ⊗ (zᘁ : C)) ◁ η_ q (qᘁ : C) ⊗≫
        (a ⊗ f) ◁ (β_ (zᘁ : C) q).hom ▷ (qᘁ : C) ⊗≫
        a ◁ t₃ ▷ ((zᘁ : C) ⊗ (qᘁ : C)) ⊗≫
        (a ⊗ b) ◁ @ExactPairing.evaluation C _ _ (zᘁ : C) z
            (leftDualPairing z) ▷ (qᘁ : C) ⊗≫
        𝟙 (a ⊗ (b ⊗ (qᘁ : C)))) =
      δ • (𝟙 (e ⊗ ((tᘁ : C) ⊗ s)) ⊗≫
        (e ⊗ ((tᘁ : C) ⊗ s)) ◁ η_ q (qᘁ : C) ⊗≫
        (e ⊗ (tᘁ : C)) ◁ u₁ ▷ (qᘁ : C) ⊗≫
        e ◁ ε_ t (tᘁ : C) ▷ (v ⊗ (qᘁ : C)) ⊗≫
        u₂ ▷ (qᘁ : C) ⊗≫
        𝟙 (a ⊗ (b ⊗ (qᘁ : C))))) :
    zeroOneBall.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk u₁, Arrow.mk u₂, Arrow.mk t₂, Arrow.mk t₁, Arrow.mk t₃] δ 1 := by
  obtain ⟨d, hd, hX, hg⟩ := exists_sideData
    (squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem) true
    (isMatching_triangleColours a b e f g q s t v z)
    (g := ![Arrow.mk u₁, Arrow.mk u₂, Arrow.mk t₂, Arrow.mk t₁, Arrow.mk t₃]) (by
      rintro (_ | _) l hl <;> fin_cases l <;>
        first | exact absurd hl (by decide) | exact ⟨rfl, rfl⟩)
  refine hasValue_plan hθ isDrawable_zeroOnePlan zeroOne_places_mem hd isOrdered_zeroOnePlan
    isClear_zeroOnePlan isInnerRegular_zeroOne hX hg ?_
  rw [one_smul]
  have h := isDrawnBy_data isDrawable_zeroOnePlan zeroOne_places_mem hd isOrdered_zeroOnePlan
    isClear_zeroOnePlan isInnerRegular_zeroOne
  have hcol : ∀ i c, (d i).obj c =
      triangleColours a b e f g q s t v z (missed {0, 1} i c.1) c.2 := fun i c => hX i c.1 c.2
  have hobj : ∀ i l (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i) j,
      (d i).obj ((legAt zeroOne_places_mem true hl 0).1, j) =
        triangleColours a b e f g q s t v z l j := fun i l hl j =>
    (hX i _ j).trans (by rw [missed_legAt])
  have hgc : ∀ i l (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i), _ =
      Arrow.mk ((d i).coupon (legAt zeroOne_places_mem true hl 0).1) :=
    fun i l hl => ((hg i _).trans (by rw [missed_legAt])).symm
  have w := word_zeroOnePair (h false) (hcol false)
  have w' := word_zeroOneThree (h true) (hcol true)
  refine SurgeryHQFT.zeroOne_presentedVal_opposite hθ _ _
    (isLevelled_zeroOneThree (h true)) (isLevelled_zeroOnePair (h false))
    (isRowChain_zeroOneThree (h true)) (isRowChain_zeroOnePair (h false))
    (w' 0) (w' 1) (w' 2) (w' 3) (w' 4) (w' 5) (w' 6) (w' 7) (w' 8) (w' 9) (w' 10)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (w 0) (w 1) (w 2) (w 3) (w 4) ?_ ?_ ?_ ?_
    hrel
  · exact hasSlabValue_zeroOneThree1 (h true) (windows_off_zeroOneSlab 0 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree2 (h true) (windows_off_zeroOneSlab 1 (by decide)) _
      (hgc true 3 _)
      (hobj true 3 _ 1) (hobj true 3 _ 3) (hobj true 3 _ 2) (hobj true 3 _ 0) _ _
  · exact hasSlabValue_zeroOneThree3 (h true) _ _
  · exact hasSlabValue_zeroOneThree4 (h true) (windows_off_zeroOneSlab 3 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree5 (h true) _ _
  · exact hasSlabValue_zeroOneThree6 (h true) (windows_off_zeroOneSlab 5 (by decide)) _
      (hgc true 2 _)
      (hobj true 2 _ 2) (hobj true 2 _ 0) (hobj true 2 _ 1) (hobj true 2 _ 3) _ _
  · exact hasSlabValue_zeroOneThree7 (h true) (windows_off_zeroOneSlab 6 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree8 (h true) _ _
  · exact hasSlabValue_zeroOneThree9 (h true) (windows_off_zeroOneSlab 8 (by decide)) _
      (hgc true 4 _)
      (hobj true 4 _ 2) (hobj true 4 _ 0) (hobj true 4 _ 1) (hobj true 4 _ 3) _ _
  · exact hasSlabValue_zeroOneThree10 (h true) (windows_off_zeroOneSlab 9 (by decide)) _ _
  · exact hasSlabValue_zeroOnePair_cup (h false) _ _ _
  · exact hasSlabValue_zeroOnePair_lower (h false) _ _
      (hgc false 0 _)
      (hobj false 0 _ 1) (hobj false 0 _ 3) (hobj false 0 _ 2) (hobj false 0 _ 0) _ _
  · exact hasSlabValue_zeroOnePair_cap (h false) _ _ _
  · exact hasSlabValue_zeroOnePair_upper (h false) _ _
      (hgc false 1 _)
      (hobj false 1 _ 2) (hobj false 1 _ 0) (hobj false 1 _ 1) (hobj false 1 _ 3) _ _

/-- **The colours of `{0, 1}` in the opposite sign** from the identity of its coupons. -/
theorem hasValue_zeroOne_opposite {t₁ : b ⊗ z ⟶ f ⊗ q} {t₂ : a ⊗ f ⟶ g ⊗ s} {t₃ : g ⊗ t ⟶ e ⊗ z}
    {u₁ : a ⊗ b ⟶ e ⊗ v} {u₂ : t ⊗ v ⟶ s ⊗ q}
    (hrel : (𝟙 (a ⊗ (b ⊗ (qᘁ : C))) ⊗≫
        (a ⊗ b) ◁ η_ z (zᘁ : C) ▷ (qᘁ : C) ⊗≫
        a ◁ t₁ ▷ ((zᘁ : C) ⊗ (qᘁ : C)) ⊗≫
        (a ⊗ f) ◁ (β_ (zᘁ : C) q).inv ▷ (qᘁ : C) ⊗≫
        ((a ⊗ f) ⊗ (zᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (qᘁ : C) q
            (leftDualPairing q) ⊗≫
        t₂ ▷ (zᘁ : C) ⊗≫
        g ◁ (β_ (zᘁ : C) s).inv ⊗≫
        g ◁ η_ t (tᘁ : C) ▷ ((zᘁ : C) ⊗ s) ⊗≫
        t₃ ▷ ((tᘁ : C) ⊗ ((zᘁ : C) ⊗ s)) ⊗≫
        e ◁ (β_ z (tᘁ : C)).hom ▷ ((zᘁ : C) ⊗ s) ⊗≫
        (e ⊗ (tᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (zᘁ : C) z
            (leftDualPairing z) ▷ s ⊗≫
        𝟙 (e ⊗ ((tᘁ : C) ⊗ s))) =
      δ • (𝟙 (a ⊗ (b ⊗ (qᘁ : C))) ⊗≫
        u₁ ▷ (qᘁ : C) ⊗≫
        e ◁ @ExactPairing.coevaluation C _ _ (tᘁ : C) t
            (leftDualPairing t) ▷ (v ⊗ (qᘁ : C)) ⊗≫
        (e ⊗ (tᘁ : C)) ◁ u₂ ▷ (qᘁ : C) ⊗≫
        ((e ⊗ (tᘁ : C)) ⊗ s) ◁ @ExactPairing.evaluation C _ _ (qᘁ : C) q
            (leftDualPairing q) ⊗≫
        𝟙 (e ⊗ ((tᘁ : C) ⊗ s)))) :
    zeroOneBallMirror.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk u₂, Arrow.mk u₁, Arrow.mk t₂, Arrow.mk t₃, Arrow.mk t₁] δ 1 := by
  obtain ⟨d', hd, hX, hg⟩ := exists_sideData
    (squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).mirror false
    (isMatching_triangleColours a b e f g q s t v z)
    (g := ![Arrow.mk u₂, Arrow.mk u₁, Arrow.mk t₂, Arrow.mk t₃, Arrow.mk t₁]) (by
      rintro (_ | _) l hl <;> fin_cases l <;>
        first | exact absurd hl (by decide) | exact ⟨rfl, rfl⟩)
  have hreg' := isInnerRegular_zeroOne_mirror
  refine hasValue_plan_mirror hθ (σ := true) isDrawable_zeroOnePlan zeroOne_places_mem hd
    isOrdered_zeroOnePlan isClear_zeroOnePlan isInnerRegular_zeroOne hreg' hX hg ?_
  rw [one_smul]
  have h := isDrawnBy_data (d := withoutCoupons zeroOne_places_mem d') isDrawable_zeroOnePlan
    zeroOne_places_mem hd isOrdered_zeroOnePlan isClear_zeroOnePlan isInnerRegular_zeroOne
  have hU₂ := isUpsideDown_zeroOnePair (h false) (hreg' false) (d' false) fun _ => rfl
  have hU₃ := isUpsideDown_zeroOneThree (h true) (hreg' true) (d' true) fun _ => rfl
  have hcol : ∀ i c, (withoutCoupons (σ := true) zeroOne_places_mem d' i).obj c =
      triangleColours a b e f g q s t v z (missed {0, 1} i c.1) c.2 := fun i c => hX i c.1 c.2
  have hobj : ∀ i l (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i) j,
      (d' i).obj ((legAt zeroOne_places_mem true hl 0).1, j) =
        triangleColours a b e f g q s t v z l j := fun i l hl j =>
    (hX i _ j).trans (by rw [missed_legAt])
  have hgc : ∀ i l (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i), _ =
      Arrow.mk ((d' i).coupon (legAt zeroOne_places_mem true hl 0).1) :=
    fun i l hl => ((hg i _).trans (by rw [missed_legAt])).symm
  have w := fun r => (hU₂.row_word (isRowOf_zeroOnePair (h false) r)).trans
    (word_zeroOnePair (h false) (hcol false) r)
  have w' := fun r => (hU₃.row_word (isRowOf_zeroOneThree (h true) r)).trans
    (word_zeroOneThree (h true) (hcol true) r)
  refine SurgeryHQFT.zeroOne_presentedVal hθ _ _
    (R := zeroOneThreeMirrorRows (h true) (hreg' true) (d' true) fun _ => rfl)
    (R' := zeroOnePairMirrorRows (h false) (hreg' false) (d' false) fun _ => rfl)
    (hU₃.isLevelled (isLevelled_zeroOneThree (h true))
      (TetraSystem.IsDrawnBy.isFrontPicture_drawing _)
      (TetraSystem.IsDrawnBy.isFramedToViewer_drawing _))
    (hU₂.isLevelled (isLevelled_zeroOnePair (h false))
      (TetraSystem.IsDrawnBy.isFrontPicture_drawing _)
      (TetraSystem.IsDrawnBy.isFramedToViewer_drawing _))
    (Diagram.IsUpsideDown.isRowChain (isRowChain_zeroOneThree (h true)) fun _ => rfl)
    (Diagram.IsUpsideDown.isRowChain (isRowChain_zeroOnePair (h false)) fun _ => rfl)
    (w' 10) (w' 9) (w' 8) (w' 7) (w' 6) (w' 5) (w' 4) (w' 3) (w' 2) (w' 1) (w' 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (w 4) (w 3) (w 2) (w 1) (w 0) ?_ ?_ ?_ ?_
    hrel
  · exact hasSlabValue_zeroOneThree_mirror1 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror2 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      (hgc true 4 _)
      (hobj true 4 _ 2) (hobj true 4 _ 0) (hobj true 4 _ 1) (hobj true 4 _ 3) _ _
  · exact hasSlabValue_zeroOneThree_mirror3 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror4 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror5 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      (hgc true 2 _)
      (hobj true 2 _ 2) (hobj true 2 _ 0) (hobj true 2 _ 1) (hobj true 2 _ 3) _ _
  · exact hasSlabValue_zeroOneThree_mirror6 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror7 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror8 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror9 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      (hgc true 3 _)
      (hobj true 3 _ 1) (hobj true 3 _ 3) (hobj true 3 _ 2) (hobj true 3 _ 0) _ _
  · exact hasSlabValue_zeroOneThree_mirror10 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOnePair_mirror1 (h false) (hreg' false) (d' false) (fun _ => rfl) _
      (hgc false 1 _)
      (hobj false 1 _ 2) (hobj false 1 _ 0) (hobj false 1 _ 1) (hobj false 1 _ 3) _ _
  · exact hasSlabValue_zeroOnePair_mirror2 (h false) (hreg' false) (d' false) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOnePair_mirror3 (h false) (hreg' false) (d' false) (fun _ => rfl) _
      (hgc false 0 _)
      (hobj false 0 _ 1) (hobj false 0 _ 3) (hobj false 0 _ 2) (hobj false 0 _ 0) _ _
  · exact hasSlabValue_zeroOnePair_mirror4 (h false) (hreg' false) (d' false) (fun _ => rfl) _ _

end FurtherTheorems.GeneralisedOrbifolds

end

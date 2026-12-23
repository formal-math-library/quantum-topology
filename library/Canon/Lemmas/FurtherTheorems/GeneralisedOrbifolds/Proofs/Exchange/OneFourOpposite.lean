/-
The ball of the pattern `{1, 4}` in the opposite sign with any colours.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFour

/-!
# The ball of the pattern `{1, 4}` in the opposite sign

Ten colours of triangles and five coupons that satisfy the identity of the pattern `{1, 4}` in the
opposite sign have drawings in the ratio of that identity.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasValue_oneFour_opposite`: the colours of the pattern.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open DefectTQFT DefectTQFT.MoveBall

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type w} [Semiring k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {a b e f g q s t v z : C} {δ : k}

/-- The mirrored systems of the plan of `{1, 4}` are regular inside. -/
theorem isInnerRegular_oneFour_mirror (i : Bool) :
    (oneFourCells.mirror.system true i).IsInnerRegular :=
  isInnerRegular_mirror_squeezedCells oneFourPlan.isTilt_tiltMap oneFour_places_mem
    (σ := false) (fun i _ hl w => det3_reslot_oneFour i hl w) i

/-- **The ball of `{1, 4}` in the opposite sign.** -/
abbrev oneFourBallMirror : PatternBall true {1, 4} :=
  planBallMirror oneFour_places_mem true isInnerRegular_oneFour_mirror

/-- **The colours of `{1, 4}` in the opposite sign** from the identity of its coupons. -/
theorem hasValue_oneFour_opposite {u₁ : e ⊗ v ⟶ a ⊗ b} {u₂ : b ⊗ z ⟶ f ⊗ q} {t₁ : e ⊗ z ⟶ g ⊗ t}
    {t₂ : t ⊗ v ⟶ s ⊗ q} {t₃ : g ⊗ s ⟶ a ⊗ f}
    (hrel : (α_ e z v).inv ≫ t₁ ▷ v ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫
        t₃ ▷ q ≫ (α_ _ _ _).hom =
      δ • (e ◁ (β_ z v).hom ≫ (α_ _ _ _).inv ≫ u₁ ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂)) :
    oneFourBallMirror.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₂, Arrow.mk u₁, Arrow.mk t₃, Arrow.mk t₁, Arrow.mk u₂] δ 1 := by
  obtain ⟨d, hd, hX, hg⟩ := exists_sideData oneFourCells.mirror true
    (isMatching_triangleColours a b e f g q s t v z)
    (g := ![Arrow.mk t₂, Arrow.mk u₁, Arrow.mk t₃, Arrow.mk t₁, Arrow.mk u₂]) (by
      rintro (_ | _) l hl <;> fin_cases l <;>
        first | exact absurd hl (by decide) | exact ⟨rfl, rfl⟩)
  refine hasValue_plan_mirror hθ (σ := false) isDrawable_oneFourPlan oneFour_places_mem hd
    isOrdered_oneFourPlan isClear_oneFourPlan isInnerRegular_oneFour isInnerRegular_oneFour_mirror
    hX hg ?_
  rw [one_smul]
  have h := isDrawnBy_data (d := withoutCoupons oneFour_places_mem d) isDrawable_oneFourPlan
    oneFour_places_mem hd isOrdered_oneFourPlan isClear_oneFourPlan isInnerRegular_oneFour
  have hreg' := isInnerRegular_oneFour_mirror
  have hU := fun i => oneFourCells.isUpsideDown_mirror false i (h i) (hreg' i) (d i) fun _ => rfl
  have h' := fun i => oneFourCells.isDrawnBy_mirror false i (h i) (hreg' i) (d i) fun _ => rfl
  have hp := fun i => isPlumbed_oneFour (fun top => ⟨isEndTurned_oneFourPlan.port_injective top,
    isEndTurned_oneFourPlan.ratio_ne top, isEndTurned_oneFourPlan.root_eq top⟩) i
      (oneFourPlan.cuts {1, 4} oneFourSpots i)
  have hr := fun i => isRising_oneFour oneFourTurns i (oneFourPlan.cuts {1, 4} oneFourSpots i)
  have R := fun r => isRowOf_oneFourTwo (hp false) (h false) (hr false) r
  have R' := fun r => isRowOf_oneFourThree (hp true) (h true) (hr true) r
  have hcol : ∀ i c, (withoutCoupons (σ := false) oneFour_places_mem d i).obj c =
      triangleColours a b e f g q s t v z (missed {1, 4} i c.1) c.2 := fun i c => hX i c.1 c.2
  have hgc : ∀ i l (hl : l ∈ sideSet ({1, 4} : Finset (Fin 5)) i), _ =
      Arrow.mk ((d i).coupon (slot hl)) :=
    fun i l hl => ((hg i (slot hl)).trans (by rw [missed_slot])).symm
  have w := fun r => row_word_oneFour (R r) (hcol false)
  have w' := fun r => row_word_oneFour (R' r) (hcol true)
  have hW₀ : ∀ {z z' : ℝ}, ∀ w ∈ (∅ : Finset (ℝ × ℝ)), w.2 < z ∨ z' < w.1 :=
    fun w hw => absurd hw (Finset.notMem_empty w)
  refine SurgeryHQFT.oneFour_presentedVal_opposite hθ _ _
    (R := fun j => ((hU false).isRowOf (R j.rev)).row)
    (R' := fun j => ((hU true).isRowOf (R' j.rev)).row)
    ((hU false).isLevelled (isLevelled_oneFourTwo (hp := hp false) (h false) (hr false))
      (h' false).isFrontPicture_drawing (h' false).isFramedToViewer_drawing)
    ((hU true).isLevelled (isLevelled_oneFourThree (hp true) (h true) (hr true))
      (h' true).isFrontPicture_drawing (h' true).isFramedToViewer_drawing)
    (Diagram.IsUpsideDown.isRowChain (isRowChain_oneFourTwo (h false) (hr false) R) fun _ => rfl)
    (Diagram.IsUpsideDown.isRowChain (isRowChain_oneFourThree (h true) (hr true) R') fun _ => rfl)
    (((hU false).row_word (R 5)).trans (w 5)) (((hU false).row_word (R 4)).trans (w 4))
    (((hU false).row_word (R 3)).trans (w 3)) (((hU false).row_word (R 2)).trans (w 2))
    (((hU false).row_word (R 1)).trans (w 1)) (((hU false).row_word (R 0)).trans (w 0))
    ?_ ?_ ?_ ?_ ?_
    (((hU true).row_word (R' 3)).trans (w' 3)) (((hU true).row_word (R' 2)).trans (w' 2))
    (((hU true).row_word (R' 1)).trans (w' 1)) (((hU true).row_word (R' 0)).trans (w' 0))
    ?_ ?_ ?_ hrel
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d false) (fun _ => rfl) (Lc := []) 2 (R 4) (R 5) true (w 4) (w 5) rfl rfl rfl rfl
  · refine hasSlabValue_oneFour_coupon_mirror (hp false) (h false) (hr false) (hreg' false)
      (d false) (fun _ => rfl) (Lc := [(z, true)]) (R 3) (R 4)
      (hcol false) 1 (by decide) (bands_oneFourTwo (Or.inr rfl))
      (window_lt_or_lt (Or.inr ⟨rfl, rfl⟩)) false (by decide) u₁ (hgc false 1 _)
      rfl rfl rfl rfl (w 3) (w 4) rfl rfl ?_
    intro x hx
    fin_cases x <;> simp [oneFourTwoKeys, Fin.exists_fin_two] at hx ⊢
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d false) (fun _ => rfl) (Lc := []) 1 (R 2) (R 3) false (w 2) (w 3) rfl rfl rfl rfl
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d false) (fun _ => rfl) (Lc := [(a, true)]) 0 (R 1) (R 2) false
      (w 1) (w 2) rfl rfl rfl rfl
  · refine hasSlabValue_oneFour_coupon_mirror (hp false) (h false) (hr false) (hreg' false)
      (d false) (fun _ => rfl) (Lc := [(a, true)]) (R 0) (R 1)
      (hcol false) 4 (by decide) (bands_oneFourTwo (Or.inl rfl))
      (window_lt_or_lt (Or.inl ⟨rfl, rfl⟩)) true (by decide) u₂ (hgc false 4 _)
      rfl rfl rfl rfl (w 0) (w 1) rfl rfl ?_
    intro x hx
    fin_cases x <;> simp [oneFourTwoKeys, Fin.exists_fin_two] at hx ⊢
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d true) (fun _ => rfl) (Lc := []) (R' 2) (R' 3) (hcol true) 3 (by decide)
      (bands_oneFourThree (Or.inr (Or.inr rfl))) hW₀ true (by decide) t₁ (hgc true 3 _)
      rfl rfl rfl rfl (w' 2) (w' 3) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d true) (fun _ => rfl) (Lc := [(g, true)]) (R' 1) (R' 2)
      (hcol true) 0 (by decide) (bands_oneFourThree (Or.inr (Or.inl rfl))) hW₀ false (by decide)
      t₂ (hgc true 0 _) rfl rfl rfl rfl (w' 1) (w' 2) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢
    norm_num
    decide
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d true) (fun _ => rfl) (Lc := []) (R' 0) (R' 1)
      (hcol true) 2 (by decide) (bands_oneFourThree (Or.inl rfl)) hW₀ false (by decide)
      t₃ (hgc true 2 _) rfl rfl rfl rfl (w' 0) (w' 1) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢
    norm_num
    decide

end FurtherTheorems.GeneralisedOrbifolds

end

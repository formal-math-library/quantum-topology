/-
The top edge of an outline slides over the sheet between the caps.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineLink

/-!
# Sliding the top edge of an outline

The top edge of an outline moves over the sheet between the caps, from the feet `x = -1` to the
feet `x = 1`, if no part of the link is in the way.

## Main results

* `Canon.PlatModel.cuffedClass_eq`: the classes of a link beside the two outlines agree.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {R : Type*} [CommRing R] {K : Canon.Knot} {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
  {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}

/-- The outline with its top edge at a moving angle is a smooth family of framed circles. -/
theorem contDiff_outlinePoint (hf : IsFootFixing f) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hm : ∀ u, a u ∈ Ioo 0 π) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => outlinePoint f (Diffeomorph.refl _ _ _) (a p.1) p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => outlineNormal f (Diffeomorph.refl _ _ _) (a p.1) p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (a p.1, p.2) := by fun_prop
  exact contDiff_map (contDiff_rectangle.1.comp h) (contDiff_rectangle.2.comp h) fun p =>
    exists_diffeomorph_outline hf isFootFixing_refl (hm p.1) (.inl rfl) p.2

/-- The top edge slides over the sheet beside a link that the outlines do not meet. -/
theorem spaceClass_union_outline_eq (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f)) (hS : IsLinkIn K.1.imageᶜ S)
    (hd : ∀ a ∈ Icc (1 / 32) (π - 1 / 32), ∀ t, ∀ v ∈ S,
      v.proj ≠ outlinePoint f (Diffeomorph.refl _ _ _) a t) :
    spaceClass K R A (S ∪ outline f (Diffeomorph.refl _ _ _) (topAngle true)) =
      spaceClass K R A (S ∪ outline f (Diffeomorph.refl _ _ _) (topAngle false)) := by
  obtain ⟨a, hc, ha, h0, h1⟩ : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧
      (∀ u, a u ∈ Icc (1 / 32) (π - 1 / 32)) ∧ a 0 = topAngle true ∧ a 1 = topAngle false := by
    refine ⟨fun u => (π - 1 / 32) - (π - 1 / 16) * smoothTransition u,
      contDiff_const.sub (contDiff_const.mul smoothTransition.contDiff), fun u => ?_, ?_, ?_⟩
    · have h := mul_nonneg (by linarith [pi_gt_three] : 0 ≤ π - 1 / 16) (smoothTransition.nonneg u)
      have h' := mul_le_of_le_one_right (by linarith [pi_gt_three] : 0 ≤ π - 1 / 16)
        (smoothTransition.le_one u)
      constructor <;> linarith
    · simp [topAngle]
    · simp only [smoothTransition.one, topAngle]
      ring
  have ha' := fun u => Icc_subset_Ioo_zero_pi (ha u)
  obtain ⟨hP, hW⟩ := contDiff_outlinePoint hf hc ha'
  have hK' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, outlinePoint f (Diffeomorph.refl _ _ _) (a u) t ∉
      K.1.image := fun u _ t => by
    rw [hK]
    exact outlinePoint_notMem_platSet hf isFootFixing_refl hf.image_quarterTurn_trans (ha' u) t
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot
      (fun t => outlinePoint f (Diffeomorph.refl _ _ _) (a u) t)
      fun t => outlineNormal f (Diffeomorph.refl _ _ _) (a u) t := fun u _ =>
    isSpaceKnot_outline hf isFootFixing_refl (ha' u) (.inl rfl)
  rw [outline_eq, outline_eq, ← h0, ← h1]
  exact spaceClass_union_eq_of_family hS hP hW hk hK' fun u _ => hd (a u) (ha u)

/-- **The top edge slides over the sheet** if no part of the link is in the way. -/
theorem cuffedClass_eq (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f)) (hS : IsLinkIn (lowerRegion ∪ upperRegion) S)
    (hd : ∀ φ ∈ Icc (1 / 32) (π - 1 / 32), ∀ y ∈ Icc (-1 : ℝ) 1, ∀ v ∈ S,
      v.proj ≠ straighten (axialPoint φ 1 y)) :
    cuffedClass K A f (Diffeomorph.refl _ _ _) true S =
      cuffedClass K A f (Diffeomorph.refl _ _ _) false S := by
  have hk := hf.image_quarterTurn_trans
  have hsub : lowerRegion ∪ upperRegion ⊆ K.1.imageᶜ := fun q hq h =>
    disjoint_left.1 (disjoint_platSet hk) (hK ▸ h) hq
  have hB : IsLinkIn (range baseCuffPoint) baseCuff := isLinkIn_cuff (by norm_num) mem_range_self
  have hd' : ∀ a ∈ Icc (1 / 32) (π - 1 / 32), ∀ t, ∀ v ∈ S,
      v.proj ≠ outlinePoint f (Diffeomorph.refl _ _ _) a t := by
    intro a ha t v hv h
    have h1 : outlinePoint f (Diffeomorph.refl _ _ _) a t ∈ lowerRegion ∪ upperRegion :=
      h ▸ hS.proj_mem hv
    have h2 := rectangleAngle_eq_of_mem hf isFootFixing_refl (Icc_subset_Ioo_zero_pi ha) h1
    have h3 : |rectangleSide t| ≤ 199 / 200 := (rectangle_cases a t).elim And.right And.left
    refine hd a ha (rectangleSide t) (abs_le.1 (h3.trans (by norm_num))) v hv (h.trans ?_)
    have h4 : 0 ≤ straighten (axialPoint a 1 (rectangleSide t)) 2 := by
      rw [← h2]
      exact (lowerRegion_union_upperRegion_subset h1).1.le.trans_eq (liftBelow_apply_two _)
    rw [outlinePoint, h2, liftBelow, if_neg h4.not_gt]
    split_ifs
    exacts [by ext i; fin_cases i <;> rfl, rfl]
  have hd'' : ∀ a ∈ Icc (1 / 32) (π - 1 / 32), ∀ t, ∀ v ∈ baseCuff ∪ S,
      v.proj ≠ outlinePoint f (Diffeomorph.refl _ _ _) a t := by
    rintro a ha t v (hv | hv)
    · obtain ⟨s, hs⟩ := hB.proj_mem hv
      exact hs ▸ (outlinePoint_ne_baseCuffPoint hf isFootFixing_refl (Icc_subset_Ioo_zero_pi ha) t
        s).symm
    · exact hd' a ha t v hv
  have hBS : IsLinkIn K.1.imageᶜ (baseCuff ∪ S) := by
    refine (hB.union hS (disjoint_left.2 ?_)).mono (union_subset ?_ hsub)
    · rintro _ ⟨t, rfl⟩ h
      exact (baseCuffPoint_apply_two t).2.not_gt (lowerRegion_union_upperRegion_subset h).1
    · rintro _ ⟨t, rfl⟩ h
      exact baseCuffPoint_notMem_platSet hk t (hK ▸ h)
  have h := spaceClass_union_outline_eq A hf hK (hS.mono hsub) hd'
  have h' := spaceClass_union_outline_eq A hf hK hBS hd''
  simp only [union_comm S, union_comm (baseCuff ∪ S), ← union_assoc] at h h'
  rw [cuffedClass, cuffedClass, h, h']

end Canon.PlatModel

end

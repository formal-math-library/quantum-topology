/-
The cubes of the coupons of a picture.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CabledFigure
import Canon.Lemmas.FurtherNotions.KirbyCable.CutDistance
import Canon.Lemmas.FurtherNotions.KirbyValue.Swallow

/-!
# The cubes of the coupons are disjoint

The picture of a handle slide has a coupon in every foot and one in the box of the slide.  They lie
in cubes, and when the cubes of the feet are small, these cubes are disjoint.

## Main results

* `FurtherNotions.KirbyCable.exists_isCubes_couponCube`: the cubes are disjoint.
-/

open Set Metric RibbonGraphB
open FurtherNotions.RelativeHandlebody FurtherNotions.KirbySlide

noncomputable section

namespace FurtherNotions.KirbyCable

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- The box of a handle slide is an upright box in the picture. -/
theorem isUprightBox_box : IsUprightBox S.box :=
  isUprightBox_slidePoint S.scale_pos V.height_pos fun q hq => by
    have h := V.mem_region_carrier.1 (OneHandlebody.mem_cut.1 (slidePoint_mem_cut S hq)).1
    exact (toCube_mem_openCube_iff V.height_pos).2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The cubes of the coupons are disjoint** when the cubes of the feet are small. -/
theorem exists_isCubes_couponCube : ∃ δ > 0, ∀ r a b k l, IsSmallShells S r a b k l δ →
    IsCubes (couponCube S r k l) := by
  obtain ⟨δ, hδ, h1⟩ := OneHandlebody.exists_add_lt_norm
    (OneHandlebody.isCut_cutRadius (V := V) fun _ _ => S.radius_mem)
    (isCompact_Icc.image (contDiff_slidePoint S.centre S.scale).continuous) (by
      rintro _ ⟨q, hq, rfl⟩
      exact slidePoint_mem_cut S hq)
  have h2 := cutRadius_mem (c := fun _ => S.radius) (φ := fun _ => id) S.radius_mem
  refine ⟨min δ (min (2 - S.radius) (2 - S.radius⁻¹)), lt_min hδ (lt_min (sub_pos.2 (h2 false).2)
    (sub_pos.2 (h2 true).2)), fun r a b k l h => ?_⟩
  have hb : ∀ x : FootIndex V, b x.1.1 x.1.2 ≤ 2 := by
    rintro ⟨⟨φ, e⟩, hφ⟩
    refine ((h.lt_add φ hφ e).trans_le (add_le_add_right (min_le_right _ _) _)).le.trans ?_
    cases e
    · exact (add_le_add_right (min_le_left _ _) _).trans_eq (add_sub_cancel _ _)
    · exact (add_le_add_right (min_le_right _ _) _).trans_eq (add_sub_cancel _ _)
  have hsub : ∀ x : FootIndex V, couponCube S r k l (some x) '' Icc 0 1 ⊆
      toCube V.height '' (x.1.1 x.1.2 '' closedBall 0 (b x.1.1 x.1.2)) := fun x =>
    (h.isUprightFoot _ x.2 _).footCube_subset V.height_pos (h.isFootProfile _ x.2 _) (hb x)
  have hbox := isUprightBox_box S
  have hcone : ∀ x : FootIndex V, IsConeProfile (k x.1.1 x.1.2) (l x.1.1 x.1.2) := fun x => by
    obtain ⟨u, v, h3, -⟩ := (h.isFootProfile _ x.2 x.1.2).exists_isCouponProfile
    exact h3.toIsConeProfile
  have hdis : ∀ x : FootIndex V, Disjoint (S.box '' Icc 0 1)
      (couponCube S r k l (some x) '' Icc 0 1) := fun x => by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hx
    obtain ⟨_, ⟨v, hv, rfl⟩, h3⟩ := hsub x hx
    have h4 := h1 _ x.2 x.1.2 v ⟨q, hq, (V.injective_toCube h3).symm⟩
    linarith [h.lt_add _ x.2 x.1.2, mem_closedBall_zero_iff.1 hv,
      min_le_left δ (min (2 - S.radius) (2 - S.radius⁻¹))]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | x)
    · exact hbox.contDiff
    · exact (hcone x).contDiff_footCube _ _ _
  · rintro (_ | x)
    · exact hbox.injOn
    · exact ((hcone x).injective_footCube V.height_pos _ (h.isUprightFoot _ x.2 _).1.ne').injOn
  · rintro (_ | x) q hq
    · exact hbox.mem_openCube q hq
    · obtain ⟨_, ⟨v, hv, rfl⟩, h3⟩ := hsub x (mem_image_of_mem _ hq)
      rw [← h3]
      exact V.toCube_mem_openCube_of_mem_feet x.2 _ (closedBall_subset_closedBall (hb x) hv)
  · rintro (_ | x) q hq
    · exact hbox.det_pos q hq
    · exact (hcone x).det_pos V.height_pos _ (h.isUprightFoot _ x.2 _).1 q
  · rintro (_ | x) (_ | y) hxy
    · exact absurd rfl hxy
    · exact hdis y
    · exact (hdis x).symm
    · refine disjoint_left.2 fun p hx hy => hxy ?_
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hsub x hx
      obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := hsub y hy
      obtain ⟨h4, h5, -⟩ := V.region.isFeet.injective _ y.2 _ x.2 _ _ w
        (closedBall_subset_closedBall (hb y) hw) v (closedBall_subset_closedBall (hb x) hv)
        (V.injective_toCube h3)
      exact congrArg some (Subtype.ext (Prod.ext h4.symm h5.symm))

end FurtherNotions.KirbyCable

end

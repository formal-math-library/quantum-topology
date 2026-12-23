/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Along
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CouponStep

/-!
# Ribbon graphs with other boxes

The strata of a ribbon graph are thickened in other ways: its coupons have other boxes with the same
squares, and its arcs have boxes that run along the old ones.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.Rebox`: other boxes for the strata of a ribbon graph.
* `FurtherTheorems.GraphHQFT.Thickening.Rebox.graph`: the ribbon graph with these boxes.
* `FurtherTheorems.GraphHQFT.Thickening.Rebox.sameStrata`: it has the same strata.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick joint)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2}

/-- A curve run faster has the same direction. -/
theorem sameRay_speed_mul (c : ℝ → W.W) {w : ℝ} (hw : 0 < w) :
    SameRay ℝ (speed c) (speed fun z => c (w * z)) := by
  by_cases hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0
  · have h₀ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => w * z) 0
        (w • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).const_smul w).hasMFDerivAt
    have hc' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c (w * 0) := by rwa [mul_zero]
    have h₁ : speed (fun z => c (w * z)) = w • speed c := by
      refine (DFunLike.congr_fun (hc'.hasMFDerivAt.comp (0 : ℝ) h₀).mfderiv (1 : ℝ)).trans ?_
      refine (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c (w * 0)) w (1 : ℝ)).trans ?_
      exact congrArg (fun x => w • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c x :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) 1) (mul_zero w)
    rw [h₁]
    exact SameRay.sameRay_pos_smul_right _ hw
  · rw [speed, mfderiv_zero_of_not_mdifferentiableAt hc]
    exact SameRay.zero_left _

/-- Curves that are equal near the time `0` have the same velocity. -/
theorem speed_eq_of_eqOn {c c' : ℝ → W.W} (h : EqOn c c' (Icc (-1) 1)) : speed c = speed c' := by
  have h' : c =ᶠ[𝓝 0] c' := eventually_of_mem (Icc_mem_nhds neg_one_lt_zero one_pos) h
  exact DFunLike.congr_fun (show (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0 :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c' 0 from
      h'.mfderiv_eq) 1

/-- **Other boxes for the strata of a ribbon graph**: boxes in those of its coupons, with the same
squares and framings, and boxes along those of its arcs, which have the same ends. -/
structure Rebox (Γ : RibbonGraph W) where
  /-- The box of a coupon. -/
  coupon : Fin Γ.coupons → ℝ × ℝ × ℝ → W.W
  isThick_coupon : ∀ c, IsThick W ∅ (coupon c)
  image_coupon_subset : ∀ c, coupon c '' box ⊆ Γ.coupon c '' box
  /-- The points of the base of the square. -/
  place : Fin Γ.coupons → ℝ → ℝ
  bijOn_place : ∀ c, BijOn (place c) (Icc 0 1) (Icc 0 1)
  coupon_square : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    coupon c (s, t, 0) = Γ.coupon c (place c s, t, 0) ∧
      SameRay ℝ (speed fun z => Γ.coupon c (place c s, t, z)) (speed fun z => coupon c (s, t, z))
  /-- The box of an arc. -/
  arc : Fin Γ.arcs → ℝ × ℝ × ℝ → W.W
  isThick_arc : ∀ r, IsThick W {e | ∀ c top, (r, e) ∉ Γ.legs c top} (arc r)
  /-- Its heights in the old box. -/
  height : Fin Γ.arcs → ℝ → ℝ
  /-- Its depths in the old box. -/
  depth : Fin Γ.arcs → ℝ → ℝ
  runsAlong : ∀ r, RunsAlong (Γ.arc r) (arc r) (height r) (depth r)
  surjOn_height : ∀ r, SurjOn (height r) (Icc 0 1) (Icc 0 1)
  depth_mem : ∀ r t, depth r t ∈ Ioc (0 : ℝ) 1
  arc_joint : ∀ c top (i : Fin (Γ.legs c top).length), ∃ δ > 0,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      arc ((Γ.legs c top).get i).1 (s, level ((Γ.legs c top).get i).2 + t, z) =
        coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top s t z)

namespace Rebox

variable {Γ : RibbonGraph W} (N : Rebox Γ)

theorem height_level (r : Fin Γ.arcs) (e : Bool) : N.height r (level e) = level e := by
  obtain ⟨t, ht, h⟩ := N.surjOn_height r (RibbonGraph.level_mem e)
  have hm := (N.runsAlong r).strictMonoOn.monotoneOn
  have h₁ := (N.runsAlong r).mapsTo (RibbonGraph.level_mem e)
  cases e
  · refine le_antisymm ((hm (RibbonGraph.level_mem false) ht ?_).trans h.le) ?_
    · exact ht.1
    · exact h₁.1
  · refine le_antisymm ?_ (h.ge.trans (hm ht (RibbonGraph.level_mem true) ?_))
    · exact h₁.2
    · exact ht.2

/-- The new box of an arc is in the old one, and so are its ends. -/
theorem exists_arc (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ q ∈ box, N.arc r p = Γ.arc r q ∧ ∀ e, q.2.1 = level e → p.2.1 = level e := by
  obtain ⟨w, hw, h⟩ := (N.runsAlong r).exists_width p hp
  obtain ⟨hd₀, hd₁⟩ := N.depth_mem r p.2.1
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hp
  refine ⟨_, ⟨⟨?_, ?_⟩, (N.runsAlong r).mapsTo h₃, ?_, ?_⟩, h, fun e he =>
    (N.runsAlong r).strictMonoOn.injOn h₃ (RibbonGraph.level_mem e)
      (he.trans (N.height_level r e).symm)⟩ <;> simp only
  · nlinarith [hw.1, hw.2]
  · nlinarith [hw.1, hw.2]
  · nlinarith
  · nlinarith

/-- The middle line of an arc, with its framing. -/
theorem arc_mid (r : Fin Γ.arcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    N.arc r (mid t) = Γ.arc r (mid (N.height r t)) ∧
      SameRay ℝ (speed fun z => Γ.arc r (1 / 2, N.height r t, z))
        (speed fun z => N.arc r (1 / 2, t, z)) := by
  have h : ∀ z ∈ Icc (-1 : ℝ) 1,
      N.arc r (1 / 2, t, z) = Γ.arc r (1 / 2, N.height r t, N.depth r t * z) := fun z hz => by
    obtain ⟨w, -, h⟩ := (N.runsAlong r).exists_width (1 / 2, t, z) ⟨by norm_num, ht, hz⟩
    simpa using h
  refine ⟨(h 0 (by norm_num)).trans (by rw [mul_zero]; rfl), ?_⟩
  rw [speed_eq_of_eqOn h]
  exact sameRay_speed_mul (fun z => Γ.arc r (1 / 2, N.height r t, z)) (N.depth_mem r t).1

/-- **The ribbon graph with other boxes.** -/
def graph : RibbonGraph W where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs := Γ.legs
  arc := N.arc
  coupon := N.coupon
  isThick_arc := N.isThick_arc
  isThick_coupon := N.isThick_coupon
  arc_eq_coupon := N.arc_joint
  coupon_disjoint c c' h :=
    (Γ.coupon_disjoint c c' h).mono (N.image_coupon_subset c) (N.image_coupon_subset c')
  arc_disjoint r r' h := by
    have h' : ∀ r, N.arc r '' box ⊆ Γ.arc r '' box := fun r => image_subset_iff.2 fun p hp => by
      obtain ⟨q, hq, e, -⟩ := N.exists_arc r hp
      exact ⟨q, hq, e.symm⟩
    exact (Γ.arc_disjoint r r' h).mono (h' r) (h' r')
  arc_coupon r c p hp q hq h := by
    obtain ⟨p', hp', h₁, h₂⟩ := N.exists_arc r hp
    obtain ⟨q', hq', h'⟩ := N.image_coupon_subset c (mem_image_of_mem _ hq)
    obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c _ hp' q' hq' (h₁.symm.trans (h.trans h'.symm))
    exact ⟨e, top, hm, h₂ e he⟩
  end_notMem r e h := by
    have h' := (N.arc_mid r (RibbonGraph.level_mem e)).1
    rw [N.height_level] at h'
    exact fun hm => Γ.end_notMem r e h (h' ▸ hm)

/-- It has the same strata. -/
def sameStrata : SameStrata Γ N.graph where
  arc := .refl _
  coupon := .refl _
  legs_eq _ _ := (List.map_id _).symm
  image_coupon c := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, hsx⟩ := (N.bijOn_place c).surjOn hx.1
      refine ⟨_, ⟨(s, x.2), ⟨hs, hx.2⟩, rfl⟩, (N.coupon_square c s hs x.2 hx.2).1.trans ?_⟩
      rw [hsx]
      rfl
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨(N.place c x.1, x.2), ⟨(N.bijOn_place c).mapsTo hx.1, hx.2⟩, rfl⟩,
        (N.coupon_square c _ hx.1 _ hx.2).1.symm⟩
  coupon_eq c x hx y hy h := by
    obtain ⟨h₁, h₂⟩ := N.coupon_square c _ hy.1 _ hy.2
    have h₃ := Γ.injOn_thick (.inr c) (sheet_mem_box hx)
      (sheet_mem_box (x := (N.place c y.1, y.2)) ⟨(N.bijOn_place c).mapsTo hy.1, hy.2⟩) (h.trans h₁)
    obtain rfl : x = (N.place c y.1, y.2) := Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h₃)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₃)
    exact ⟨fun _ => Iff.rfl, h₂⟩
  image_arc r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨t', ht', rfl⟩ := N.surjOn_height r ht
      exact ⟨_, ⟨t', ht', rfl⟩, (N.arc_mid r ht').1⟩
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, (N.runsAlong r).mapsTo ht, rfl⟩, (N.arc_mid r ht).1.symm⟩
  arc_eq r t ht t' ht' h := by
    obtain ⟨h₁, h₂⟩ := N.arc_mid r ht'
    have h₃ := Γ.injOn_thick (.inl r) (mid_mem_box ht)
      (mid_mem_box ((N.runsAlong r).mapsTo ht')) (h.trans h₁)
    obtain rfl : t = N.height r t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₃
    refine ⟨fun b => ⟨fun hb => ?_, fun hb => ?_⟩, h₂⟩
    · exact (N.runsAlong r).strictMonoOn.injOn ht' (RibbonGraph.level_mem b)
        (hb.trans (N.height_level r b).symm)
    · rw [hb, N.height_level]

end Rebox

end FurtherTheorems.GraphHQFT.Thickening

end

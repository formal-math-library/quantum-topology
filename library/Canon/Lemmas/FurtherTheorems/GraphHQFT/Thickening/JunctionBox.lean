/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Crossing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.GraphBox

/-!
# Boxes along the middle line of an inserted coupon

Two coloured cobordisms are composed along a surface.  The coupon inserted at a marked point of this
surface can be given a thin box, with the same square and framing, such that the surface divides the
strip through its middle line at half its height.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.JunctionBox`: the box, with another one along
  the same strip that the surface divides at half its height.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.exists_junctionBox`: such boxes.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Composite

open FieldTheoryResults.SurgeryHQFT (box)
open FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N}

/-- **Boxes along the middle line of the coupon inserted at `a`**: a thin box `coupon` with the same
square and the same framing, and a box `passage` that has the same strip `s = 1 / 2` and is divided
at half its height by the surface between both cobordisms. -/
structure JunctionBox (K : P.Composite R Q) (a : M.marks) where
  /-- The new box of the coupon. -/
  coupon : ℝ × ℝ × ℝ → Q.space.W
  /-- The box that is divided by the surface. -/
  passage : ℝ × ℝ × ℝ → Q.space.W
  isThick_coupon : IsThick Q.space ∅ coupon
  isThick_passage : IsThick Q.space ∅ passage
  image_coupon_subset : coupon '' box ⊆ Q.graph.coupon (K.junction a).coupon '' box
  image_passage_subset : passage '' box ⊆ Q.graph.coupon (K.junction a).coupon '' box
  /-- The points of the base of the square. -/
  place : ℝ → ℝ
  bijOn_place : BijOn place (Icc 0 1) (Icc 0 1)
  place_half : place (1 / 2) = 1 / 2
  coupon_square : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    coupon (s, t, 0) = Q.graph.coupon (K.junction a).coupon (place s, t, 0) ∧
      SameRay ℝ (velocity fun z => Q.graph.coupon (K.junction a).coupon (place s, t, z))
        (velocity fun z => coupon (s, t, z))
  /-- The size of the middle part. -/
  size : ℝ
  size_mem : size ∈ Ioo (0 : ℝ) 1
  /-- Near the bases the boxes are straight and thin. -/
  exists_base : ∃ δ > 0, ∀ s ∈ Ioo (-δ) (1 + δ), ∀ z ∈ Ioo (-1 - δ) (1 + δ), ∀ top t, |t| < δ →
    coupon ((1 + s) / 3, level top + t, z) = passage (s, level top + t, z) ∧
      passage (s, level top + t, z) = Q.graph.coupon (K.junction a).coupon
        (1 / 2 + size * (s - 1 / 2) / 3, level top + t, size * z)
  coupon_strip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
    coupon (1 / 2, t, z) = passage (1 / 2, t, z)
  mem_range : ∀ᶠ p in 𝓝ˢ box, (passage p ∈ range K.j₀ ↔ p.2.1 ≤ 1 / 2) ∧
    (passage p ∈ range K.j₁ ↔ 1 / 2 ≤ p.2.1)

/-- The framing direction is kept by maps that keep it in the coordinates. -/
theorem sameRay_velocity {W : HQFT.Cobordism.{0} 2} {c : ℝ × ℝ × ℝ → W.W} {s t ε : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c (s, t, 0)) (hε : 0 < ε)
    {γ : ℝ → ℝ × ℝ × ℝ} (h0 : γ 0 = (s, t, 0)) (hγ : HasDerivAt γ (0, 0, ε) 0) :
    SameRay ℝ (velocity fun z => c (s, t, z)) (velocity fun z => c (γ z)) := by
  have h1 : HasFDerivAt (fun z : ℝ => ((s, t, z) : ℝ × ℝ × ℝ))
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  let Dc : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c (s, t, 0)
  have h2 : (velocity fun z => c (s, t, z)) = Dc (0, 0, 1) :=
    DFunLike.congr_fun (hc.hasMFDerivAt.comp (0 : ℝ) h1.hasMFDerivAt).mfderiv (1 : ℝ)
  have h3 : (velocity fun z => c (γ z)) = Dc (0, 0, ε) := by
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c (γ 0) Dc := by
      rw [h0]
      exact hc.hasMFDerivAt
    refine (DFunLike.congr_fun (h4.comp (0 : ℝ) hγ.hasFDerivAt.hasMFDerivAt).mfderiv (1 : ℝ)).trans
      (congrArg Dc ?_)
    exact one_smul ℝ _
  rw [h2, h3, show ((0, 0, ε) : ℝ × ℝ × ℝ) = ε • (0, 0, 1) by simp, map_smul]
  exact SameRay.sameRay_pos_smul_right _ hε

/-- **Boxes along the middle line of an inserted coupon** exist, with the middle of the strip in any
neighbourhood of the marked point. -/
theorem exists_junctionBox (K : P.Composite R Q) (a : M.marks) {U : Set Q.space.W}
    (hU : U ∈ 𝓝 (K.j₀ (P.target.toFun a))) :
    ∃ J : K.JunctionBox a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      J.passage (s, 1 / 2, z) ∈ U := by
  let c := Q.graph.coupon (K.junction a).coupon
  have hc : IsThick Q.space ∅ c := Q.graph.isThick_coupon _
  have hcd : ∀ y ∈ box, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ c y := by
    obtain ⟨V, -, hbV, -, hV⟩ := exists_isLocalDiffeomorphAt hc
    exact fun y hy => hV y (hbV y hy fun _ h => h.elim)
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := fun t ht =>
    ⟨by norm_num, ht, by norm_num⟩
  obtain ⟨hmark, hbot, htop, m, O, hO, h0O, hm, hm0, hmd, hmS⟩ := K.exists_graph a
  obtain ⟨β, B, hβ, hβ1, hβ0, hβI, hB⟩ := exists_middle
  have hβc := hβ.continuous
  -- the size
  let V : Set (ℝ × ℝ) := O ∩ m ⁻¹' {v | B * |v - 1 / 2| < 1 ∧ |v - 1 / 2| < 1 / 10}
  have hV : IsOpen V := hm.continuousOn.isOpen_inter_preimage hO
    ((isOpen_lt (f := fun v : ℝ => B * |v - 1 / 2|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun v : ℝ => |v - 1 / 2|) (by fun_prop) continuous_const))
  have h0V : ((1 / 2, 0) : ℝ × ℝ) ∈ V := ⟨h0O, by
    rw [mem_preimage, hm0]
    norm_num⟩
  let f : ℝ → ℝ → ℝ := fun ε s => 1 / 2 + ε * (s - 1 / 2) / 3
  let g : ℝ → ℝ × ℝ → ℝ := fun ε q => m (f ε q.1, ε * q.2) - 1 / 2
  let Y : Set (ℝ × ℝ × ℝ) := interior {y | c y ∈ range K.j₀ ∩ range K.j₁ → y.2.1 = m (y.1, y.2.2)}
  have hf0 : ∀ s z, ((f 0 s, 0 * z) : ℝ × ℝ) = (1 / 2, 0) := fun s z => by
    simp only [f, zero_mul, zero_div, add_zero]
  have hfc : Continuous fun q : ℝ × ℝ × ℝ × ℝ => ((f q.1 q.2.1, q.1 * q.2.2.2) : ℝ × ℝ) := by
    fun_prop
  have hg : ∀ p : ℝ × ℝ × ℝ, ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      graphBox β (f q.1) (g q.1) q.1 q.2) (0, p) := fun p => by
    have h2 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => g q.1 (q.2.1, q.2.2.2)) (0, p) := by
      refine (ContinuousAt.comp (f := fun q : ℝ × ℝ × ℝ × ℝ =>
        ((f q.1 q.2.1, q.1 * q.2.2.2) : ℝ × ℝ)) ?_ hfc.continuousAt).sub_const _
      rw [hf0]
      exact (hm.contDiffAt (hO.mem_nhds h0O)).continuousAt
    have h3 : Continuous fun q : ℝ × ℝ × ℝ × ℝ => β q.2.2.1 := by fun_prop
    have h4 : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1 := by fun_prop
    exact hfc.fst.continuousAt.prodMk ((h4.continuousAt.add (h3.continuousAt.mul h2)).prodMk
      hfc.snd.continuousAt)
  have hg0 : ∀ p : ℝ × ℝ × ℝ, graphBox β (f 0) (g 0) 0 p = (1 / 2, p.2.1, 0) := fun p => by
    have h1 : g 0 (p.1, p.2.2) = 0 := by
      simp only [g]
      rw [hf0, hm0, sub_self]
    simp only [graphBox, h1, mul_zero, add_zero, f, zero_mul, zero_div]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ box, (f ε p.1, ε * p.2.2) ∈ V ∧
      graphBox β (f ε) (g ε) ε p ∈ Y ∧ c (graphBox β (f ε) (g ε) ε (p.1, 1 / 2, p.2.2)) ∈ U := by
    refine hbox.eventually_forall_of_forall_eventually (P := fun ε p => (f ε p.1, ε * p.2.2) ∈ V ∧
      graphBox β (f ε) (g ε) ε p ∈ Y ∧ c (graphBox β (f ε) (g ε) ε (p.1, 1 / 2, p.2.2)) ∈ U)
      fun p hp => .and ?_ (.and ?_ ?_)
    · exact hfc.continuousAt.eventually_mem (hV.mem_nhds (by rwa [hf0]))
    · refine (hg p).eventually_mem (isOpen_interior.mem_nhds ?_)
      rw [hg0]
      exact mem_interior_iff_mem_nhds.2 (hmS _ hp.2.1)
    · have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
          graphBox β (f q.1) (g q.1) q.1 (q.2.1, 1 / 2, q.2.2.2)) (0, p) :=
        ContinuousAt.comp (x := ((0, p) : ℝ × ℝ × ℝ × ℝ)) (f := fun q : ℝ × ℝ × ℝ × ℝ =>
          ((q.1, q.2.1, 1 / 2, q.2.2.2) : ℝ × ℝ × ℝ × ℝ)) (hg (p.1, 1 / 2, p.2.2)) (by fun_prop)
      have h2 : ContinuousAt c (graphBox β (f 0) (g 0) 0 (p.1, 1 / 2, p.2.2)) := by
        rw [hg0]
        exact (hcd _ (hb _ (by norm_num))).contMDiffAt.continuousAt
      refine (h2.comp (x := ((0, p) : ℝ × ℝ × ℝ × ℝ)) (f := fun q : ℝ × ℝ × ℝ × ℝ =>
        graphBox β (f q.1) (g q.1) q.1 (q.2.1, 1 / 2, q.2.2.2)) h1).eventually_mem ?_
      simp only [Function.comp_apply, hg0]
      exact (congrArg (U ∈ 𝓝 ·) hmark).mpr hU
  obtain ⟨ε, hε, hε0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  obtain ⟨σ, hσ, hσd, hσ0, hσ1, hσm⟩ := exists_pinch hε0
  have hσ2 : σ (1 / 2) = 1 / 2 := by
    rw [hσm _ (by norm_num), sub_self, mul_zero, add_zero]
  have hf2 : f ε (1 / 2) = 1 / 2 := by simp only [f, sub_self, mul_zero, zero_div, add_zero]
  have hσI : BijOn σ (Icc 0 1) (Icc 0 1) := by
    have h1 := strictMono_of_deriv_pos hσd
    refine ⟨fun s hs => ⟨hσ0 ▸ h1.monotone hs.1, hσ1 ▸ h1.monotone hs.2⟩, h1.injective.injOn, ?_⟩
    have h2 := intermediate_value_Icc (zero_le_one (α := ℝ)) hσ.continuous.continuousOn
    rwa [hσ0, hσ1] at h2
  have hfs : ContDiff ℝ ∞ (f ε) := by fun_prop
  have hfd : ∀ s, HasDerivAt (f ε) (ε / 3) s := fun s => by
    have h1 := ((((hasDerivAt_id s).sub_const (1 / 2)).const_mul ε).div_const 3).const_add (1 / 2)
    rwa [mul_one] at h1
  have hfI : MapsTo (f ε) (Icc 0 1) (Icc 0 1) := fun s hs => by
    have h1 := mul_le_mul_of_nonneg_left (show s - 1 / 2 ≤ 1 / 2 by linarith [hs.2]) hε0.1.le
    have h2 := mul_le_mul_of_nonneg_left (show -(1 / 2) ≤ s - 1 / 2 by linarith [hs.1]) hε0.1.le
    constructor <;> simp only [f] <;> linarith [hε0.2]
  -- the moved levels
  have hfix : ∀ t v : ℝ, 2 / 5 ≤ |t - 1 / 2| → t + β t * v = t := fun t v ht => by
    rw [hβ0 t ht, zero_mul, add_zero]
  have hbox' : ∀ {f' : ℝ → ℝ} {g' : ℝ × ℝ → ℝ}, MapsTo f' (Icc 0 1) (Icc 0 1) →
      (∀ p ∈ box, |g' (p.1, p.2.2)| < 1 / 10) → MapsTo (graphBox β f' g' ε) box box := by
    intro f' g' hf' hg' p hp
    refine ⟨hf' hp.1, ?_, ?_⟩
    · change p.2.1 + β p.2.1 * g' (p.1, p.2.2) ∈ Icc (0 : ℝ) 1
      rcases le_or_gt (2 / 5) |p.2.1 - 1 / 2| with h | h
      · rw [hfix _ _ h]
        exact hp.2.1
      · have h1 : |β p.2.1 * g' (p.1, p.2.2)| ≤ |g' (p.1, p.2.2)| := by
          rw [abs_mul, abs_of_nonneg (hβI _).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hβI _).2
        have h2 := abs_lt.1 h
        have h3 := abs_le.1 (h1.trans (hg' p hp).le)
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · have h1 := mul_le_mul_of_nonneg_left hp.2.2.1 hε0.1.le
      have h2 := mul_le_mul_of_nonneg_left hp.2.2.2 hε0.1.le
      constructor <;> simp only [graphBox] <;> linarith [hε0.2]
  let E : Set (ℝ × ℝ) := {q | (f ε q.1, ε * q.2) ∈ V}
  have hE : IsOpen E := hV.preimage (by fun_prop)
  have hbE : Icc 0 1 ×ˢ Icc (-1) 1 ⊆ E := fun q hq => (hε (q.1, 0, q.2) ⟨hq.1, by norm_num, hq.2⟩).1
  have hgs : ContDiffOn ℝ ∞ (g ε) E := (hm.comp (f := fun q : ℝ × ℝ => ((f ε q.1, ε * q.2) : ℝ × ℝ))
    (ContDiff.contDiffOn (by fun_prop)) fun q hq => hq.1).sub contDiffOn_const
  have hgb : ∀ p ∈ box, |g ε (p.1, p.2.2)| < 1 / 10 := fun p hp => (hε p hp).1.2.2
  have hD : IsThick Q.space ∅ (c ∘ graphBox β (f ε) (g ε) ε) := isThick_graphBox hc hβ hB hfs
    (fun s => by rw [(hfd s).deriv]; exact div_pos hε0.1 (by norm_num)) hε0.1 hE hbE hgs
    (fun q hq => hq.2.1) (hbox' hfI hgb)
  have hC : IsThick Q.space ∅ (c ∘ graphBox β σ (fun q => g ε (1 / 2, q.2)) ε) := by
    have h1 : Continuous fun q : ℝ × ℝ => ((1 / 2, q.2) : ℝ × ℝ) := by fun_prop
    exact isThick_graphBox hc hβ hB hσ hσd hε0.1 (hE.preimage h1)
      (fun q hq => hbE ⟨by norm_num, hq.2⟩) (hgs.comp (by fun_prop) fun q hq => hq)
      (fun q hq => hq.2.1) (hbox' hσI.mapsTo fun p hp => hgb (1 / 2, p.2) ⟨by norm_num, hp.2⟩)
  have hg2 : g ε (1 / 2, 0) = 0 := by
    simp only [g]
    rw [hf2, mul_zero, hm0, sub_self]
  refine ⟨{
    coupon := c ∘ graphBox β σ (fun q => g ε (1 / 2, q.2)) ε
    passage := c ∘ graphBox β (f ε) (g ε) ε
    isThick_coupon := hC
    isThick_passage := hD
    image_coupon_subset := by
      rw [image_comp]
      exact image_mono (hbox' hσI.mapsTo fun p hp =>
        hgb (1 / 2, p.2) ⟨by norm_num, hp.2⟩).image_subset
    image_passage_subset := by
      rw [image_comp]
      exact image_mono (hbox' hfI hgb).image_subset
    place := σ
    bijOn_place := hσI
    place_half := hσ2
    coupon_square := fun s hs t ht => ?_
    size := ε
    size_mem := hε0
    exists_base := ⟨1 / 10, by norm_num, fun s hs z hz top t ht => ?_⟩
    coupon_strip := fun t ht z hz => ?_
    mem_range := ?_ }, fun s hs z hz => (hε (s, 1 / 2, z) ⟨hs, by norm_num, hz⟩).2.2⟩
  · have h0 : graphBox β σ (fun q => g ε (1 / 2, q.2)) ε (s, t, 0) = (σ s, t, 0) := by
      simp only [graphBox, hg2, mul_zero, add_zero]
    refine ⟨congrArg c h0, sameRay_velocity
      ((hcd _ ⟨hσI.mapsTo hs, ht, by norm_num⟩).mdifferentiableAt (by simp)) hε0.1 h0 ?_⟩
    have h4 : HasDerivAt (fun z : ℝ => ε * z) ε 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε
    have h5 : HasDerivAt (fun z => g ε (1 / 2, z)) 0 0 := by
      have h6 : HasFDerivAt m (fderiv ℝ m (1 / 2, 0)) (f ε (1 / 2), ε * 0) := by
        rw [hf2, mul_zero]
        exact ((hm.contDiffAt (hO.mem_nhds h0O)).differentiableAt (by simp)).hasFDerivAt
      have h7 := h6.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (f ε (1 / 2))).prodMk h4)
      rw [show ((0, ε) : ℝ × ℝ) = ε • (0, 1) by simp, map_smul, hmd, smul_zero] at h7
      exact h7.sub_const _
    have h6 := (hasDerivAt_const (0 : ℝ) (σ s)).prodMk
      (((h5.const_mul (β t)).const_add t).prodMk h4)
    rwa [mul_zero] at h6
  · have h1 : 2 / 5 ≤ |level top + t - 1 / 2| := by
      have := abs_lt.1 ht
      cases top
      · exact le_abs.2 (.inr (by norm_num [level]; linarith))
      · exact le_abs.2 (.inl (by norm_num [level]; linarith))
    have h2 : σ ((1 + s) / 3) = f ε s := by
      rw [hσm _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      simp only [f]
      ring
    simp only [Function.comp_apply, graphBox, hfix _ _ h1, h2]
    exact ⟨trivial, rfl⟩
  · simp only [Function.comp_apply, graphBox, hσ2, hf2]
  · obtain ⟨Z, hZ, hbZ, hs, -⟩ := id hD
    obtain ⟨δ, hδ, hδs⟩ := hbox.exists_thickening_subset_open (hZ.inter
      ((contDiffOn_graphBox hβ hfs hgs).continuousOn.isOpen_inter_preimage
        (hE.preimage (by fun_prop)) isOpen_interior)) fun p hp =>
        ⟨hbZ hp, hbE ⟨hp.1, hp.2.2⟩, (hε p hp).2.1⟩
    have hbδ := Metric.self_subset_thickening hδ box
    refine eventually_of_mem (Metric.isOpen_thickening.mem_nhdsSet.2 hbδ) (mem_iff_of_inter_subset
      Metric.isOpen_thickening (((convex_Icc _ _).prod ((convex_Icc _ _).prod
      (convex_Icc _ _))).thickening δ) (hs.continuousOn.mono fun p hp => ⟨(hδs hp).1, by
        simp [within]⟩) K.isClosedEmbedding₀.isClosed_range K.isClosedEmbedding₁.isClosed_range
      K.range_union (fun p hp h => ?_) ⟨_, hbδ (hb 0 (by norm_num)), by norm_num, ?_⟩
      ⟨_, hbδ (hb 1 (by norm_num)), by norm_num, ?_⟩)
    · have h1 : p.2.1 + β p.2.1 * g ε (p.1, p.2.2) = m (f ε p.1, ε * p.2.2) :=
        interior_subset (hδs hp).2.2 h
      have h2 : |g ε (p.1, p.2.2)| < 1 / 10 := (hδs hp).2.1.2.2
      have h3 : p.2.1 - 1 / 2 = (1 - β p.2.1) * g ε (p.1, p.2.2) := by
        simp only [g] at h1 ⊢
        linarith
      have h4 := hβ1 p.2.1 (by
        rw [h3, abs_mul, abs_of_nonneg (sub_nonneg.2 (hβI _).2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hβI p.2.1).1])).trans
          (by linarith))
      rw [h4, sub_self, zero_mul] at h3
      exact sub_eq_zero.1 h3
    · simp only [Function.comp_apply, graphBox, hf2, hg2, mul_zero, add_zero]
      exact hbot
    · simp only [Function.comp_apply, graphBox, hf2, hg2, mul_zero, add_zero]
      exact htop

end FurtherTheory.GraphHQFT.ColouredCobordism.Composite

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CutArc
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Narrowing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileCollar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Tilt
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Boxes that are cut off at the boundary of a piece

An arc of a piece of a manifold ends on its boundary, where a larger graph goes on.  It is thickened
such that its box is that of the larger graph, up to the boundary.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.CutBox`: the new boxes.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.CutArc.nonempty_cutBox`: there are such boxes.
-/

open Set Function Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (IsThick within box_subset_within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2} {j : V.W → W.W} {F E : Set Bool} {A : ℝ × ℝ × ℝ → V.W}
  {B : ℝ × ℝ × ℝ → W.W} {T : Bool → ℝ × ℝ × ℝ → W.W}

/-- The speed of the image of a curve in a piece. -/
theorem speed_comp_of_isPiece (H : IsPiece j) {c : ℝ → V.W}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0) :
    (speed fun z => j (c z)) = mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c 0) (speed c) := by
  have h := (HasMFDerivAt.comp (0 : ℝ) (g := j)
    (H.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt hc.hasMFDerivAt).mfderiv
  exact congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h

/-- The inclusion of a piece keeps and reflects the directions of curves through the same point. -/
theorem sameRay_speed_comp_iff (H : IsPiece j) {c c' : ℝ → V.W}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0)
    (hc' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c' 0) (h₀ : c 0 = c' 0) :
    SameRay ℝ (speed fun z => j (c z)) (speed fun z => j (c' z)) ↔
      SameRay ℝ (speed c) (speed c') := by
  rw [speed_comp_of_isPiece H hc, speed_comp_of_isPiece H hc', ← h₀]
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c 0)
  exact (bijective_mfderiv_of_isPreserving H.isPreserving (c 0)).1.sameRay_map_iff (f := D)

theorem speed_congr_of_eventuallyEq {c c' : ℝ → W.W} (h : c =ᶠ[𝓝 0] c') : speed c = speed c' :=
  DFunLike.congr_fun h.mfderiv_eq (1 : ℝ)

/-- The longer box in the piece. -/
def inside [Nonempty V.W] (j : V.W → W.W) (B : ℝ × ℝ × ℝ → W.W) (T : Bool → ℝ × ℝ × ℝ → W.W)
    (v : ℝ → ℝ) : ℝ × ℝ × ℝ → V.W :=
  invFun j ∘ prolonged B T ∘ lift v

namespace CutArc

variable [Nonempty V.W] (h : CutArc j F E A B T) (H : IsPiece j) {v : ℝ → ℝ} (hv : IsStretch E v)

include h H hv

theorem isThick_inside : IsThick V (F ∪ E) (inside j B T v) :=
  H.isThick_invFun (h.hasTails.isThick h.isThick h.disjoint hv) (h.eventually_mem_range_iff hv)

omit H in
theorem apply_inside {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    j (inside j B T v p) = prolonged B T (lift v p) :=
  invFun_eq (((h.eventually_mem_range_iff hv).self_of_nhdsSet p hp
    (box_subset_within _ hp)).2
      (box_subset_within _ hp))

omit H in
/-- The curve along the framing of the longer box. -/
theorem apply_inside_line {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (fun z => j (inside j B T v (1 / 2, u, z))) =ᶠ[𝓝 0] fun z => prolonged B T (1 / 2, v u, z) := by
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with z hz
  exact h.apply_inside hv ⟨by norm_num, hu, hz⟩

/-- The framing in a continuation. -/
theorem exists_sameRay_tail {e : Bool} (he : e ∈ E) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h₀ : inward e (v u) ≤ 0) : ∃ t ∈ Icc (0 : ℝ) 1, A (mid t) = inside j B T v (mid u) ∧
      SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => inside j B T v (1 / 2, u, z)) := by
  have h₁ : -(1 / 6) ≤ inward e (v u) := by
    rw [← hv.inward_level e he, hv.inward_le_inward_iff, inward_eq_zero_iff.2 rfl]
    exact inward_nonneg (mid_mem_box hu) e
  have hcol : lift v (mid u) ∈ FurtherTheorems.GraphHQFT.column :=
    ⟨(mid_mem_box hu).1, trivial, (mid_mem_box hu).2.2⟩
  have h₂ : prolonged B T =ᶠ[𝓝 (lift v (mid u))] T e := by
    rcases h₀.lt_or_eq with h₀ | h₀
    · exact prolonged_eventuallyEq_tail h₀
    · refine (h.hasTails.eventuallyEq hcol fun e' => ?_).trans
        (h.hasTails.eventually_eq e he _ hcol h₀).symm
      obtain rfl | rfl : e' = e ∨ e' = !e := by cases e <;> cases e' <;> simp
      · exact h₀.ge
      · rw [inward_not]
        exact sub_nonneg.2 (h₀.trans_le zero_le_one)
  obtain ⟨t, ht, hA, hr⟩ := h.exists_tail e he (v u) ⟨h₁, h₀⟩
  have h₃ : A (mid t) = inside j B T v (mid u) := H.isClosedEmbedding.injective (by
    rw [h.apply_inside hv (mid_mem_box hu), hA, h₂.self_of_nhds]
    rfl)
  refine ⟨t, ht, h₃, ?_⟩
  have hc : Continuous fun z : ℝ => ((1 / 2, v u, z) : ℝ × ℝ × ℝ) := by fun_prop
  have h₄ : (fun z => j (inside j B T v (1 / 2, u, z))) =ᶠ[𝓝 0] fun z => T e (1 / 2, v u, z) :=
    (h.apply_inside_line hv hu).trans (hc.continuousAt.eventually h₂)
  rw [← sameRay_speed_comp_iff H (h.isThick_left.mdifferentiableAt_line (a := (1 / 2, t))
    (mid_mem_box ht)) ((h.isThick_inside H hv).mdifferentiableAt_line (a := (1 / 2, u))
      (mid_mem_box hu)) h₃, speed_congr_of_eventuallyEq h₄]
  exact hr

omit H in
/-- The strip in the given box. -/
theorem exists_line_inside {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h₀ : ∀ e, 0 ≤ inward e (v u)) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      j (A (1 / 2, t, b * z)) = j (inside j B T v (1 / 2, u, z)) ∧
        (t = v u ∨ ∃ e ∈ E, |v u - level e| < 1 / 2 ∧ |t - level e| < 1 / 2) := by
  obtain ⟨b, hb, H⟩ := h.exists_line (v u) ⟨h₀ false, sub_nonneg.1 (h₀ true)⟩
  refine ⟨b, hb, fun z hz => ?_⟩
  obtain ⟨t, ht, hj, ht'⟩ := H z hz
  refine ⟨t, ht, ?_, ht'⟩
  rw [h.apply_inside hv ⟨by norm_num, hu, hz⟩, hj]
  exact (prolonged_of_mem h₀).symm

omit h H in
theorem inward_nonneg_of_notMem {e : Bool} (he : e ∉ E) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ inward e (v u) := by
  have := hv.inward_le_inward_iff.2
    ((inward_eq_zero_iff.2 rfl).trans_le (inward_nonneg (mid_mem_box hu) e))
  rwa [hv.eq_self_of_notMem he (by rw [inward_eq_zero_iff.2 rfl]; norm_num),
    inward_eq_zero_iff.2 rfl] at this

/-- Away from the ends in `E` the heights are kept. -/
theorem sameRay_of_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hE : ∀ e ∈ E, 1 / 2 ≤ inward e u) :
    A (mid u) = inside j B T v (mid u) ∧
      SameRay ℝ (speed fun z => A (1 / 2, u, z)) (speed fun z => inside j B T v (1 / 2, u, z)) := by
  have hvu : v u = u := hv.eq_self u hE
  obtain ⟨b, hb, hl⟩ := h.exists_line_inside hv hu fun e =>
    hvu.symm ▸ inward_nonneg (mid_mem_box hu) e
  have hl' : ∀ z ∈ Icc (-1 : ℝ) 1, A (1 / 2, u, b * z) = inside j B T v (1 / 2, u, z) := by
    intro z hz
    obtain ⟨t, ht, hj, ht' | ⟨e, he, ht', -⟩⟩ := hl z hz
    · rw [ht', hvu] at hj
      exact H.isClosedEmbedding.injective hj
    · have h₁ := hE e he
      have h₂ := inward_nonneg (mid_mem_box hu) e
      rw [hvu] at ht'
      have h₃ : |u - level e| = inward e u := by
        cases e
        · exact (congrArg _ (sub_zero u)).trans (abs_of_nonneg hu.1)
        · exact (abs_sub_comm u 1).trans (abs_of_nonneg (sub_nonneg.2 hu.2))
      rw [h₃] at ht'
      exact (ht'.not_ge h₁).elim
  have h₀ := hl' 0 (by norm_num)
  rw [mul_zero] at h₀
  refine ⟨h₀, ?_⟩
  have h₁ := speed_congr_of_eventuallyEq (c := fun z => A (1 / 2, u, b * z))
    (c' := fun z => inside j B T v (1 / 2, u, z)) (by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] using hl')
  exact h₁ ▸ sameRay_speed_mul (fun z => A (1 / 2, u, z)) hb.1

/-- Near the ends both have the same framing. -/
theorem exists_sameRay_near (e : Bool) : ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ u ∈ Icc (0 : ℝ) 1, inward e u < δ →
    ∃ t ∈ Icc (0 : ℝ) 1, A (mid t) = inside j B T v (mid u) ∧
      SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => inside j B T v (1 / 2, u, z)) := by
  by_cases he : e ∈ E
  · have hc : Continuous fun t => inward e (v t) := by
      have := hv.contDiff.continuous
      cases e <;> simp only [inward, cond_true, cond_false] <;> fun_prop
    have h₀ : ∀ᶠ t in 𝓝 (level e), inward e (v t) < 0 :=
      (isOpen_Iio.preimage hc).mem_nhds (by
        rw [mem_preimage, hv.inward_level e he]
        norm_num)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h₀
    refine ⟨min δ (1 / 2), by positivity, min_le_right _ _, fun u hu hue =>
      h.exists_sameRay_tail H hv he hu (hδ' ?_).le⟩
    have h₁ : |u - level e| = inward e u := by
      cases e
      · exact (congrArg _ (sub_zero u)).trans (abs_of_nonneg hu.1)
      · exact (abs_sub_comm u 1).trans (abs_of_nonneg (sub_nonneg.2 hu.2))
    rw [Real.dist_eq, h₁]
    exact hue.trans_le (min_le_left _ _)
  · refine ⟨1 / 2, by norm_num, le_rfl, fun u hu hue => ⟨u, hu, h.sameRay_of_le H hv hu ?_⟩⟩
    intro e' he'
    obtain rfl : e' = !e := by cases e <;> cases e' <;> simp_all
    rw [inward_not]
    linarith

/-- Every point of the middle line of the longer box is on the middle line of the arc. -/
theorem exists_mid_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, A (mid t) = inside j B T v (mid u) := by
  by_cases h₀ : ∀ e, 0 ≤ inward e (v u)
  · obtain ⟨b, -, hl⟩ := h.exists_line_inside hv hu h₀
    obtain ⟨t, ht, hj, -⟩ := hl 0 (by norm_num)
    rw [mul_zero] at hj
    exact ⟨t, ht, H.isClosedEmbedding.injective hj⟩
  · push Not at h₀
    obtain ⟨e, he⟩ := h₀
    have hE : e ∈ E := by_contra fun hE => he.not_ge (inward_nonneg_of_notMem hv hE hu)
    obtain ⟨t, ht, hA, -⟩ := h.exists_sameRay_tail H hv hE hu he.le
    exact ⟨t, ht, hA⟩

/-- **The heights along the common middle line.** -/
theorem exists_heights : ∃ θ : ℝ → ℝ, SurjOn θ (Icc 0 1) (Icc 0 1) ∧ InjOn θ (Icc 0 1) ∧
    (∀ e, θ (level e) = level e) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, θ u ∈ Icc (0 : ℝ) 1 ∧ A (mid (θ u)) = inside j B T v (mid u) := by
  have hB := h.isThick_inside H hv
  have hA := h.isThick_left
  have hcont : ∀ {f : ℝ × ℝ × ℝ → V.W}, IsThick V (F ∪ E) f → ContinuousOn f box :=
    fun h p hp => (h.contMDiffWithinAt hp).continuousWithinAt.mono
      (box_subset_within _)
  have hc : Continuous fun k : unitInterval => inside j B T v (mid k) :=
    continuousOn_univ.1 ((hcont hB).comp
      (continuous_mid.comp continuous_subtype_val).continuousOn fun k _ => mid_mem_box k.2)
  obtain ⟨θ, hθ⟩ := exists_continuous_height (hcont hA)
    hA.injOn_box (s := fun _ : unitInterval => 1 / 2) (z := fun _ => 0) (fun _ => by norm_num)
      (fun _ => by norm_num) hc fun k => by
        obtain ⟨t, ht, h⟩ := h.exists_mid_eq H hv k.2
        exact ⟨t, ht, h.symm⟩
  have hi : Injective θ := fun k k' hk => by
    have h₁ := (hθ k).trans ((congrArg (fun t : unitInterval => A (mid t)) hk).trans (hθ k').symm)
    exact Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (hB.injOn_box (mid_mem_box k.2) (mid_mem_box k'.2) h₁))
  -- a height above the middle that stays there
  have heq : ∀ {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1),
      A (mid t) = inside j B T v (mid u) → θ ⟨u, hu⟩ = ⟨t, ht⟩ := fun {t u} ht hu he =>
    Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hA.injOn_box
      (mid_mem_box (θ ⟨u, hu⟩).2) (mid_mem_box ht) ((hθ ⟨u, hu⟩).symm.trans he.symm)))
  have hhalf : θ ⟨1 / 2, by norm_num⟩ = ⟨1 / 2, by norm_num⟩ := heq _ _
    (h.sameRay_of_le H hv (by norm_num) fun e _ => by cases e <;> norm_num [inward]).1
  have hmono : StrictMono θ := by
    refine (θ.continuous.strictMono_of_inj_boundedOrder' hi).resolve_right fun ha => ?_
    have h₁ : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), v t < 1 ∧ t < 1 :=
      ((hv.contDiff.continuous.continuousAt.eventually_lt_const
        (by rw [hv.half]; norm_num)).and (gt_mem_nhds (by norm_num)))
    obtain ⟨u, ⟨hu₁, hu₂⟩, hu₃⟩ := (h₁.and_frequently (frequently_gt_nhds _)).exists
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hu₂.le⟩
    have hvu : 1 / 2 < v u := by
      rw [← hv.half]
      exact hv.strictMono hu₃
    obtain ⟨b, -, hl⟩ := h.exists_line_inside hv hu fun e => by
      cases e <;> simp only [inward, cond_true, cond_false] <;> linarith
    obtain ⟨t, ht, hj, ht'⟩ := hl 0 (by norm_num)
    rw [mul_zero] at hj
    have h₂ : 1 / 2 < t := by
      rcases ht' with rfl | ⟨e, -, he, he'⟩
      · exact hvu
      · rw [abs_lt] at he he'
        cases e <;> simp only [level] at he he' <;> norm_num at he he' <;> linarith
    have h₃ := ha (show (⟨1 / 2, by norm_num⟩ : unitInterval) < ⟨u, hu⟩ from hu₃)
    rw [hhalf, heq ht hu (H.isClosedEmbedding.injective hj)] at h₃
    exact lt_asymm h₂ h₃
  have hlev : ∀ e, θ ⟨level e, level_mem_Icc e⟩ = ⟨level e, level_mem_Icc e⟩ := fun e => by
    by_cases he : e ∈ E
    · obtain ⟨U, -, hU, -, -, hB'⟩ := hB
      obtain ⟨U', -, hU', -, -, hA'⟩ := hA
      have h₁ := (hB' (mid (level e)) ⟨hU (mid_mem_box (level_mem_Icc e)),
        box_subset_within _ (mid_mem_box (level_mem_Icc e))⟩).2.1.2
          ⟨e, .inr he, rfl⟩
      have h₂ : inside j B T v (mid (level e)) = A (mid (θ ⟨level e, level_mem_Icc e⟩)) :=
        hθ ⟨level e, level_mem_Icc e⟩
      rw [h₂] at h₁
      obtain ⟨e', -, he'⟩ := (hA' _ ⟨hU' (mid_mem_box (θ _).2),
        box_subset_within _ (mid_mem_box (θ _).2)⟩).2.1.1 h₁
      have he' : ((θ ⟨level e, level_mem_Icc e⟩ : unitInterval) : ℝ) = level e' := he'
      refine Subtype.ext (he'.trans ?_)
      by_contra hne
      cases e
      · have h₃ := hmono (show (⟨level false, level_mem_Icc false⟩ : unitInterval) <
          ⟨1 / 2, by norm_num⟩ from show (0 : ℝ) < 1 / 2 by norm_num)
        rw [hhalf, ← Subtype.coe_lt_coe, he'] at h₃
        cases e'
        · exact hne rfl
        · norm_num [level] at h₃
      · have h₃ := hmono (show (⟨1 / 2, by norm_num⟩ : unitInterval) <
          ⟨level true, level_mem_Icc true⟩ from show (1 / 2 : ℝ) < 1 by norm_num)
        rw [hhalf, ← Subtype.coe_lt_coe, he'] at h₃
        cases e'
        · norm_num [level] at h₃
        · exact hne rfl
    · refine heq _ _ (h.sameRay_of_le H hv (level_mem_Icc e) fun e' he' => ?_).1
      obtain rfl : e' = !e := by cases e <;> cases e' <;> simp_all
      rw [inward_not, inward_eq_zero_iff.2 rfl]
      norm_num
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ → ℝ, ∀ u (hu : u ∈ Icc (0 : ℝ) 1), θ' u = θ ⟨u, hu⟩ :=
    ⟨fun u => θ (projIcc 0 1 zero_le_one u), fun u hu => by simp only [projIcc_of_mem _ hu]⟩
  refine ⟨θ', fun t ht => ?_, fun u hu u' hu' he => ?_, fun e => ?_, fun u hu => ⟨?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := mem_range_of_exists_le_of_exists_ge θ.continuous
      (c := (⟨t, ht⟩ : unitInterval)) ⟨_, (hlev false).trans_le ht.1⟩
        ⟨_, LE.le.trans ht.2 (hlev true).ge⟩
    exact ⟨k, k.2, (hθ' k k.2).trans (congrArg Subtype.val hk)⟩
  · rw [hθ' u hu, hθ' u' hu'] at he
    exact congrArg Subtype.val (hi (Subtype.ext he))
  · rw [hθ' _ (level_mem_Icc e), hlev]
  · rw [hθ' u hu]
    exact (θ _).2
  · rw [hθ' u hu]
    exact (hθ ⟨u, hu⟩).symm

end CutArc

/-- **The box of an arc that is cut off at the boundary of a piece**: at its ends in `E` it goes on
in the boxes that leave the piece, with other heights.  It has the middle line and the framing of
the arc. -/
structure CutBox (j : V.W → W.W) (F E : Set Bool) (A : ℝ × ℝ × ℝ → V.W) (B : ℝ × ℝ × ℝ → W.W)
    (T : Bool → ℝ × ℝ × ℝ → W.W) where
  /-- The new box. -/
  toFun : ℝ × ℝ × ℝ → V.W
  isThick : IsThick V (F ∪ E) toFun
  /-- The heights of its points in the longer box. -/
  height : ℝ × ℝ × ℝ → ℝ
  exists_isHeight : ∃ η > 0, IsHeight height η
  apply_eq : ∀ᶠ p in 𝓝ˢ box, p ∈ within (F ∪ E) →
    j (toFun p) = prolonged B T (withHeight height p)
  height_level : ∀ e ∈ E, ∀ s z, inward e (height (s, level e, z)) = -(1 / 6)
  height_eq : ∀ s u z, (∀ e ∈ E, 1 / 2 ≤ inward e u) → height (s, u, z) = u
  image_midline : toFun '' midline = A '' midline
  mid_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, A (mid t) = toFun (mid u) →
    (∀ b, t = level b ↔ u = level b) ∧
      SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => toFun (1 / 2, u, z))

/-- **Arcs can be cut off at the boundary of a piece.** -/
theorem CutArc.nonempty_cutBox (h : CutArc j F E A B T) (H : IsPiece j) :
    Nonempty (CutBox j F E A B T) := by
  have : Nonempty V.W := ⟨A 0⟩
  obtain ⟨v, hv⟩ := exists_isStretch E
  have hA := h.isThick_left
  have hB := h.isThick_inside H hv
  choose δ hδ hδ' hnear using h.exists_sameRay_near H hv
  have hnear' : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, inward e u < δ e → ∀ t ∈ Icc (0 : ℝ) 1,
      A (mid t) = inside j B T v (mid u) → SameRay ℝ (speed fun z => A (1 / 2, t, z))
        (speed fun z => inside j B T v (1 / 2, u, z)) := fun e u hu hue t ht he => by
    obtain ⟨t', ht', he', hr⟩ := hnear e u hu hue
    obtain rfl : t = t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (hA.injOn_box (mid_mem_box ht) (mid_mem_box ht') (he.trans he'.symm))
    exact hr
  obtain ⟨l, η, hη, hl, hmid, hfix, hray⟩ := exists_tilt hA hB
    (lt_min (hδ false) (hδ true)) fun u hu => by
      by_cases hu' : u ∈ Icc (min (δ false) (δ true)) (1 - min (δ false) (δ true))
      · by_cases h₀ : ∀ e, 0 ≤ inward e (v u)
        · obtain ⟨b, hb, H'⟩ := h.exists_line_inside hv hu h₀
          obtain ⟨t, ht, hj, -⟩ := H' 0 (by norm_num)
          rw [mul_zero] at hj
          refine ⟨t, ht, H.isClosedEmbedding.injective hj, .inr ⟨hu', b, hb.1, ?_⟩⟩
          filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with z hz
          obtain ⟨t, ht, hj, -⟩ := H' z hz
          exact ⟨t, ht, H.isClosedEmbedding.injective hj⟩
        · push Not at h₀
          obtain ⟨e, he⟩ := h₀
          have hE : e ∈ E := by_contra fun hE => he.not_ge (inward_nonneg_of_notMem hv hE hu)
          obtain ⟨t, ht, hA, hr⟩ := h.exists_sameRay_tail H hv hE hu he.le
          exact ⟨t, ht, hA, .inl hr⟩
      · obtain ⟨e, he⟩ : ∃ e, inward e u < δ e := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hu'
          rcases hu' with hu' | hu'
          · exact ⟨false, hu'.trans_le (min_le_left _ _)⟩
          · exact ⟨true, show 1 - u < _ by linarith [min_le_right (δ false) (δ true)]⟩
        obtain ⟨t, ht, hA, hr⟩ := hnear e u hu he
        exact ⟨t, ht, hA, .inl hr⟩
  have hlev : ∀ e s z, l (s, level e, z) = level e := fun e s z =>
    hfix _ (fun t ht hu he => hnear' e _ hu (by rw [inward_eq_zero_iff.2 rfl]; exact hδ e) t ht he)
      s z
  obtain ⟨θ, hθs, hθi, hθe, hθ⟩ := h.exists_heights H hv
  have hmid' : ∀ u, (inside j B T v ∘ withHeight l) (mid u) = inside j B T v (mid u) := fun u => by
    rw [comp_apply, withHeight, show l (mid u) = u from hmid (1 / 2) u]
    rfl
  have hin : ∀ p ∈ wideBox η, ∀ e, 0 ≤ inward e p.2.1 → 0 ≤ inward e (l p) := fun p hp e he => by
    have hm := hl.strictMonoOn hp.1 hp.2.2
    have hm' : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-η) (1 + η) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    cases e
    · exact (hlev false p.1 p.2.2).ge.trans
        ((hm.le_iff_le (hm' _ (level_mem_Icc false)) hp.2.1).2 he)
    · exact sub_nonneg.2 (((hm.le_iff_le hp.2.1 (hm' _ (level_mem_Icc true))).2
        (sub_nonneg.1 he)).trans (hlev true p.1 p.2.2).le)
  have huniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, A (mid t) = inside j B T v (mid u) →
      t = θ u := fun t ht u hu he => congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (hA.injOn_box (mid_mem_box ht) (mid_mem_box (hθ u hu).1) (he.trans (hθ u hu).2.symm))
  refine ⟨inside j B T v ∘ withHeight l,
    isThick_withHeight hB hη hl fun i => .inr ⟨Iff.rfl, hlev i⟩, v ∘ l,
    ⟨η, hη, ?_, fun p hp => ?_⟩, ?_, fun e he s z => ?_, fun s u z hu => ?_, ?_,
    fun t ht u hu he => ⟨fun b => ?_, ?_⟩⟩
  · exact hv.contDiff.comp_contDiffOn hl.contDiffOn
  · have hd := (((hv.contDiff.differentiable (by simp)) (l p)).hasDerivAt).comp_hasFDerivAt p
      (hl.hasFDerivAt hp)
    rw [hd.fderiv]
    exact mul_pos (hv.deriv_pos _) (hl.pos p hp)
  · rw [eventually_nhdsSet_iff_forall]
    intro p hp
    have hp' := (isOpen_wideBox η).mem_nhds (box_subset_wideBox hη hp)
    have hc : ContinuousAt (withHeight l) p := continuousAt_fst.prodMk
      ((hl.contDiffOn.continuousOn.continuousAt hp').prodMk continuousAt_snd.snd)
    have hpb : withHeight l p ∈ box := ⟨hp.1,
      ⟨hin p (mem_of_mem_nhds hp') false hp.2.1.1,
        sub_nonneg.1 (hin p (mem_of_mem_nhds hp') true (sub_nonneg.2 hp.2.1.2))⟩, hp.2.2⟩
    filter_upwards [hp', hc.eventually
      ((eventually_nhdsSet_iff_forall.1 (h.eventually_mem_range_iff hv)) _ hpb)] with q hq hq' hw
    have hw' : ∀ e ∈ F ∪ E, 0 ≤ inward e (l q) := fun e he =>
      hin q hq e (mem_within_iff_inward.1 hw e he)
    exact invFun_eq ((hq' (mem_within_iff_inward.2 fun e he => hw' e (.inl he))).2
      (mem_within_iff_inward.2 fun e he => hw' e (.inr he)))
  · rw [comp_apply, hlev, hv.inward_level e he]
  · have hlu : l (s, u, z) = u := hfix u (fun t ht hu' he => by
      obtain ⟨he', hr⟩ := h.sameRay_of_le H hv hu' hu
      rwa [huniq t ht u hu' he, ← huniq u hu' u hu' he']) s z
    rw [comp_apply, hlu, hv.eq_self u hu]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, (hθ u hu).1, rfl⟩, (hθ u hu).2.trans (hmid' u).symm⟩
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hθs ht
      exact ⟨_, ⟨u, hu, rfl⟩, (hmid' u).trans (hθ u hu).2.symm⟩
  · rw [huniq t ht u hu (he.trans (hmid' u))]
    exact ⟨fun hb => hθi hu (level_mem_Icc b) (hb.trans (hθe b).symm), fun hb => by
      rw [hb, hθe]⟩
  · exact hray t ht u hu (he.trans (hmid' u))

namespace CutBox

variable (b : CutBox j F E A B T)

theorem apply {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    j (b.toFun p) = prolonged B T (withHeight b.height p) :=
  b.apply_eq.self_of_nhdsSet p hp (box_subset_within _ hp)

/-- The middle line has the same ends. -/
theorem apply_level (e : Bool) : b.toFun (mid (level e)) = A (mid (level e)) := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := b.image_midline.subset
    (mem_image_of_mem _ (mem_image_of_mem mid (level_mem_Icc e)))
  rw [← h, ((b.mid_eq t ht _ (level_mem_Icc e) h).1 e).2 rfl]

theorem height_half (s z : ℝ) : b.height (s, 1 / 2, z) = 1 / 2 :=
  b.height_eq s _ z fun e _ => by cases e <;> norm_num [inward]

theorem height_of_notMem {e : Bool} (he : e ∉ E) {t : ℝ} (ht : inward e t ≤ 1 / 2) (s z : ℝ) :
    b.height (s, t, z) = t :=
  b.height_eq s t z fun e' he' => by
    obtain rfl : e' = !e := by cases e <;> cases e' <;> simp_all
    rw [inward_not]
    linarith

variable {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)

include hs hz

theorem strictMonoOn_height : StrictMonoOn (fun t => b.height (s, t, z)) (Icc 0 1) := by
  obtain ⟨η, hη, h⟩ := b.exists_isHeight
  exact (h.strictMonoOn ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [hz.1], by linarith [hz.2]⟩).mono
      (Icc_subset_Ioo (by linarith) (by linarith))

theorem continuousOn_height : ContinuousOn (fun t => b.height (s, t, z)) (Icc 0 1) := by
  obtain ⟨η, hη, h⟩ := b.exists_isHeight
  exact h.contDiffOn.continuousOn.comp (by fun_prop) fun t ht =>
    box_subset_wideBox hη ⟨hs, ht, hz⟩

theorem inward_height_le_iff (e : Bool) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) :
    inward e (b.height (s, t, z)) ≤ inward e (b.height (s, t', z)) ↔ inward e t ≤ inward e t' := by
  have h := b.strictMonoOn_height hs hz
  cases e
  · exact h.le_iff_le ht ht'
  · exact (sub_le_sub_iff_left 1).trans ((h.le_iff_le ht' ht).trans (sub_le_sub_iff_left 1).symm)

/-- The heights of the new box. -/
theorem height_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (e : Bool) :
    (e ∈ E → -(1 / 6) ≤ inward e (b.height (s, t, z))) ∧
      (e ∉ E → 0 ≤ inward e (b.height (s, t, z))) := by
  have h := (b.inward_height_le_iff hs hz e (level_mem_Icc e) ht).2
    ((inward_eq_zero_iff.2 rfl).trans_le (inward_nonneg (mid_mem_box ht) e))
  refine ⟨fun he => (b.height_level e he s z).symm.trans_le h, fun he => ?_⟩
  rwa [b.height_of_notMem he (by rw [inward_eq_zero_iff.2 rfl]; norm_num),
    inward_eq_zero_iff.2 rfl] at h

/-- Every height up to the ends of the longer box is taken. -/
theorem exists_height_eq {w : ℝ} (hw : ∀ e, (e ∈ E → -(1 / 6) ≤ inward e w) ∧
    (e ∉ E → 0 ≤ inward e w)) : ∃ t ∈ Icc (0 : ℝ) 1, b.height (s, t, z) = w := by
  have h : ∀ e, inward e (b.height (s, level e, z)) ≤ inward e w := fun e => by
    by_cases he : e ∈ E
    · exact (b.height_level e he s z).trans_le ((hw e).1 he)
    · rw [b.height_of_notMem he (by rw [inward_eq_zero_iff.2 rfl]; norm_num),
        inward_eq_zero_iff.2 rfl]
      exact (hw e).2 he
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le_one (b.continuousOn_height hs hz)
    ⟨h false, (sub_le_sub_iff_left 1).1 (h true)⟩
  exact ⟨t, ht, h⟩

/-- The height is at an end or in the half next to it when the height in the longer box is. -/
theorem inward_height_lt_iff (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    inward e (b.height (s, t, z)) < 1 / 2 ↔ inward e t < 1 / 2 := by
  have h₁ : inward e (1 / 2) = 1 / 2 := by cases e <;> norm_num [inward]
  have h := b.inward_height_le_iff hs hz e (t := 1 / 2) (by norm_num) ht
  rw [b.height_half, h₁] at h
  exact not_le.symm.trans ((not_congr h).trans not_le)

end CutBox

end FurtherTheorems.GraphHQFT.Thickening

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ArcPair
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.HeightChange

/-!
# Tilted levels of thick boxes

The framings of two thick boxes along their common middle line may differ by a part along this line.
Then the levels of one of them can be tilted, so that both have the same framing.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_isHeight_of_slope`: levels with a given slope along the
  middle line.
* `FurtherTheorems.GraphHQFT.Thickening.exists_change`: two thick boxes differ by a smooth map of space
  off their ends.
* `FurtherTheorems.GraphHQFT.Thickening.exists_tilt`: the tilted levels.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (IsThick)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2}

/-- The velocity of the image of a curve. -/
theorem speed_comp {A : ℝ × ℝ × ℝ → W.W} {c : ℝ → ℝ × ℝ × ℝ} {p v : ℝ × ℝ × ℝ} (hp : c 0 = p)
    (hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) A p) (hc : HasDerivAt c v 0) :
    speed (fun z => A (c z)) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) A p v := by
  subst hp
  have h := (HasMFDerivAt.comp (0 : ℝ) (g := A) hA.hasMFDerivAt
    hc.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) A (c 0)) (one_smul ℝ v)

/-- **Levels with a given slope** `m` along the middle line. -/
theorem exists_isHeight_of_slope {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (hs : HasCompactSupport m) :
    ∃ l : ℝ × ℝ × ℝ → ℝ, IsHeight l 1 ∧ (∀ s u, l (s, u, 0) = u) ∧
      (∀ u, m u = 0 → ∀ s z, l (s, u, z) = u) ∧
      ∀ s u, HasDerivAt (fun z => l (s, u, z)) (m u) 0 := by
  obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous (hm.continuous_deriv (by simp))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set ρ : ℝ → ℝ := fun z => z / (1 + ((C + 1) * z) ^ 2) with hρ
  have hpos : ∀ z : ℝ, 0 < 1 + ((C + 1) * z) ^ 2 := fun z => by positivity
  have hρc : ContDiff ℝ ∞ ρ := contDiff_id.div (by fun_prop) fun z => (hpos z).ne'
  have hρ₁ : ∀ z, |ρ z| * (C + 1) < 1 := fun z => by
    rw [hρ, abs_div, abs_of_pos (hpos z), div_mul_eq_mul_div, div_lt_one (hpos z),
      ← sq_abs ((C + 1) * z), abs_mul, abs_of_nonneg (show 0 ≤ C + 1 by linarith)]
    nlinarith [sq_nonneg ((C + 1) * |z| - 1)]
  have hρ₀ : HasDerivAt ρ 1 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).fun_div
      ((((hasDerivAt_id' (0 : ℝ)).const_mul (C + 1)).fun_pow 2).const_add 1) (hpos 0).ne'
    simpa using h
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 + ρ p.2.2 * m p.2.1 := by fun_prop
  refine ⟨fun p => p.2.1 + ρ p.2.2 * m p.2.1, ⟨hl.contDiffOn, fun p _ => ?_⟩, fun s u => ?_,
    fun u hu s z => ?_, fun s u => ?_⟩
  · have hd := (hm.differentiable (by simp) p.2.1).hasDerivAt
    rw [fderiv_up (hl.differentiable (by simp) p)
      ((hasDerivAt_id p.2.1).add (hd.const_mul (ρ p.2.2)))]
    have h₁ : |ρ p.2.2 * deriv m p.2.1| ≤ |ρ p.2.2| * (C + 1) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hC p.2.1).trans (by linarith)) (abs_nonneg _)
    linarith [(abs_lt.1 (h₁.trans_lt (hρ₁ p.2.2))).1]
  · simp [hρ]
  · simp [hu]
  · simpa using (hρ₀.mul_const (m u)).const_add u

/-- **The change between two thick boxes** off their ends.  It carries the points of `B` to those of
`A` at the same place. -/
theorem exists_change {F : Set Bool} {A B : ℝ × ℝ × ℝ → W.W} (hA : IsThick W F A)
    (hB : IsThick W F B) : ∃ (N : Set (ℝ × ℝ × ℝ)) (Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen N ∧
      (∀ p ∈ N, ContDiffAt ℝ ∞ Q p ∧ Injective (fderiv ℝ Q p) ∧ A (Q p) = B p ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ A (Q p)) ∧
      ∀ p ∈ box, p.2.1 ∈ Ioo (0 : ℝ) 1 → ∀ q ∈ box, A q = B p → p ∈ N ∧ Q p = q := by
  obtain ⟨V, hV, hbV, hVi, hVd⟩ := exists_isLocalDiffeomorphAt hA
  obtain ⟨O, hO, hbO, -, hOd⟩ := exists_isLocalDiffeomorphAt hB
  have hQ : ∀ p ∈ O ∩ B ⁻¹' (A '' V), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (invFunOn A V ∘ B) p := by
    rintro p ⟨hp, q, hq, hqp⟩
    exact IsLocalDiffeomorphAt.comp (hf := hOd p hp)
      (hg := hqp ▸ Manifold.isLocalDiffeomorphAt_invFunOn hV hVi hq (hVd q hq))
  refine ⟨O ∩ B ⁻¹' (A '' V), invFunOn A V ∘ B, ContinuousOn.isOpen_inter_preimage
    (fun y hy => (hOd y hy).contMDiffAt.continuousAt.continuousWithinAt) hO
      (Manifold.isOpen_image_of_isLocalDiffeomorphAt hV hVd), fun p hp =>
    ⟨contMDiffAt_iff_contDiffAt.1 (hQ p hp).contMDiffAt, ?_, invFunOn_eq hp.2,
      hVd _ (invFunOn_mem hp.2)⟩, fun p hp hpt q hq hqp => ?_⟩
  · rw [← mfderiv_eq_fderiv]
    exact ((hQ p hp).mfderivToContinuousLinearEquiv (by simp)).injective
  · have hpF : ∀ e ∈ F, p.2.1 ≠ level e
      | false, _ => hpt.1.ne'
      | true, _ => hpt.2.ne
    have hqV : q ∈ V := by
      obtain ⟨U, -, hbU, -, -, hA⟩ := hA
      obtain ⟨U', -, hbU', -, -, hB⟩ := hB
      refine hbV q hq fun e he hqe => ?_
      obtain ⟨e', he', hpe⟩ := (hB p ⟨hbU' hp, box_subset_within F hp⟩).2.1.1
        (hqp ▸ (hA q ⟨hbU hq, box_subset_within F hq⟩).2.1.2 ⟨e, he, hqe⟩)
      exact hpF e' he' hpe
    exact ⟨⟨hbO p hp hpF, q, hqV, hqp⟩, (congrArg _ hqp.symm).trans (hVi.leftInvOn_invFunOn hqV)⟩

/-- The velocity of a curve in the strip `s = 1 / 2` that runs across it with the speed `b`. -/
theorem fst_eq_zero_and_snd_eq {c : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {a b : ℝ} (hc : HasDerivAt c v a)
    (h : ∀ᶠ x in 𝓝 a, (c x).1 = 1 / 2 ∧ (c x).2.2 = b * x) : v.1 = 0 ∧ v.2.2 = b := by
  have h₁ : HasDerivAt (fun x => (c x).1) v.1 a :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt a hc
  have h₂ : HasDerivAt (fun x => (c x).2.2) v.2.2 a :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt a hc
  refine ⟨(h₁.congr_of_eventuallyEq (h.mono fun _ h => h.1.symm)).unique (hasDerivAt_const a _),
    (h₂.congr_of_eventuallyEq (h.mono fun _ h => h.2.symm)).unique ?_⟩
  simpa using (hasDerivAt_id' a).const_mul b

/-- **Tilting levels.**  The middle line of the thick box `B` runs on that of the thick box `A`, and
both have the same framing near its ends.  Elsewhere the curves across `B` may start in the strip of
`A` only.  Then the levels of `B` can be tilted such that both have the same framing.  They stay
where they have it already. -/
theorem exists_tilt {F : Set Bool} {A B : ℝ × ℝ × ℝ → W.W} (hA : IsThick W F A) (hB : IsThick W F B)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, A (mid t) = B (mid u) ∧
      (SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => B (1 / 2, u, z)) ∨
        u ∈ Icc δ (1 - δ) ∧ ∃ b > 0, ∀ᶠ z in 𝓝 (0 : ℝ), ∃ t' ∈ Icc (0 : ℝ) 1,
          A (1 / 2, t', b * z) = B (1 / 2, u, z))) :
    ∃ (l : ℝ × ℝ × ℝ → ℝ) (η : ℝ), 0 < η ∧ IsHeight l η ∧ (∀ s u, l (s, u, 0) = u) ∧
      (∀ u, (∀ t ∈ Icc (0 : ℝ) 1, u ∈ Icc (0 : ℝ) 1 → A (mid t) = B (mid u) →
        SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => B (1 / 2, u, z))) →
          ∀ s z, l (s, u, z) = u) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, A (mid t) = B (mid u) →
        SameRay ℝ (speed fun z => A (1 / 2, t, z))
          (speed fun z => B (withHeight l (1 / 2, u, z))) := by
  obtain ⟨N, Q, hN, hQ, hq⟩ := exists_change hA hB
  have hmb : ∀ t ∈ Ioo (0 : ℝ) 1, mid t ∈ box := fun t ht => mid_mem_box (Ioo_subset_Icc_self ht)
  have hmN : ∀ u ∈ Ioo (0 : ℝ) 1, mid u ∈ N := fun u hu => by
    obtain ⟨t, ht, hAB, -⟩ := h u (Ioo_subset_Icc_self hu)
    exact (hq _ (hmb u hu) hu _ (mid_mem_box ht) hAB).1
  set D : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun u => fderiv ℝ Q (mid u)
  have hD : ∀ u ∈ Ioo (0 : ℝ) 1, HasFDerivAt Q (D u) (mid u) := fun u hu =>
    ((hQ _ (hmN u hu)).1.differentiableAt (by simp)).hasFDerivAt
  -- the change along the middle line
  have hup : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ c, c ≠ 0 ∧ D u (0, 1, 0) = (0, c, 0) := by
    intro u hu
    have h₁ : HasDerivAt (fun u => Q (mid u)) (D u (0, 1, 0)) u :=
      (hD u hu).comp_hasDerivAt u ((hasDerivAt_const u (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ))))
    obtain ⟨h₂, h₃⟩ := fst_eq_zero_and_snd_eq (b := 0) h₁ <| by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      obtain ⟨t, ht, hAB, -⟩ := h v (Ioo_subset_Icc_self hv)
      rw [(hq _ (hmb v hv) hv _ (mid_mem_box ht) hAB).2, zero_mul]
      exact ⟨rfl, rfl⟩
    refine ⟨(D u (0, 1, 0)).2.1, fun hc => ?_, Prod.ext h₂ (Prod.ext rfl h₃)⟩
    have := (hQ _ (hmN u hu)).2.1 ((Prod.ext h₂ (Prod.ext hc h₃) : D u (0, 1, 0) = 0).trans
      (map_zero (D u)).symm)
    simp at this
  -- the curves that run along the framing
  have hray : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, A (mid t) = B (mid u) →
      ∀ (c : ℝ → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ), c 0 = mid u → HasDerivAt c v 0 →
        (SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => B (c z)) ↔
          SameRay ℝ (0, 0, 1) (D u v)) := by
    intro u hu t ht hAB c v hc hv
    have hQu : Q (mid u) = mid t := (hq _ (hmb u hu) hu _ (mid_mem_box ht) hAB).2
    have hAd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ A (mid t) :=
      hQu ▸ (hQ _ (hmN u hu)).2.2.2
    have hAm := hAd.contMDiffAt.mdifferentiableAt (by simp)
    have h₁ : (fun z => B (c z)) =ᶠ[𝓝 0] fun z => A (Q (c z)) :=
      (hv.continuousAt.eventually_mem (hc ▸ hN.mem_nhds (hmN u hu))).mono fun z hz =>
        (hQ _ hz).2.2.1.symm
    have h₂ : speed (fun z => B (c z)) = speed fun z => A (Q (c z)) :=
      DFunLike.congr_fun h₁.mfderiv_eq (1 : ℝ)
    have h₃ : HasDerivAt (fun z => Q (c z)) (D u v) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc ▸ hD u hu) hv
    rw [h₂, speed_comp (c := fun z => Q (c z)) (by rw [hc, hQu]) hAm h₃,
      speed_comp (c := fun z => (1 / 2, t, z)) rfl hAm ((hasDerivAt_const 0 (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)))]
    exact (hAd.mfderivToContinuousLinearEquiv (by simp)).injective.sameRay_map_iff
  -- the framing in the other box
  have hfr₀ : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, A (mid t) = B (mid u) →
      SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => B (1 / 2, u, z)) →
        ∃ b ≥ 0, D u (0, 0, 1) = (0, 0, b) := fun u hu t ht hAB hs => by
    obtain ⟨b, hb, hbu⟩ := ((hray u hu t ht hAB (fun z => (1 / 2, u, z)) _ rfl
      ((hasDerivAt_const 0 (1 / 2 : ℝ)).prodMk ((hasDerivAt_const 0 u).prodMk
        (hasDerivAt_id 0)))).1 hs).exists_nonneg_left (by simp)
    exact ⟨b, hb, by simp [← hbu]⟩
  have hfr : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ c, ∃ b > 0, D u (0, 0, 1) = (0, c, b) := fun u hu => by
    obtain ⟨t, ht, hAB, hs | ⟨-, b, hb, hz⟩⟩ := h u (Ioo_subset_Icc_self hu)
    · obtain ⟨b, hb, hbu⟩ := hfr₀ u hu t ht hAB hs
      refine ⟨0, b, hb.lt_of_ne' fun hb₀ => ?_, hbu⟩
      have := (hQ _ (hmN u hu)).2.1 ((hbu.trans (by rw [hb₀]; rfl)).trans (map_zero (D u)).symm)
      simp at this
    · have hc : HasDerivAt (fun z => Q (1 / 2, u, z)) (D u (0, 0, 1)) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD u hu) ((hasDerivAt_const 0 (1 / 2 : ℝ)).prodMk
          ((hasDerivAt_const 0 u).prodMk (hasDerivAt_id 0)))
      obtain ⟨h₁, h₂⟩ := fst_eq_zero_and_snd_eq hc (b := b) <| by
        have hb₁ : ∀ᶠ z : ℝ in 𝓝 0, b * z ∈ Icc (-1 : ℝ) 1 :=
          (continuous_const_mul b).continuousAt.eventually_mem (by
            rw [mul_zero]
            exact Icc_mem_nhds (by norm_num) one_pos)
        filter_upwards [hz, hb₁, Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos]
          with z ⟨t', ht', hz⟩ hbz hz₁
        rw [(hq (1 / 2, u, z) ⟨by norm_num, Ioo_subset_Icc_self hu, hz₁⟩ hu (1 / 2, t', b * z)
          ⟨by norm_num, ht', hbz⟩ hz).2]
        exact ⟨rfl, rfl⟩
      exact ⟨_, b, hb, Prod.ext h₁ (Prod.ext rfl h₂)⟩
  -- the slope
  set m : ℝ → ℝ := indicator (Ioo 0 1) fun u => -(D u (0, 0, 1)).2.1 / (D u (0, 1, 0)).2.1
  have hm₀ : ∀ u, (∀ t ∈ Icc (0 : ℝ) 1, u ∈ Icc (0 : ℝ) 1 → A (mid t) = B (mid u) →
      SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => B (1 / 2, u, z))) → m u = 0 := by
    refine fun u hs => indicator_apply_eq_zero.2 fun hu => ?_
    obtain ⟨t, ht, hAB, -⟩ := h u (Ioo_subset_Icc_self hu)
    obtain ⟨b, -, hb⟩ := hfr₀ u hu t ht hAB (hs t ht (Ioo_subset_Icc_self hu) hAB)
    simp [hb]
  have hm₁ : ∀ u ∉ Icc δ (1 - δ), ∀ t ∈ Icc (0 : ℝ) 1, u ∈ Icc (0 : ℝ) 1 → A (mid t) = B (mid u) →
      SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => B (1 / 2, u, z)) := by
    intro u hu t ht hu' hAB
    obtain ⟨t', ht', hAB', hs⟩ := h u hu'
    have : t' = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (hA.injOn_box (mid_mem_box ht') (mid_mem_box ht) (hAB'.trans hAB.symm))
    exact this ▸ hs.resolve_right fun h => hu h.1
  have hδ₀ : ∀ u ∈ Icc δ (1 - δ), u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨hδ.trans_le hu.1, by linarith [hu.2]⟩
  have hmc : ContDiff ℝ ∞ m := contDiff_iff_contDiffAt.2 fun u => by
    by_cases hu : u ∈ Icc δ (1 - δ)
    · have hDc (v : ℝ × ℝ × ℝ) : ContDiffAt ℝ ∞ (fun u => D u v) u := by
        refine ContDiffAt.clm_apply (ContDiffAt.comp u
          ((hQ _ (hmN u (hδ₀ u hu))).1.fderiv_right (by simp)) ?_) contDiffAt_const
        unfold mid
        fun_prop
      obtain ⟨c, hc, hcu⟩ := hup u (hδ₀ u hu)
      refine ((hDc (0, 0, 1)).snd.fst.neg.div (hDc (0, 1, 0)).snd.fst
        (by rwa [hcu])).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (hδ₀ u hu).1 (hδ₀ u hu).2] with v hv using indicator_of_mem hv _
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with v hv using hm₀ v (hm₁ v hv)
  obtain ⟨l, hl, hl₀, hlm, hld⟩ := exists_isHeight_of_slope hmc
    (HasCompactSupport.intro isCompact_Icc fun u hu => hm₀ u (hm₁ u hu))
  refine ⟨l, 1, one_pos, hl, hl₀, fun u hs => hlm u (hm₀ u hs), fun t ht u hu hAB => ?_⟩
  by_cases hu' : u ∈ Icc δ (1 - δ)
  · have hd : HasDerivAt (fun z => withHeight l (1 / 2, u, z)) (0, m u, 1) 0 :=
      (hasDerivAt_const 0 (1 / 2 : ℝ)).prodMk ((hld _ u).prodMk (hasDerivAt_id 0))
    rw [hray u (hδ₀ u hu') t ht hAB _ _ (by rw [withHeight, hl₀]; rfl) hd]
    obtain ⟨c, hc, hcu⟩ := hup u (hδ₀ u hu')
    obtain ⟨c', b, hb, hbu⟩ := hfr u (hδ₀ u hu')
    have hmu : m u = -c' / c := (indicator_of_mem (hδ₀ u hu') _).trans (by rw [hbu, hcu])
    have : D u (0, m u, 1) = b • (0, 0, 1) := by
      rw [show ((0, m u, 1) : ℝ × ℝ × ℝ) = m u • (0, 1, 0) + (0, 0, 1) by simp, map_add, map_smul,
        hcu, hbu, hmu]
      simp [hc]
    exact this ▸ SameRay.sameRay_pos_smul_right _ hb
  · have : ∀ z, withHeight l (1 / 2, u, z) = (1 / 2, u, z) := fun z => by
      rw [withHeight, hlm u (hm₀ u (hm₁ u hu'))]
    simp only [this]
    exact hm₁ u hu' t ht hu hAB

end FurtherTheorems.GraphHQFT.Thickening

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Along

/-!
# Boxes with given ends

A thick box runs along another one and starts at its lower end.  Then the other box can be made
narrower there, such that both have the same lower end.

## Main results

* `FurtherTheorems.GraphHQFT.RunsAlong.exists_lowerEnd`: the narrower box.
-/

open Set Filter Topology RibbonGraphB MonotoneInterpolation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {F F' : Set Bool} {f g : ℝ × ℝ × ℝ → W.W}

namespace RunsAlong

variable {h v : ℝ → ℝ} (H : RunsAlong f g h v)

include H

/-- **The lower end of a box is made that of a box along it.**  The new box runs along the old one,
at the heights `ρ`, and the other box runs along it with full depth.  The part above the other box
stays, at the heights `θ`. -/
theorem exists_lowerEnd (hf : IsThick W F f) (hg : IsThick W F' g) (hv : ContDiff ℝ ∞ v)
    (hv' : ∀ t, v t ∈ Ioc (0 : ℝ) 1) (hv₁ : ∀ t ≥ 1 / 2, v t = 1) (h₀ : h 0 = 0) (h₁ : h 1 < 1)
    (hF : false ∈ F ↔ false ∈ F') :
    ∃ (f' : ℝ × ℝ × ℝ → W.W) (ρ θ : ℝ → ℝ), IsThick W F f' ∧ RunsAlong f f' ρ v ∧
      ρ (1 / 2) = h (1 / 2) ∧ StrictMonoOn θ (Icc 0 1) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, θ y ∈ Icc (0 : ℝ) 1 ∧ ρ (θ y) = y) ∧ RunsAlong f' g (θ ∘ h) 1 ∧
      (∀ p, p.2.1 < 1 / 8 → f' p = g p) ∧ (∃ b < 1, ∀ p, b ≤ p.2.1 → f' p = f p) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, h (1 / 2) ≤ y → ∀ s z, f' (s, θ y, z) = f (s, y, z) := by
  obtain ⟨A, hAc, hA, hA', hh⟩ := H.exists_coord hf hg hv hv'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    norm_num
  have hm := (H.mapsTo h01.2.1).1
  -- the heights
  obtain ⟨φ, hφ, hφd, hφ₀, hφ₁⟩ := exists_contDiff_deriv_pos_of_le (a := (1 + h 1) / 2)
    (b := (3 + h 1) / 4) (f₀ := fun t => h 1 + (1 - h 1) / 2 * t) (f₁ := id) (by linarith)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) (by fun_prop) contDiff_id.contDiffOn
    (fun t _ => by simpa using h₁) (fun t _ => by simp) fun t ht => by
      simp only [id]
      nlinarith [ht.1, ht.2]
  have hφm := strictMono_of_deriv_pos hφd
  have hφh : ∀ t ∈ Icc (0 : ℝ) 1, h t ≤ φ t ∧ φ t ≤ 1 := fun t ht => by
    have h₂ := hφm.monotone ht.1
    have h₃ := hφm.monotone ht.2
    rw [hφ₀ 0 (by linarith)] at h₂
    rw [hφ₁ 1 (by linarith)] at h₃
    exact ⟨((H.strictMonoOn.monotoneOn ht h01.2.1 ht.2).trans (by simp)).trans h₂, h₃⟩
  set σ : ℝ → ℝ := switch (1 / 2) (5 / 8)
  have hσ : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1 := fun t => ⟨switch_nonneg _ _ t, switch_le_one _ _ t⟩
  have hσ₀ : ∀ t ≤ 1 / 2, σ t = 0 := fun t ht => switch_of_le (by norm_num) ht
  have hσ₁ : ∀ t ≥ 5 / 8, σ t = 1 := fun t ht => switch_of_ge (by norm_num) ht
  set ρ : ℝ → ℝ := fun t => h t + σ t * (φ t - h t) with hρ
  have hρh : ∀ t ≤ 1 / 2, ρ t = h t := fun t ht => by
    simp only [hρ, hσ₀ t ht, zero_mul, add_zero]
  have hρφ : ∀ t ≥ 5 / 8, ρ t = φ t := fun t ht => by
    simp only [hρ, hσ₁ t ht, one_mul, add_sub_cancel]
  have hpos : ∀ {x y c : ℝ}, c ∈ Icc (0 : ℝ) 1 → 0 < x → 0 < y → 0 < x + c * (y - x) :=
    fun {x y c} hc hx hy => by
      rcases hc.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [mul_pos h hy, mul_nonneg (sub_nonneg.2 hc.2) hx.le]
  have hρm : StrictMonoOn ρ (Icc 0 1) := fun t ht t' ht' htt => by
    have h₂ := hpos (hσ t) (sub_pos.2 (H.strictMonoOn ht ht' htt)) (sub_pos.2 (hφm htt))
    have h₃ := mul_nonneg (sub_nonneg.2 (monotone_switch (a := 1 / 2) (b := 5 / 8) (by norm_num)
      htt.le)) (sub_nonneg.2 (hφh t' ht').1)
    simp only [hρ]
    linarith
  have hρI : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun t ht => by
    obtain ⟨h₂, h₃⟩ := hσ t
    obtain ⟨h₄, h₅⟩ := hφh t ht
    obtain ⟨h₆, h₇⟩ := H.mapsTo ht
    simp only [hρ]
    constructor <;> nlinarith
  have hhc := H.continuousOn hf hg hv hv'
  have hρc : ContinuousOn ρ (Icc 0 1) :=
    hhc.add ((contDiff_switch _ _).continuous.continuousOn.mul (hφ.continuous.continuousOn.sub hhc))
  have hρs : SurjOn ρ (Icc 0 1) (Icc 0 1) := by
    have := intermediate_value_Icc zero_le_one hρc
    rwa [hρh 0 (by norm_num), h₀, hρφ 1 (by norm_num), hφ₁ 1 (by linarith)] at this
  have hρd : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ ρ t ∧ 0 < deriv ρ t := fun t ht => by
    obtain ⟨h₂, h₃⟩ := hh t ht
    refine ⟨h₂.add ((contDiff_switch _ _).contDiffAt.mul (hφ.contDiffAt.sub h₂)), ?_⟩
    have h₄ := (h₂.differentiableAt (by simp)).hasDerivAt
    have h₅ := h₄.add ((((contDiff_switch (1 / 2) (5 / 8)).differentiable (by simp)
      t).hasDerivAt).mul (((hφ.differentiable (by simp) t).hasDerivAt).sub h₄))
    rw [show deriv ρ t = _ from h₅.deriv]
    have h₆ := hpos (hσ t) h₃ (hφd t)
    have h₇ := mul_nonneg (deriv_switch_nonneg (a := 1 / 2) (b := 5 / 8) (by norm_num) t)
      (sub_nonneg.2 (hφh t (Ioo_subset_Icc_self ht)).1)
    simp only [Pi.sub_apply]
    linarith
  -- the coordinates of the new box
  set μ : ℝ → ℝ := switch (1 / 8) (3 / 16)
  have hμ : ∀ t, μ t ∈ Icc (0 : ℝ) 1 := fun t => ⟨switch_nonneg _ _ t, switch_le_one _ _ t⟩
  have hμ₀ : ∀ t ≤ 1 / 8, μ t = 0 := fun t ht => switch_of_le (by norm_num) ht
  have hμ₁ : ∀ t ≥ 3 / 16, μ t = 1 := fun t ht => switch_of_ge (by norm_num) ht
  set E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, ρ q.2.1, v q.2.1 * q.2.2) with hE
  set B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => A q + μ q.2.1 • (E q - A q) with hB
  have hB₁ : ∀ q, (B q).1 = (A q).1 + μ q.2.1 * (q.1 - (A q).1) := fun q => rfl
  have hB₂ : ∀ q ∈ box, (B q).2 = (ρ q.2.1, v q.2.1 * q.2.2) := fun q hq => by
    obtain ⟨-, w, -, hq'⟩ := hA q hq
    rcases le_total q.2.1 (1 / 2) with ht | ht
    · refine Prod.ext ?_ ?_ <;> simp [hB, hE, hq', hρh _ ht]
    · refine Prod.ext ?_ ?_ <;> simp [hB, hE, hμ₁ _ (show 3 / 16 ≤ q.2.1 by linarith)]
  have hBA : ∀ q, q.2.1 ≤ 1 / 8 → B q = A q := fun q hq => by
    simp only [hB, hμ₀ _ hq, zero_smul, add_zero]
  have hBE : ∀ q, 3 / 16 ≤ q.2.1 → B q = E q := fun q hq => by
    simp only [hB, hμ₁ _ hq, one_smul, add_sub_cancel]
  have hBw : ∀ p ∈ box, ∃ w ∈ Ioc (0 : ℝ) 1,
      B p = (1 / 2 + w * (p.1 - 1 / 2), ρ p.2.1, v p.2.1 * p.2.2) := fun p hp => by
    obtain ⟨-, w, hw, hp'⟩ := hA p hp
    obtain ⟨h₂, h₃⟩ := hμ p.2.1
    refine ⟨w + μ p.2.1 * (1 - w), ⟨hpos (hμ _) hw.1 one_pos, by nlinarith [hw.1, hw.2]⟩,
      Prod.ext ?_ (hB₂ p hp)⟩
    rw [hB₁, hp']
    ring
  have hBb : MapsTo B box box := fun p hp => by
    obtain ⟨w, hw, h₂⟩ := hBw p hp
    obtain ⟨h₃, h₄⟩ := hv' p.2.1
    obtain ⟨⟨h₅, h₆⟩, h₇, h₈, h₉⟩ := hp
    rw [h₂]
    exact ⟨⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩, hρI h₇,
      by simp only; nlinarith, by simp only; nlinarith⟩
  -- the lines across the new box
  have hline : ∀ p ∈ box, ContinuousOn (fun s => (A (s, p.2)).1) (Icc 0 1) ∧
      StrictMonoOn (fun s => (A (s, p.2)).1) (Icc 0 1) := fun p hp => by
    have hb : ∀ s ∈ Icc (0 : ℝ) 1, ((s, p.2) : ℝ × ℝ × ℝ) ∈ box := fun s hs => ⟨hs, hp.2⟩
    have hc : ContinuousOn (fun s => (A (s, p.2)).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn (hAc.comp (by fun_prop) hb)
    refine ⟨hc, hc.strictMonoOn_of_injOn_Icc zero_le_one ?_ fun s hs s' hs' e => ?_⟩
    · obtain ⟨-, w, hw, h₂⟩ := hA _ (hb 0 h01.1)
      obtain ⟨-, w', hw', h₃⟩ := hA _ (hb 1 h01.2.1)
      simp only [h₂, h₃]
      linarith [hw.1, hw'.1]
    · obtain ⟨h₂, w, -, h₃⟩ := hA _ (hb s hs)
      obtain ⟨h₄, w', -, h₅⟩ := hA _ (hb s' hs')
      have h₆ : A (s, p.2) = A (s', p.2) := Prod.ext e (by rw [h₃, h₅])
      exact congrArg Prod.fst (hg.injOn_box (hb s hs) (hb s' hs') (h₂.symm.trans (h₆ ▸ h₄)))
  have hBi : InjOn B box := fun p hp q hq e => by
    have h₂ := (hB₂ p hp).symm.trans ((congrArg Prod.snd e).trans (hB₂ q hq))
    have h₃ : p.2.1 = q.2.1 := hρm.injOn hp.2.1 hq.2.1 (congrArg Prod.fst h₂)
    have h₄ : v p.2.1 * p.2.2 = v q.2.1 * q.2.2 := congrArg Prod.snd h₂
    rw [h₃] at h₄
    have h₅ : p.2 = q.2 := Prod.ext h₃ (mul_left_cancel₀ (hv' _).1.ne' h₄)
    refine Prod.ext (StrictMonoOn.injOn (f := fun s => (B (s, p.2)).1) (fun s hs s' hs' hss => ?_)
      hp.1 hq.1 ((congrArg Prod.fst e).trans (congrArg (fun r => (B r).1) (Prod.ext rfl h₅.symm))))
      h₅
    have h₆ := hpos (hμ p.2.1) (sub_pos.2 ((hline p hp).2 hs hs' hss)) (sub_pos.2 hss)
    simp only [hB₁]
    linarith
  -- the new box
  set f' : ℝ × ℝ × ℝ → W.W := fun p => if p.2.1 < 1 / 8 then g p else f (B p) with hf'
  have hfB : ∀ p ∈ box, f' p = f (B p) := fun p hp => by
    simp only [hf']
    split_ifs with h
    · rw [hBA p h.le, (hA p hp).1]
    · rfl
  have hfu : ∀ q, 1 / 2 ≤ q.2.1 → f' q = f (q.1, ρ q.2.1, q.2.2) := fun q hq => by
    simp only [hf', if_neg (not_lt.2 (show 1 / 8 ≤ q.2.1 by linarith))]
    rw [hBE q (by linarith), hE]
    simp only [hv₁ _ hq, one_mul]
  have hff : ∀ q, max (5 / 8) ((3 + h 1) / 4) ≤ q.2.1 → f' q = f q := fun q hq => by
    obtain ⟨hq₁, hq₂⟩ := max_le_iff.1 hq
    rw [hfu q (by linarith), hρφ _ hq₁, hφ₁ _ hq₂]
    rfl
  have hft : IsThick W F f' := by
    refine isThick_of_nhds (fun p hp q hq e => hBi hp hq (hf.injOn_box (hBb hp) (hBb hq)
      ((hfB p hp).symm.trans (e.trans (hfB q hq))))) fun p hp => ?_
    have hc : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
    rcases lt_or_ge p.2.1 (1 / 8) with ht | ht
    · refine exists_nhds_of_isThick hg hp ?_ fun e he => ?_
      · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with q hq
        exact if_pos hq
      · cases e
        · exact hF
        · rw [he] at ht
          norm_num [level] at ht
    rcases hp.2.1.2.eq_or_lt with ht' | ht'
    · refine exists_nhds_of_isThick hf hp ?_ fun _ _ => Iff.rfl
      exact (hc.continuousAt.eventually (lt_mem_nhds (show max (5 / 8) ((3 + h 1) / 4) <
        p.2.1 by rw [ht']; exact max_lt (by norm_num) (by linarith)))).mono fun q hq => hff q hq.le
    · have ht₀ : p.2.1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ht'⟩
      obtain ⟨h₂, ⟨V, hV, hs⟩, h₃⟩ := hA' p hp ht₀
      have hV' : V ∩ {q | q.2.1 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 p :=
        inter_mem hV ((isOpen_Ioo.preimage hc).mem_nhds ht₀)
      have hEs : ContDiffOn ℝ ∞ E {q | q.2.1 ∈ Ioo (0 : ℝ) 1} := by
        refine contDiffOn_fst.prodMk (ContDiffOn.prodMk ?_ ?_)
        · exact ContDiffOn.comp (t := Ioo 0 1) (fun t ht => (hρd t ht).1.contDiffWithinAt)
            (by fun_prop) fun q hq => hq
        · exact ((hv.comp (by fun_prop)).mul (by fun_prop)).contDiffOn
      have hBs : ContDiffOn ℝ ∞ B (V ∩ {q | q.2.1 ∈ Ioo (0 : ℝ) 1}) :=
        (hs.mono inter_subset_left).add ((((contDiff_switch _ _).comp
          (by fun_prop)).contDiffOn).smul ((hEs.mono inter_subset_right).sub
            (hs.mono inter_subset_left)))
      have hBd := ((hBs.contDiffAt hV').differentiableAt (by simp)).hasFDerivAt
      have hd : 0 < (fderiv ℝ B p).det := by
        rw [det_eq_of_box hp hBd ((hρd _ ht₀).1.differentiableAt (by simp))
          (hv.differentiable (by simp) _) hB₂]
        refine mul_pos (mul_pos ?_ (hρd _ ht₀).2) (hv' _).1
        have hl : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        have h₄ := hBd.fst.comp_hasDerivAt p.1 hl
        have h₅ := ((hs.contDiffAt hV).differentiableAt (by simp)).hasFDerivAt.fst.comp_hasDerivAt
          p.1 hl
        have h₆ := h₄.unique (h₅.add (((hasDerivAt_id p.1).sub h₅).const_mul (μ p.2.1)))
        exact (hpos (hμ p.2.1) h₃ one_pos).trans_eq h₆.symm
      obtain ⟨η, hη, -, hfr⟩ := exists_isRegularAt hf
      have h₄ := hBb hp
      have h₅ : (B p).2.1 ∈ Ioo (0 : ℝ) 1 := by
        rw [hB₂ p hp]
        exact ⟨(hρI h01.1).1.trans_lt (hρm h01.1 hp.2.1 ht₀.1),
          (hρm hp.2.1 h01.2.1 ht₀.2).trans_le (hρI h01.2.1).2⟩
      have h₆ : IsRegularAt f (B p) := hfr _ ⟨⟨h₄.1, trivial, h₄.2.2⟩, ⟨by linarith [h₅.1],
        by linarith [h₅.2]⟩, fun _ => h₅.1, fun _ => h₅.2⟩
      refine ((h₆.comp_of_mem_nhds hV' hBs hd).congr ?_).exists_nhds ht₀
      filter_upwards [h₂] with q hq
      simp only [hf', Function.comp_apply]
      split_ifs with h
      · rw [hBA q h.le, hq]
      · rfl
  -- boxes along the new box
  choose! θ hθ hθρ using show ∀ y ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ρ t = y from
    fun y hy => hρs hy
  have hθm : StrictMonoOn θ (Icc 0 1) := fun y hy y' hy' hyy => by
    by_contra h
    have := hρm.monotoneOn (hθ y' hy') (hθ y hy) (not_lt.1 h)
    rw [hθρ y hy, hθρ y' hy'] at this
    exact absurd hyy (not_lt.2 this)
  have hup : ∀ y ∈ Icc (0 : ℝ) 1, h (1 / 2) ≤ y → ∀ s z, f' (s, θ y, z) = f (s, y, z) :=
    fun y hy hy' s z => by
      have h₂ : 1 / 2 ≤ θ y := by
        by_contra h₃
        have := hρm (hθ y hy) h01.2.2 (not_le.1 h₃)
        rw [hθρ y hy, hρh _ le_rfl] at this
        exact absurd hy' (not_le.2 this)
      rw [hfu _ (by simp only; linarith), hθρ y hy]
  refine ⟨f', ρ, θ, hft, ⟨hρm, hρI, fun p hp => ?_⟩, hρh _ le_rfl, hθm,
    fun y hy => ⟨hθ y hy, hθρ y hy⟩, ⟨hθm.comp H.strictMonoOn H.mapsTo, fun t ht =>
      hθ _ (H.mapsTo ht), fun p hp => ?_⟩, fun p hp => if_pos hp,
    ⟨_, max_lt (by norm_num) (by linarith), hff⟩, hup⟩
  · obtain ⟨w, hw, h₂⟩ := hBw p hp
    exact ⟨w, hw, by rw [hfB p hp, h₂]⟩
  · obtain ⟨h₂, w, hw, h₃⟩ := hA p hp
    rcases le_or_gt (1 / 2) p.2.1 with ht | ht
    · refine ⟨w, hw, ?_⟩
      rw [Function.comp_apply, (hup _ (H.mapsTo hp.2.1)
        (H.strictMonoOn.monotoneOn h01.2.2 hp.2.1 ht)), ← h₂, h₃, hv₁ _ (by linarith)]
      rfl
    have hθt : θ (h p.2.1) = p.2.1 := hρm.injOn (hθ _ (H.mapsTo hp.2.1)) hp.2.1
      ((hθρ _ (H.mapsTo hp.2.1)).trans (hρh _ ht.le).symm)
    have key : ∀ c ∈ Icc (0 : ℝ) 1, (B (1 / 2 + c * (p.1 - 1 / 2), p.2)).1 = (A p).1 →
        g p = f' (1 / 2 + c * (p.1 - 1 / 2), (θ ∘ h) p.2.1, (1 : ℝ → ℝ) p.2.1 * p.2.2) :=
      fun c hc e => by
        have hb : ((1 / 2 + c * (p.1 - 1 / 2), p.2) : ℝ × ℝ × ℝ) ∈ box :=
          ⟨⟨by nlinarith [hp.1.1, hc.1, hc.2], by nlinarith [hp.1.2, hc.1, hc.2]⟩, hp.2⟩
        rw [Function.comp_apply, hθt, Pi.one_apply, one_mul, hfB _ hb, ← h₂]
        refine congrArg f (Prod.ext e.symm ?_)
        rw [hB₂ _ hb, h₃, hρh _ ht.le]
    have hmid : (B (1 / 2, p.2)).1 = 1 / 2 := by
      obtain ⟨w, -, h₄⟩ := hBw (1 / 2, p.2) ⟨h01.2.2, hp.2⟩
      rw [h₄]
      simp
    by_cases hs : p.1 = 1 / 2
    · refine ⟨1, by norm_num, key 1 (by norm_num) ?_⟩
      rw [hs, h₃, hs]
      simpa using hmid
    have hcB : ContinuousOn (fun c : ℝ => (B (1 / 2 + c * (p.1 - 1 / 2), p.2)).1) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      have h₄ : ContinuousOn (fun c : ℝ => (A (1 / 2 + c * (p.1 - 1 / 2), p.2)).1) (Icc 0 1) :=
        (hline p hp).1.comp (f := fun c : ℝ => 1 / 2 + c * (p.1 - 1 / 2)) (by fun_prop)
          fun c hc => ⟨by nlinarith [hp.1.1, hc.1, hc.2], by nlinarith [hp.1.2, hc.1, hc.2]⟩
      exact (h₄.add ((continuousOn_const (c := μ p.2.1)).mul (ContinuousOn.sub
        (f := fun c : ℝ => 1 / 2 + c * (p.1 - 1 / 2)) (by fun_prop) h₄))).congr fun _ _ => hB₁ _
    obtain ⟨c, hc, h₄⟩ := intermediate_value_uIcc hcB (a := 0) (b := 1) (show (A p).1 ∈ _ by
      have h₄ : (B (1 / 2 + 1 * (p.1 - 1 / 2), p.2)).1 = (A p).1 + μ p.2.1 * (p.1 - (A p).1) := by
        rw [one_mul, add_sub_cancel]
        exact hB₁ p
      have h₅ : (A p).1 = 1 / 2 + w * (p.1 - 1 / 2) := by rw [h₃]
      simp only [h₄, zero_mul, add_zero, hmid]
      obtain ⟨h₆, h₇⟩ := hμ p.2.1
      rw [h₅, mem_uIcc]
      rcases le_total (1 / 2) p.1 with h | h
      · exact .inl ⟨by nlinarith [hw.1], by nlinarith [hw.2, mul_nonneg h₆ (mul_nonneg
          (sub_nonneg.2 hw.2) (sub_nonneg.2 h))]⟩
      · exact .inr ⟨by nlinarith [hw.2, mul_nonneg h₆ (mul_nonneg (sub_nonneg.2 hw.2)
          (sub_nonneg.2 h))], by nlinarith [hw.1]⟩)
    rw [uIcc_of_le zero_le_one] at hc
    refine ⟨c, ⟨hc.1.lt_of_ne' ?_, hc.2⟩, key c hc h₄⟩
    rintro rfl
    simp only [zero_mul, add_zero, hmid, h₃] at h₄
    exact hs (sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_left hw.1.ne'))

end RunsAlong

end FurtherTheorems.GraphHQFT

end

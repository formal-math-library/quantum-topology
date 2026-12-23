/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Implant
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Order
import Canon.RibbonGraph.Boundary
import Mathlib.Topology.UnitInterval

/-!
# Germs along the middle line of the box of an arc

A map of the layer of space between the levels `0` and `1` which fixes the points of the middle line
and whose strict derivatives there keep the framing is, near the line, the end of an isotopy of the
layer that fixes the line and moves only points of a given neighbourhood of it.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.layer`: the layer between the levels.
* `FurtherTheorems.GraphHQFT.Thickening.mid`: the points of the middle line.
* `FurtherTheorems.GraphHQFT.Thickening.girth`: the distance from the middle line.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_lineIsotopy`: the isotopy.
-/

open Set Filter Function Topology RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The layer of space between the levels `0` and `1`. -/
def layer : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Icc (0 : ℝ) 1}

/-- The point of the middle line at the height `t`. -/
def mid (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, t, 0)

/-- The distance from the middle line. -/
def girth (p : ℝ × ℝ × ℝ) : ℝ :=
  max |p.1 - 1 / 2| |p.2.2|

theorem dist_mid (p : ℝ × ℝ × ℝ) : dist p (mid p.2.1) = girth p := by
  rw [Prod.dist_eq, Prod.dist_eq, mid, dist_self, Real.dist_eq, Real.dist_eq, sub_zero, girth,
    max_eq_right (abs_nonneg p.2.2)]

theorem girth_mid (t : ℝ) : girth (mid t) = 0 := by
  simp [girth, mid]

theorem abs_girth_sub_le (p q : ℝ × ℝ × ℝ) : |girth p - girth q| ≤ dist p q := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    simpa using abs_coord_sub_le 0 p q
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    simpa using abs_coord_sub_le 2 p q

theorem continuous_girth : Continuous girth := by
  unfold girth
  fun_prop

/-- The middle line between the levels. -/
def midline : Set (ℝ × ℝ × ℝ) :=
  mid '' Icc 0 1

theorem isCompact_midline : IsCompact midline :=
  isCompact_Icc.image (by unfold mid; fun_prop)

theorem midline_subset : midline ⊆ layer := by
  rintro _ ⟨t, ht, rfl⟩
  exact ht

/-- A property that holds near the middle line holds in a tube around it. -/
theorem exists_girth {P : ℝ × ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → P p) :
    ∃ ρ > 0, ∀ p ∈ layer, girth p < ρ → P p := by
  obtain ⟨N, hN, hKN, hP⟩ := mem_nhdsSet_iff_exists.1 h
  obtain ⟨ρ, hρ, hρN⟩ := isCompact_midline.exists_thickening_subset_open hN hKN
  refine ⟨ρ, hρ, fun p hp hpρ => hP (hρN ?_) hp⟩
  exact Metric.mem_thickening_iff.2 ⟨mid p.2.1, mem_image_of_mem _ hp, by rwa [dist_mid]⟩

/-- The points of the layer near a point of a strictly differentiable map are continuity points. -/
theorem HasStrictDerivWithinAt.eventually_continuousWithinAt {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {D : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ}
    (h : HasStrictDerivWithinAt f L D p) : ∀ᶠ q in 𝓝 p, q ∈ D → ContinuousWithinAt f D q := by
  have h₁ := h.eventually one_pos
  rw [nhdsWithin_prod_eq] at h₁
  obtain ⟨A, hA, B, hB, h₂⟩ := mem_prod_iff.1 h₁
  obtain ⟨U, hU, hpU, hUs⟩ := mem_nhdsWithin.1 (inter_mem hA hB)
  filter_upwards [hU.mem_nhds hpU] with q hq hqD
  have h₃ : ∀ᶠ x in 𝓝[D] q, ‖f x - f q - L (x - q)‖ ≤ ‖x - q‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hq), self_mem_nhdsWithin] with x hx hxD
    simpa using h₂ (mk_mem_prod (hUs ⟨hx, hxD⟩).1 (hUs ⟨hq, hqD⟩).2)
  have h₄ : Tendsto (fun x => f x - f q - L (x - q)) (𝓝[D] q) (𝓝 0) := by
    refine squeeze_zero_norm' h₃ ?_
    have : Continuous fun x : ℝ × ℝ × ℝ => ‖x - q‖ := by fun_prop
    exact (this.tendsto' q 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h₅ : Tendsto (fun x => L (x - q) + f q) (𝓝[D] q) (𝓝 (f q)) := by
    have : Continuous fun x : ℝ × ℝ × ℝ => L (x - q) + f q := by fun_prop
    exact (this.tendsto' q (f q) (by simp)).mono_left nhdsWithin_le_nhds
  have h₆ := h₄.add h₅
  rw [zero_add] at h₆
  exact h₆.congr fun x => by abel

/-- Stretching across the middle line. -/
def stretch (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + c * (p.1 - 1 / 2), p.2)

theorem stretch_stretch {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ × ℝ) : stretch c⁻¹ (stretch c p) = p := by
  refine Prod.ext ?_ rfl
  simp only [stretch]
  field_simp
  ring

theorem stretch_mid (c t : ℝ) : stretch c (mid t) = mid t := by
  simp [stretch, mid]

theorem continuous_stretch (c : ℝ) : Continuous (stretch c) := by
  unfold stretch
  fun_prop

/-- The derivative of a stretching. -/
def stretchDeriv (c : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (c • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem hasStrictDerivWithinAt_stretch (c : ℝ) (D : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    HasStrictDerivWithinAt (stretch c) (stretchDeriv c) D p := by
  refine (hasStrictDerivWithinAt_affine (stretchDeriv c) (1 / 2 - c / 2, 0)).congr
    (Eventually.of_forall fun q => ?_)
  refine Prod.ext ?_ ?_ <;> simp [stretch, stretchDeriv]
  ring

/-- Maps whose derivatives along the middle line keep the line and the framing keep the order of
coordinates near the line, after a suitable stretching. -/
theorem exists_stretch {ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hψ : ∀ t ∈ Icc (0 : ℝ) 1, ψ (mid t) = mid t)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∃ L, HasStrictDerivWithinAt ψ L layer (mid t) ∧
      0 < (L (1, 0, 0)).1 ∧ L (0, 1, 0) = (0, 1, 0) ∧ ∃ l > 0, L (0, 0, 1) = (0, 0, l)) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∃ m ∈ Ioc (0 : ℝ) (1 / 2), ∃ N, IsOpen N ∧ midline ⊆ N ∧
      ∀ p ∈ N ∩ layer, ∀ q ∈ N ∩ layer,
        KeepsOrder m (fun p => stretch c⁻¹ (ψ (stretch c p))) p q := by
  choose! L hL hs hl₀ l hl hz using hL
  have hcont : ∀ v : ℝ × ℝ × ℝ, v.2.1 = 0 → ContinuousOn (fun t => L t v) (Icc 0 1) := by
    intro v hv
    have h := continuousOn_strictDeriv (L := fun p => L p.2.1) midline_subset (by
      rintro _ ⟨t, ht, rfl⟩
      exact hL t ht) (v := v) (by
      rintro _ ⟨t, ht, rfl⟩
      exact Eventually.of_forall fun r => by simpa [layer, mid, hv] using ht)
    exact h.comp (f := mid) (by unfold mid; fun_prop) (mapsTo_image _ _)
  obtain ⟨t₁, ht₁, hμ⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuous_fst.comp_continuousOn (hcont (1, 0, 0) rfl))
  obtain ⟨t₂, ht₂, hν⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuous_snd.snd.comp_continuousOn (hcont (0, 0, 1) rfl))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont (1, 0, 0) rfl)
  set μ : ℝ := (L t₁ (1, 0, 0)).1 with hμ'
  set ν : ℝ := (L t₂ (0, 0, 1)).2.2 with hν'
  have hμ₀ : 0 < μ := hs t₁ ht₁
  have hν₀ : 0 < ν := by
    rw [hν', hz t₂ ht₂]
    exact hl t₂ ht₂
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC t₁ ht₁)
  set c : ℝ := min 1 (min 1 ν / (2 * (C + 1))) with hc
  have hc₀ : 0 < c := lt_min one_pos (div_pos (lt_min one_pos hν₀) (by positivity))
  have hcC : c * C ≤ min 1 ν / 2 := by
    have h : c ≤ min 1 ν / (2 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  set m : ℝ := min (1 / 4) (min (μ / 2) (ν / 4)) with hm
  have hm₀ : 0 < m := by positivity
  have hm₁ : m ≤ 1 / 4 := min_le_left _ _
  have hm₂ : m ≤ μ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ ν / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, ⟨hc₀, min_le_left _ _⟩, m, ⟨hm₀, by linarith⟩,
    exists_keepsOrder isCompact_midline midline_subset ?_ hm₀ (by linarith) ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    simp only [stretch_mid, hψ t ht]
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(stretchDeriv c⁻¹).comp ((L t).comp (stretchDeriv c)), ?_, fun i w hw => ?_⟩
    · have hmt : mid t ∈ layer := ht
      have h₁ : HasStrictDerivWithinAt (fun p => ψ (stretch c p)) ((L t).comp (stretchDeriv c))
          layer (mid t) := by
        refine HasStrictDerivWithinAt.comp (D' := layer) ?_ (hasStrictDerivWithinAt_stretch c _ _)
          hmt ?_
        · rw [stretch_mid]
          exact hL t ht
        · filter_upwards [self_mem_nhdsWithin] with q hq using hq
      exact HasStrictDerivWithinAt.comp (D' := univ) (hasStrictDerivWithinAt_stretch c⁻¹ _ _) h₁
        hmt (Eventually.of_forall fun _ => mem_univ _)
    · set a := L t (1, 0, 0) with ha
      have ha₁ : μ ≤ a.1 := hμ ht
      have ha₂ : |a.2.1| ≤ C := ((norm_fst_le a.2).trans (norm_snd_le a)).trans (hC t ht)
      have ha₃ : |a.2.2| ≤ C := ((norm_snd_le a.2).trans (norm_snd_le a)).trans (hC t ht)
      have hlt : ν ≤ l t := by
        have h : ν ≤ (L t (0, 0, 1)).2.2 := hν ht
        rwa [hz t ht] at h
      have hw₁ : |w.1| ≤ ‖w‖ := norm_fst_le w
      have e : L t (c * w.1, w.2) = (c * w.1 * a.1, c * w.1 * a.2.1 + w.2.1,
          c * w.1 * a.2.2 + w.2.2 * l t) := by
        have e₁ : ((c * w.1, w.2) : ℝ × ℝ × ℝ) =
            (c * w.1) • (1, 0, 0) + w.2.1 • (0, 1, 0) + w.2.2 • (0, 0, 1) := by
          simp
        rw [e₁, map_add, map_add, map_smul, map_smul, map_smul, hl₀ t ht, hz t ht, ← ha]
        simp [Prod.ext_iff]
      have e' : ((stretchDeriv c⁻¹).comp ((L t).comp (stretchDeriv c))) w = (w.1 * a.1,
          c * w.1 * a.2.1 + w.2.1, c * w.1 * a.2.2 + w.2.2 * l t) := by
        change (c⁻¹ * (L t (c * w.1, w.2)).1, (L t (c * w.1, w.2)).2) = _
        rw [e]
        refine Prod.ext ?_ rfl
        field_simp
      rw [e']
      have hb : ∀ b : ℝ, |b| ≤ C → -(min 1 ν / 2 * ‖w‖) ≤ c * w.1 * b := fun b hb => by
        have h : |c * w.1 * b| ≤ c * C * ‖w‖ := by
          rw [abs_mul, abs_mul, abs_of_pos hc₀]
          have := mul_le_mul hw₁ hb (abs_nonneg b) (norm_nonneg w)
          nlinarith
        have h' := (abs_le.1 h).1
        nlinarith [norm_nonneg w]
      have h₁ : min 1 ν ≤ 1 := min_le_left _ _
      have h₂ : min 1 ν ≤ ν := min_le_right _ _
      fin_cases i
      · change 2 * m * ‖w‖ ≤ w.1 * a.1
        have hw : ‖w‖ ≤ w.1 := hw
        nlinarith [norm_nonneg w]
      · change 2 * m * ‖w‖ ≤ c * w.1 * a.2.1 + w.2.1
        have hw : ‖w‖ ≤ w.2.1 := hw
        nlinarith [norm_nonneg w, hb _ ha₂]
      · change 2 * m * ‖w‖ ≤ c * w.1 * a.2.2 + w.2.2 * l t
        have hw : ‖w‖ ≤ w.2.2 := hw
        nlinarith [norm_nonneg w, hb _ ha₃]

theorem clamp_mem_Icc {a θ r : ℝ} (hθ : 0 ≤ θ) (ha : a ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    clamp a θ r ∈ Icc (0 : ℝ) 1 :=
  ⟨(le_min hr.1 (by linarith [ha.1])).trans (le_max_right _ _),
    max_le (by linarith [ha.2]) ((min_le_left _ _).trans hr.2)⟩

/-- **Isotopies of the layer for germs that fix the middle line.**  The map `ψ` of the layer fixes
the points of the middle line, and its derivatives there keep the line and the framing.  Then there
is an isotopy of the layer which ends with `ψ` near the line, moves points in the tube of radius `δ`
only, fixes all points that `ψ` fixes, and does not push points above the line below it. -/
theorem exists_lineIsotopy {ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, ψ (mid t) = mid t)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∃ L, HasStrictDerivWithinAt ψ L layer (mid t) ∧
      0 < (L (1, 0, 0)).1 ∧ L (0, 1, 0) = (0, 1, 0) ∧ ∃ l > 0, L (0, 0, 1) = (0, 0, l))
    (hlayer : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → ψ p ∈ layer ∧
      ∀ e, p.2.1 = level e → (ψ p).2.1 = level e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : I → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContinuousOn (fun p : I × ℝ × ℝ × ℝ => g p.1 p.2) (univ ×ˢ layer) ∧
      (∀ u, InjOn (g u) layer ∧ MapsTo (g u) layer layer) ∧ (∀ p, g 0 p = p) ∧
      (∀ u, ∀ p, δ ≤ girth p → g u p = p) ∧ (∀ᶠ p in 𝓝ˢ midline, p ∈ layer → g 1 p = ψ p) ∧
      (∀ u p, ψ p = p → g u p = p) ∧
      (∀ u e, ∀ p, p.2.1 = level e → (g u p).2.1 = level e) ∧
      ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z > 0, 0 < (g u (1 / 2, t, z)).2.2 := by
  obtain ⟨c, ⟨hc₀, hc₁⟩, m, ⟨hm₀, hm₁⟩, N, hN, hKN, hk⟩ := exists_stretch hψ hL
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => stretch c⁻¹ (ψ (stretch c p)) with hT
  have hcc : ∀ p, stretch c (stretch c⁻¹ p) = p := fun p => by
    simpa using stretch_stretch (inv_ne_zero hc₀.ne') p
  have hTmid : ∀ t ∈ Icc (0 : ℝ) 1, T (mid t) = mid t := fun t ht => by
    simp only [hT, stretch_mid, hψ t ht]
  have hst : Tendsto (stretch c) (𝓝ˢ midline) (𝓝ˢ midline) :=
    (continuous_stretch c).tendsto_nhdsSet fun _ ⟨t, ht, h⟩ => ⟨t, ht, by rw [← h, stretch_mid]⟩
  have hst' : Tendsto (stretch c⁻¹) (𝓝ˢ midline) (𝓝ˢ midline) :=
    (continuous_stretch c⁻¹).tendsto_nhdsSet
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, (stretch_mid c⁻¹ t).symm⟩)
  -- the map near the line
  have hTc : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → ContinuousWithinAt T layer p := by
    have h : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → ContinuousWithinAt ψ layer p := by
      refine eventually_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨L, hL, -⟩ := hL t ht
      exact hL.eventually_continuousWithinAt
    filter_upwards [hst.eventually h] with p hp hpl
    exact (continuous_stretch c⁻¹).continuousAt.comp_continuousWithinAt
      ((hp hpl).comp (continuous_stretch c).continuousWithinAt fun q hq => hq)
  have hnear : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → p ∈ N ∧ ContinuousWithinAt T layer p ∧
      T p ∈ layer ∧ ∀ e, p.2.1 = level e → (T p).2.1 = level e := by
    filter_upwards [hN.mem_nhdsSet.2 hKN, hTc, hst.eventually hlayer] with p h₁ h₂ h₃ hp
    exact ⟨h₁, h₂ hp, (h₃ hp).1, (h₃ hp).2⟩
  obtain ⟨ρ₁, hρ₁, hP⟩ := exists_girth hnear
  set ρ : ℝ := min ρ₁ δ with hρ
  have hρ₀ : 0 < ρ := lt_min hρ₁ hδ
  set θ : ℝ × ℝ × ℝ → ℝ := fun p => 1 / 2 * max 0 (ρ - girth p) with hθ
  have hθ₀ : ∀ p, 0 ≤ θ p := fun p => by positivity
  have hθc : Continuous θ := by
    have := continuous_girth
    fun_prop
  have hθρ : ∀ p, θ p ≤ ρ := fun p => by
    have h₁ : 0 ≤ girth p := (abs_nonneg _).trans (le_max_left _ _)
    have h₂ : max 0 (ρ - girth p) ≤ ρ := max_le hρ₀.le (by linarith)
    have h₃ : (0 : ℝ) ≤ max 0 (ρ - girth p) := le_max_left _ _
    simp only [hθ]
    linarith
  have hθl : ∀ p q, |θ p - θ q| ≤ 1 / 2 * dist p q := fun p q => by
    have h : |max 0 (ρ - girth p) - max 0 (ρ - girth q)| ≤ |girth p - girth q| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
    have h' := h.trans (abs_girth_sub_le p q)
    simp only [hθ]
    rw [← mul_sub, abs_mul, abs_of_pos one_half_pos]
    linarith
  have hθg : ∀ p, θ p ≠ 0 → girth p < ρ := fun p hp => by
    by_contra h
    exact hp (by simp only [hθ]; rw [max_eq_left (by linarith), mul_zero])
  have hθP : ∀ p ∈ layer, θ p ≠ 0 → p ∈ N ∧ ContinuousWithinAt T layer p ∧
      T p ∈ layer ∧ ∀ e, p.2.1 = level e → (T p).2.1 = level e := fun p hp hpθ =>
    hP p hp ((hθg p hpθ).trans_le (min_le_left _ _))
  have hv : ∀ u : I, ∀ p ∈ layer, ((fun _ => (u : ℝ)) : ℝ × ℝ × ℝ → ℝ) p ∈ Icc (0 : ℝ) 1 :=
    fun u _ _ => u.2
  have hk' : ∀ u : I, ∀ p ∈ layer, (u : ℝ) * θ p ≠ 0 → ∀ q ∈ layer, (u : ℝ) * θ q ≠ 0 →
      KeepsOrder m T p q := fun u p hp hpθ q hq hqθ =>
    hk p ⟨(hθP p hp (right_ne_zero_of_mul hpθ)).1, hp⟩ q
      ⟨(hθP q hq (right_ne_zero_of_mul hqθ)).1, hq⟩
  have hlt : ∀ u : I, ∀ p ∈ layer, ∀ q ∈ layer, p ≠ q → ∀ i, dist p q ≤ coord i q - coord i p →
      coord i (push (fun _ => (u : ℝ)) θ T p) < coord i (push (fun _ => (u : ℝ)) θ T q) :=
    fun u p hp q hq hpq i hi => coord_push_lt (D := layer) (L := 0) (ε := ρ) hm₁ (hv u)
      (fun p _ => ⟨hθ₀ p, hθρ p⟩) (fun p _ q _ => by simp) (fun p _ q _ => hθl p q) (by simpa)
      (hk' u) hp hq hpq hi
  have hinj : ∀ u : I, InjOn (push (fun _ => (u : ℝ)) θ T) layer := fun u =>
    injOn_push (D := layer) (L := 0) (ε := ρ) hm₁ (hv u)
      (fun p _ => ⟨hθ₀ p, hθρ p⟩) (fun p _ q _ => by simp) (fun p _ q _ => hθl p q) (by simpa)
      (hk' u)
  have hmaps : ∀ u : I, MapsTo (push (fun _ => (u : ℝ)) θ T) layer layer := fun u p hp => by
    by_cases h : (u : ℝ) * θ p = 0
    · rwa [push_of_eq_zero h]
    · have h₁ := clamp_mem_Icc (hθ₀ p) hp (hθP p hp (right_ne_zero_of_mul h)).2.2.1
      change p.2.1 + (u : ℝ) * (clamp p.2.1 (θ p) (T p).2.1 - p.2.1) ∈ Icc (0 : ℝ) 1
      have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem hp h₁ u.2
      simpa using this
  refine ⟨fun u p => stretch c (push (fun _ => (u : ℝ)) θ T (stretch c⁻¹ p)), ?_, fun u => ⟨?_, ?_⟩,
    fun p => ?_, fun u p hp => ?_, ?_, fun u p hp => ?_, fun u e p hp => ?_, fun u t ht z hz => ?_⟩
  · refine (continuous_stretch c).comp_continuousOn ?_
    have h := continuousOn_push (K := I) (v := fun u _ => (u : ℝ)) (θ := fun _ => θ)
      (f := fun _ => T)
      (S := univ ×ˢ layer) (by fun_prop) (hθc.comp continuous_snd).continuousOn
      (fun p _ => hθ₀ p.2) fun p hp hpθ => ((hθP p.2 hp.2 (right_ne_zero_of_mul hpθ)).2.1).comp
        continuous_snd.continuousWithinAt fun q hq => hq.2
    exact h.comp (f := fun p : I × ℝ × ℝ × ℝ => (p.1, stretch c⁻¹ p.2))
      (continuous_fst.prodMk ((continuous_stretch c⁻¹).comp continuous_snd)).continuousOn
      fun p hp => hp
  · intro p hp q hq h
    have h₁ := congrArg (stretch c⁻¹) h
    simp only [stretch_stretch hc₀.ne'] at h₁
    rw [← hcc p, hinj u (show stretch c⁻¹ p ∈ layer from hp)
      (show stretch c⁻¹ q ∈ layer from hq) h₁,
      hcc]
  · exact fun p hp => hmaps u (x := stretch c⁻¹ p) hp
  · simp only [Icc.coe_zero]
    rw [push_of_eq_zero (zero_mul _), hcc]
  · have h : θ (stretch c⁻¹ p) = 0 := by
      by_contra h
      have h₁ := (hθg _ h).trans_le (min_le_right _ _)
      have h₂ : girth p ≤ girth (stretch c⁻¹ p) := by
        refine max_le_max ?_ le_rfl
        simp only [stretch, add_sub_cancel_left, abs_mul]
        rw [abs_of_pos (inv_pos.2 hc₀)]
        exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ hc₀).2 hc₁)
      linarith
    simp only
    rw [push_of_eq_zero (mul_eq_zero_of_right _ h), hcc]
  · have h : ∀ᶠ q in 𝓝ˢ midline, q ∈ layer → dist (T q) q ≤ θ q := by
      refine eventually_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨t, ht, rfl⟩
      have h₁ : ContinuousWithinAt T layer (mid t) :=
        hTc.self_of_nhdsSet _ (mem_image_of_mem _ ht) ht
      have h₂ : ContinuousWithinAt (fun q => dist (T q) q - θ q) layer (mid t) :=
        (h₁.dist continuousWithinAt_id).sub hθc.continuousWithinAt
      have h₃ := h₂.tendsto.eventually_lt_const (u := 0) (by
        simp only [hTmid t ht, dist_self, hθ, girth_mid, sub_zero, max_eq_right hρ₀.le]
        linarith)
      rw [eventually_nhdsWithin_iff] at h₃
      filter_upwards [h₃] with q hq hql
      linarith [hq hql]
    filter_upwards [hst'.eventually h] with p hp hpl
    simp only [Icc.coe_one]
    rw [push_eq rfl (hp hpl)]
    simp only [hT, hcc]
  · have h : T (stretch c⁻¹ p) = stretch c⁻¹ p := by
      simp only [hT, hcc, hp]
    simp only
    rw [push_of_fixed (hθ₀ _) h, hcc]
  · change (stretch c⁻¹ p).2.1 + (u : ℝ) * (clamp (stretch c⁻¹ p).2.1 (θ (stretch c⁻¹ p))
      (T (stretch c⁻¹ p)).2.1 - (stretch c⁻¹ p).2.1) = level e
    have hp' : (stretch c⁻¹ p).2.1 = level e := hp
    by_cases h : θ (stretch c⁻¹ p) = 0
    · have h' := abs_clamp_sub_le (a := (stretch c⁻¹ p).2.1) (r := (T (stretch c⁻¹ p)).2.1) h.ge
      rw [abs_nonpos_iff.1 (h'.trans h.le), mul_zero, add_zero, hp']
    · have hl : (stretch c⁻¹ p).2.1 ∈ Icc (0 : ℝ) 1 := by
        rw [hp']
        cases e <;> simp [level]
      rw [(hθP _ hl h).2.2.2 e hp', ← hp', clamp_of_abs_le (by simpa using hθ₀ _), sub_self,
        mul_zero, add_zero]
  · have e : stretch c⁻¹ (1 / 2, t, z) = (1 / 2, t, z) := Prod.ext (by simp [stretch]) rfl
    have h := hlt u (mid t) ht (1 / 2, t, z) ht (by simp [mid, hz.ne]) 2 (by
      rw [dist_comm, ← show (mid (1 / 2, t, z).2.1) = mid t from rfl, dist_mid]
      simp [girth, mid, abs_of_pos hz, hz.le])
    rw [push_of_fixed (hθ₀ _) (hTmid t ht)] at h
    change 0 < (push (fun _ => (u : ℝ)) θ T (stretch c⁻¹ (1 / 2, t, z))).2.2
    rw [e]
    exact h

theorem add_mul_sub_lt {a t t' r r' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (h : t < t') (h' : r < r') :
    t + a * (r - t) < t' + a * (r' - t') := by
  rcases ha.2.eq_or_lt with rfl | ha'
  · linarith
  · nlinarith [mul_pos (sub_pos.2 ha') (sub_pos.2 h), mul_nonneg ha.1 (sub_pos.2 h').le]

private theorem eventually_comp {N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hN : ContinuousOn N layer)
    (hm : MapsTo N layer layer) (hN' : MapsTo N midline midline) {P : ℝ × ℝ × ℝ → Prop}
    (h : ∀ᶠ q in 𝓝ˢ midline, q ∈ layer → P q) : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → P (N p) := by
  rw [eventually_nhdsSet_iff_forall] at h ⊢
  intro p hp
  have h₁ := (hN p (midline_subset hp)).tendsto.eventually (h _ (hN' hp))
  filter_upwards [eventually_nhdsWithin_iff.1 h₁] with q hq hql using hq hql (hm hql)

/-- **Isotopies of the layer for germs along the middle line.**  The map `φ` of the layer carries
the middle line to itself, and its derivatives there keep the line and the framing.  Then there is
an isotopy of the layer which ends with `φ` near the line, keeps the line, moves points in the tube
of radius `δ` only, does not push points above the line below it, and fixes the levels at which `φ`
is the identity. -/
theorem exists_arcIsotopy {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {τ : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, φ (mid t) = mid (τ t)) (hτ : StrictMonoOn τ (Icc 0 1))
    (hτ₀ : τ 0 = 0) (hτ₁ : τ 1 = 1)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∃ L, ∃ c > 0, ∃ l > 0, HasStrictDerivWithinAt φ L layer (mid t) ∧
      0 < (L (1, 0, 0)).1 ∧ L (0, 1, 0) = (0, c, 0) ∧ L (0, 0, 1) = (0, 0, l))
    (hlayer : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → φ p ∈ layer ∧
      ∀ e, p.2.1 = level e → (φ p).2.1 = level e) {A : Set Bool}
    (hA : ∀ e ∈ A, ∀ᶠ p in 𝓝 (mid (level e)), p.2.1 = level e → φ p = p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : I → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContinuousOn (fun p : I × ℝ × ℝ × ℝ => g p.1 p.2) (univ ×ˢ layer) ∧
      (∀ u, InjOn (g u) layer ∧ MapsTo (g u) layer layer) ∧ (∀ p, g 0 p = p) ∧
      (∀ u, ∀ p, δ ≤ girth p → g u p = p) ∧ (∀ᶠ p in 𝓝ˢ midline, p ∈ layer → g 1 p = φ p) ∧
      (∀ u, g u '' midline = midline) ∧
      (∀ u e, ∀ p, p.2.1 = level e → (g u p).2.1 = level e ∧ (e ∈ A → g u p = p)) ∧
      ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z > 0, 0 < (g u (1 / 2, t, z)).2.2 := by
  have hmidc : Continuous mid := by
    unfold mid
    fun_prop
  have hmid : ∀ t, HasStrictDerivWithinAt mid (ContinuousLinearMap.toSpanSingleton ℝ (0, 1, 0))
      (Icc 0 1) t := fun t => by
    refine (hasStrictDerivWithinAt_affine (ContinuousLinearMap.toSpanSingleton ℝ (0, 1, 0))
      (mid 0)).congr (Eventually.of_forall fun q => ?_)
    simp [mid]
  choose! L c hc l hl hL hs hct hz using hL
  -- the speed along the line
  have hτd : ∀ t ∈ Icc (0 : ℝ) 1, HasStrictDerivWithinAt τ (c t • ContinuousLinearMap.id ℝ ℝ)
      (Icc 0 1) t := fun t ht => by
    have h₁ := (hL t ht).comp (hmid t) ht (by
      filter_upwards [self_mem_nhdsWithin] with q hq using hq)
    have h₂ := (hasStrictDerivWithinAt_affine (coord 1) 0 (D := univ)).comp h₁ ht
      (Eventually.of_forall fun _ => mem_univ _)
    refine HasStrictDerivWithinAt.congr (f := fun t => coord 1 (φ (mid t)) + 0) ?_ ?_
    · convert h₂ using 1
      ext
      simp [hct t ht]
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [hφ q hq, add_zero]
      rfl
  have hτc : ContinuousOn τ (Icc 0 1) := fun t ht => (hτd t ht).continuousWithinAt ht
  have h01 : ((0 : ℝ) ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hτm : MapsTo τ (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨hτ₀ ▸ hτ.monotoneOn h01.1 ht ht.1, hτ₁ ▸ hτ.monotoneOn ht h01.2 ht.2⟩
  have hτs : SurjOn τ (Icc 0 1) (Icc 0 1) := by
    have := intermediate_value_Icc zero_le_one hτc
    rwa [hτ₀, hτ₁] at this
  set κ : ℝ → ℝ := invFunOn τ (Icc 0 1) with hκ
  have hκm : MapsTo κ (Icc 0 1) (Icc 0 1) := fun t ht => invFunOn_mem (hτs ht)
  have hτκ : ∀ t ∈ Icc (0 : ℝ) 1, τ (κ t) = t := fun t ht => invFunOn_eq (hτs ht)
  have hκτ : ∀ t ∈ Icc (0 : ℝ) 1, κ (τ t) = t := hτ.injOn.leftInvOn_invFunOn
  have hκc : ContinuousOn κ (Icc 0 1) :=
    continuousOn_of_comp isCompact_Icc hτc hτ.injOn hκm (continuousOn_id.congr hτκ)
  have hκd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasStrictDerivWithinAt κ ((c (κ t))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (Icc 0 1) t := fun t ht => by
    have h := (hτd _ (hκm ht)).of_comp (M := (c (κ t))⁻¹ • ContinuousLinearMap.id ℝ ℝ) (fun x => by
      simp [(hc _ (hκm ht)).ne']) (hasStrictDerivWithinAt_affine (.id ℝ ℝ) 0) (hκc t ht)
      (by filter_upwards [self_mem_nhdsWithin] with q hq using hκm hq)
      (by filter_upwards [self_mem_nhdsWithin] with q hq; simpa using hτκ q hq)
    exact h
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 ∧ τ (level e) = level e ∧ κ (level e) = level e := by
    have h₀ : κ 0 = 0 := by simpa [hτ₀] using hκτ 0 h01.1
    have h₁ : κ 1 = 1 := by simpa [hτ₁] using hκτ 1 h01.2
    intro e
    cases e <;> simp [level, hτ₀, hτ₁, h₀, h₁]
  -- the germ, slowed down along the line
  set N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, κ p.2.1, p.2.2) with hN
  set N' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, τ p.2.1, p.2.2) with hN'
  have hlc : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.2.1)
      layer := fun f hf => hf.comp (by fun_prop) fun p hp => hp
  have hNc : ContinuousOn N layer := continuousOn_fst.prodMk
    ((hlc κ hκc).prodMk (continuous_snd.comp continuous_snd).continuousOn)
  have hNc' : ContinuousOn N' layer := continuousOn_fst.prodMk
    ((hlc τ hτc).prodMk (continuous_snd.comp continuous_snd).continuousOn)
  have hNm : MapsTo N layer layer := fun p hp => hκm hp
  have hNm' : MapsTo N' layer layer := fun p hp => hτm hp
  have hNl : MapsTo N midline midline := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨κ t, hκm ht, rfl⟩
  have hNl' : MapsTo N' midline midline := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨τ t, hτm ht, rfl⟩
  have hNN : ∀ p ∈ layer, N (N' p) = p := fun p hp => by
    simp only [hN, hN', hκτ p.2.1 hp]
  set ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => φ (N p) with hψ
  have hψm : ∀ t ∈ Icc (0 : ℝ) 1, ψ (mid t) = mid t := fun t ht => by
    have h := hφ _ (hκm ht)
    rw [hτκ t ht] at h
    exact h
  have hψL : ∀ t ∈ Icc (0 : ℝ) 1, ∃ L, HasStrictDerivWithinAt ψ L layer (mid t) ∧
      0 < (L (1, 0, 0)).1 ∧ L (0, 1, 0) = (0, 1, 0) ∧ ∃ l > 0, L (0, 0, 1) = (0, 0, l) := by
    intro t ht
    have hmt : mid t ∈ layer := ht
    have h₁ := (hκd t ht).comp (f := coord 1) (p := mid t) (D := layer)
      ((hasStrictDerivWithinAt_affine (coord 1) 0).congr
        (Eventually.of_forall fun q => by simp)) hmt
      (by filter_upwards [self_mem_nhdsWithin] with q hq using hq)
    have h₂ : HasStrictDerivWithinAt N _ layer (mid t) := HasFDerivAtFilter.prodMk
      ((hasStrictDerivWithinAt_affine (coord 0) 0).congr (Eventually.of_forall fun q => by simp))
      (HasFDerivAtFilter.prodMk h₁
        ((hasStrictDerivWithinAt_affine (coord 2) 0).congr (Eventually.of_forall fun q => by simp)))
    have h₃ := HasStrictDerivWithinAt.comp (f := N) (p := mid t) (hL _ (hκm ht)) h₂ hmt
      (by filter_upwards [self_mem_nhdsWithin] with q hq using hNm hq)
    refine ⟨_, h₃, ?_, ?_, l (κ t), hl _ (hκm ht), ?_⟩
    · simpa [mid] using hs _ (hκm ht)
    · have h := congrArg ((c (κ t))⁻¹ • ·) (hct _ (hκm ht))
      simp only [← map_smul] at h
      simpa [mid, (hc _ (hκm ht)).ne'] using h
    · simpa [mid] using hz _ (hκm ht)
  have hψl : ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → ψ p ∈ layer ∧
      ∀ e, p.2.1 = level e → (ψ p).2.1 = level e := by
    filter_upwards [eventually_comp hNc hNm hNl hlayer] with p hp hpl
    refine ⟨(hp hpl).1, fun e he => (hp hpl).2 e ?_⟩
    simp only [hN, he, (hlev e).2.2]
  -- the tube in which `φ` is the identity on the fixed levels
  have hr : ∀ e, ∃ r > 0, e ∈ A → ∀ p, p.2.1 = level e → girth p < r → φ p = p := by
    intro e
    by_cases he : e ∈ A
    · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hA e he)
      refine ⟨r, hr, fun _ p hp hpr => h ?_ hp⟩
      rwa [← hp, dist_mid]
    · exact ⟨1, one_pos, fun h => absurd h he⟩
  choose r hr hrA using hr
  set δ' : ℝ := min δ (min (r false) (r true)) with hδ'
  have hδ'₀ : 0 < δ' := lt_min hδ (lt_min (hr _) (hr _))
  have hδr : ∀ e, δ' ≤ r e := fun e =>
    (min_le_right _ _).trans (by cases e; exacts [min_le_left _ _, min_le_right _ _])
  obtain ⟨g, hgc, hgi, hg₀, hgδ, hg₁, hgf, hgl, hgz⟩ := exists_lineIsotopy hψm hψL hψl hδ'₀
  set ω : ℝ × ℝ × ℝ → ℝ := fun p => max 0 (min 1 (2 - 2 * girth p / δ')) with hω
  have hω₀ : ∀ p, ω p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hωc : Continuous ω := by
    have := continuous_girth
    fun_prop
  have hωδ : ∀ p, δ' ≤ girth p → ω p = 0 := fun p hp => by
    have h : 2 ≤ 2 * girth p / δ' := (le_div_iff₀ hδ'₀).2 (by linarith)
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hω₁ : ∀ p, girth p ≤ δ' / 2 → ω p = 1 := fun p hp => by
    have h : 2 * girth p / δ' ≤ 1 := (div_le_one hδ'₀).2 (by linarith)
    simp only [hω]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hωg : ∀ p q : ℝ × ℝ × ℝ, p.1 = q.1 → p.2.2 = q.2.2 → ω p = ω q := fun p q h h' => by
    simp only [hω, girth, h, h']
  set M : I → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u p =>
    (p.1, p.2.1 + u * ω p * (τ p.2.1 - p.2.1), p.2.2) with hM
  have huω : ∀ (u : I) p, (u : ℝ) * ω p ∈ Icc (0 : ℝ) 1 := fun u p =>
    ⟨mul_nonneg u.2.1 (hω₀ p).1, mul_le_one₀ u.2.2 (hω₀ p).1 (hω₀ p).2⟩
  have hMl : ∀ u, MapsTo (M u) layer layer := fun u p hp => by
    have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem hp (hτm hp) (huω u p)
    change p.2.1 + u * ω p * (τ p.2.1 - p.2.1) ∈ Icc (0 : ℝ) 1
    simpa using this
  have hMi : ∀ u, InjOn (M u) layer := by
    intro u p hp q hq h
    have h₁ : p.1 = q.1 := (Prod.ext_iff.1 h).1
    have h₂ : p.2.2 = q.2.2 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2
    have h₃ : p.2.1 + u * ω p * (τ p.2.1 - p.2.1) = q.2.1 + u * ω p * (τ q.2.1 - q.2.1) := by
      conv_rhs => rw [hωg p q h₁ h₂]
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
    refine Prod.ext h₁ (Prod.ext ?_ h₂)
    rcases lt_trichotomy p.2.1 q.2.1 with hlt | heq | hlt
    · exact absurd h₃ (add_mul_sub_lt (huω u p) hlt (hτ hp hq hlt)).ne
    · exact heq
    · exact absurd h₃ (add_mul_sub_lt (huω u p) hlt (hτ hq hp hlt)).ne'
  have hMe : ∀ u e, ∀ p : ℝ × ℝ × ℝ, p.2.1 = level e → M u p = p := fun u e p hp => by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change p.2.1 + u * ω p * (τ p.2.1 - p.2.1) = p.2.1
    rw [hp, (hlev e).2.1, sub_self, mul_zero, add_zero]
  refine ⟨fun u p => g u (M u p), ?_, fun u => ⟨?_, fun p hp => (hgi u).2 (hMl u hp)⟩, fun p => ?_,
    fun u p hp => ?_, ?_, fun u => ?_, fun u e p hp => ⟨?_, fun he => ?_⟩, fun u t ht z hz => ?_⟩
  · refine hgc.comp (f := fun p : I × ℝ × ℝ × ℝ => (p.1, M p.1 p.2)) (continuousOn_fst.prodMk ?_)
      fun p hp => ⟨mem_univ _, hMl p.1 hp.2⟩
    have h : ContinuousOn (fun p : I × ℝ × ℝ × ℝ => τ p.2.2.1) (univ ×ˢ layer) :=
      (hlc τ hτc).comp continuousOn_snd fun p hp => hp.2
    have h' : ContinuousOn (fun p : I × ℝ × ℝ × ℝ => (p.1 : ℝ) * ω p.2) (univ ×ˢ layer) :=
      ((continuous_subtype_val.comp continuous_fst).mul (hωc.comp continuous_snd)).continuousOn
    have h'' : ContinuousOn (fun p : I × ℝ × ℝ × ℝ => p.2.2.1) (univ ×ˢ layer) := by fun_prop
    exact ContinuousOn.prodMk (by fun_prop) ((h''.add (h'.mul (h.sub h''))).prodMk (by fun_prop))
  · intro p hp q hq h
    exact hMi u hp hq ((hgi u).1 (hMl u hp) (hMl u hq) h)
  · simp only [hM, Icc.coe_zero, zero_mul, add_zero]
    exact hg₀ p
  · have h : δ' ≤ girth p := (min_le_left _ _).trans hp
    have h' : M u p = p := by simp only [hM, hωδ p h, mul_zero, zero_mul, add_zero]
    simp only [h', hgδ u p h]
  · have h : ∀ᶠ p in 𝓝ˢ midline, girth p < δ' / 2 := by
      refine eventually_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨t, ht, rfl⟩
      exact continuous_girth.continuousAt.eventually_lt_const (by rw [girth_mid]; linarith)
    filter_upwards [h, eventually_comp hNc' hNm' hNl' hg₁] with p hp hp' hpl
    have e : M 1 p = N' p := by
      simp only [hM, hN', hω₁ p hp.le, Icc.coe_one, one_mul, add_sub_cancel]
    simp only [e, hp' hpl, hψ, hNN p hpl]
  · have e : ∀ t ∈ Icc (0 : ℝ) 1, g u (M u (mid t)) = mid (t + u * (τ t - t)) := fun t ht => by
      have h : M u (mid t) = mid (t + u * (τ t - t)) := by
        simp only [hM, hω₁ (mid t) (by rw [girth_mid]; linarith), mul_one]
        rfl
      have hl : mid (t + u * (τ t - t)) ∈ layer := h ▸ hMl u (show mid t ∈ layer from ht)
      rw [h]
      exact hgf u _ (hψm (t + u * (τ t - t)) hl)
    have hs : (fun t => t + (u : ℝ) * (τ t - t)) '' Icc 0 1 = Icc 0 1 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht (hτm ht) u.2
        simpa using this
      · have := intermediate_value_Icc (f := fun t => t + (u : ℝ) * (τ t - t)) zero_le_one
          (by fun_prop)
        simpa [hτ₀, hτ₁] using this
    rw [midline, image_image, image_congr e]
    conv_rhs => rw [← hs, image_image]
  · simp only [hMe u e p hp]
    exact hgl u e p hp
  · simp only [hMe u e p hp]
    rcases le_or_gt δ' (girth p) with h | h
    · exact hgδ u p h
    · refine hgf u p ?_
      have h' : N p = p := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        change κ p.2.1 = p.2.1
        rw [hp, (hlev e).2.2]
      simp only [hψ, h']
      exact hrA e he p hp (h.trans_le (hδr e))
  · exact hgz u _ (hMl u (show ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ layer from ht)) z hz

end FurtherTheorems.GraphHQFT.Thickening

end

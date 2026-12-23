/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.SlabPath

/-!
# The complement of a ribbon graph near a coupon

Around its square, in the plane of this square, a coupon meets the graph in the straight
continuations of its arcs only.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.shadow`: the square of a coupon and these continuations.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_room`: the slab over a square larger than that of the
  coupon, off these points, lies in the complement of the graph.
-/

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open scoped Manifold Topology unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons)

/-- The points of the plane of a coupon that are on its square or on the straight continuation of
an arc on one of its bases. -/
def shadow : Set (ℝ × ℝ) :=
  {y | y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∨ ∃ top, ∃ i : Fin (Γ.legs c top).length,
    y.1 = portPlace (Γ.legs c top).length i (1 / 2) ∧ if top then 1 ≤ y.2 else y.2 ≤ 0}

/-- The square `[0, 1]²` enlarged by `ε`. -/
def room (ε : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-ε) (1 + ε) ×ˢ Ioo (-ε) (1 + ε)

theorem convex_room (ε : ℝ) : Convex ℝ (room ε) :=
  (convex_Ioo _ _).prod (convex_Ioo _ _)

theorem joint_mem_shadow (top : Bool) (i : Fin (Γ.legs c top).length) (e : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    ((joint (Γ.legs c top).length i e top (1 / 2) (t - level e) z).1,
      (joint (Γ.legs c top).length i e top (1 / 2) (t - level e) z).2.1) ∈ Γ.shadow c := by
  refine .inr ⟨top, i, ?_⟩
  obtain ⟨h₀, h₁⟩ := ht
  cases e <;> cases top <;> norm_num [joint, level] <;> linarith

theorem eventually_mem_shadow {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∀ᶠ q in 𝓝 p, ContinuousAt (Γ.coupon c) q ∧
      (Γ.coupon c q ∈ Γ.support → (q.1, q.2.1) ∈ Γ.shadow c ∧ q.2.2 = 0) := by
  obtain ⟨U, hU, hbU, hs, hi, -⟩ := Γ.isThick_coupon c
  have hw : U ∩ within ∅ = U := by simp [within]
  rw [hw] at hs hi
  have hUp : U ∈ 𝓝 p := hU.mem_nhds (hbU hp)
  have hc : ContinuousAt (Γ.coupon c) p := hs.continuousOn.continuousAt hUp
  refine .and (Filter.mem_of_superset hUp fun q hq =>
    hs.continuousOn.continuousAt (hU.mem_nhds hq)) ?_
  simp only [support, mem_union, mem_iUnion, or_imp, forall_exists_index]
  refine .and (Filter.eventually_all.2 fun c' => ?_) (Filter.eventually_all.2 fun r => ?_)
  · have hb : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ box := fun q hq =>
      ⟨hq.1, hq.2.1, by rw [show q.2.2 = 0 from hq.2.2]; norm_num⟩
    by_cases h : c' = c
    · subst h
      refine Filter.mem_of_superset hUp ?_
      rintro q hq ⟨q', hq', h⟩
      rw [← hi (hbU (hb hq')) hq h]
      exact ⟨.inl ⟨hq'.1, hq'.2.1⟩, hq'.2.2⟩
    · have hK : IsCompact (Γ.coupon c' '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)})) :=
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)).image_of_continuousOn
          ((Γ.continuousOn_thick (.inr c')).mono hb)
      refine (hc.eventually (hK.isClosed.isOpen_compl.mem_nhds fun h' => ?_)).mono
        fun q hq hq' => (hq hq').elim
      exact (Γ.coupon_disjoint c' c h).notMem_of_mem_left (image_mono hb h')
        (mem_image_of_mem _ hp)
  · have hm : ∀ t : I, ((1 / 2 : ℝ), (t : ℝ), (0 : ℝ)) ∈ box := fun t =>
      ⟨by norm_num, t.2, by norm_num⟩
    have hr : Continuous fun t : I => Γ.arc r (1 / 2, t, 0) :=
      (Γ.continuousOn_thick (.inl r)).comp_continuous (by fun_prop) hm
    suffices H : ∀ᶠ q in 𝓝 p, ∀ t ∈ (univ : Set I), Γ.arc r (1 / 2, t, 0) = Γ.coupon c q →
        (q.1, q.2.1) ∈ Γ.shadow c ∧ q.2.2 = 0 by
      refine H.mono ?_
      rintro q hq ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩
      exact hq ⟨t, ht⟩ trivial h
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t₀ _ => ?_
    by_cases h : Γ.arc r (1 / 2, t₀, 0) = Γ.coupon c p
    · obtain ⟨e, top, he, ht₀⟩ := Γ.arc_coupon r c _ (hm t₀) p hp h
      obtain ⟨i, hi'⟩ := List.get_of_mem he
      obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
      rw [hi'] at H
      have ht₀ : (t₀ : ℝ) = level e := ht₀
      have hj : Continuous fun z : (ℝ × ℝ × ℝ) × I =>
          joint (Γ.legs c top).length i e top (1 / 2) (z.2 - level e) 0 := by
        unfold joint
        split_ifs <;> fun_prop
      have h₁ : ∀ᶠ z : (ℝ × ℝ × ℝ) × I in 𝓝 (p, t₀),
          joint (Γ.legs c top).length i e top (1 / 2) (z.2 - level e) 0 ∈ U := by
        refine hj.continuousAt.eventually (hU.mem_nhds (hbU ?_))
        simp only [ht₀, sub_self]
        exact joint_mem i e top (by norm_num) (by norm_num)
      have h₂ : ∀ᶠ z : (ℝ × ℝ × ℝ) × I in 𝓝 (p, t₀), |(z.2 : ℝ) - level e| < δ := by
        have hd : Continuous fun z : (ℝ × ℝ × ℝ) × I => |(z.2 : ℝ) - level e| := by fun_prop
        exact hd.continuousAt.eventually (Iio_mem_nhds (by simpa [ht₀] using hδ))
      have h₃ : ∀ᶠ z : (ℝ × ℝ × ℝ) × I in 𝓝 (p, t₀), z.1 ∈ U :=
        continuousAt_fst.eventually hUp
      filter_upwards [h₁, h₂, h₃] with z hz₁ hz₂ hz₃ hz
      have h' := H (1 / 2) (by norm_num) 0 (by norm_num) _ hz₂
      rw [add_sub_cancel] at h'
      rw [← hi hz₁ hz₃ (h'.symm.trans hz)]
      refine ⟨Γ.joint_mem_shadow c top i e z.2.2 0, ?_⟩
      unfold joint
      split_ifs <;> rfl
    · have h₁ : Filter.Tendsto (fun z : (ℝ × ℝ × ℝ) × I => Γ.arc r (1 / 2, z.2, 0)) (𝓝 (p, t₀))
          (𝓝 (Γ.arc r (1 / 2, t₀, 0))) := (hr.comp continuous_snd).tendsto (p, t₀)
      have h₂ : Filter.Tendsto (fun z : (ℝ × ℝ × ℝ) × I => Γ.coupon c z.1) (𝓝 (p, t₀))
          (𝓝 (Γ.coupon c p)) := hc.tendsto.comp (continuous_fst.tendsto (p, t₀))
      exact ((h₁.prodMk_nhds h₂).eventually (isClosed_diagonal.isOpen_compl.mem_nhds h)).mono
        fun z hz hz' => (hz hz').elim

/-- Near a coupon the graph lies in the plane of the coupon, over its shadow. -/
theorem exists_room : ∃ ε > 0, ContinuousOn (Γ.coupon c) (slab (room ε) (Γ.shadow c)) ∧
    MapsTo (Γ.coupon c) (slab (room ε) (Γ.shadow c)) Γ.supportᶜ := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨ε, hε, H⟩ := (Metric.hasBasis_nhdsSet_thickening hb).eventually_iff.1
    (eventually_nhdsSet_iff_forall.2 fun p hp => Γ.eventually_mem_shadow c hp)
  have h : ∀ p ∈ slab (room ε) (Γ.shadow c), p ∈ Metric.thickening ε box := by
    rintro ⟨s, t, z⟩ ⟨⟨hs, ht⟩, hz, -⟩
    have hd : ∀ {s : ℝ}, s ∈ Ioo (-ε) (1 + ε) → |s - projIcc (0 : ℝ) 1 zero_le_one s| < ε := by
      intro s hs
      rcases le_total s 0 with h | h
      · rw [projIcc_of_le_left _ h, abs_lt]
        constructor <;> simp <;> linarith [hs.1]
      rcases le_total 1 s with h' | h'
      · rw [projIcc_of_right_le _ h', abs_lt]
        constructor <;> simp <;> linarith [hs.2]
      · rw [projIcc_of_mem _ ⟨h, h'⟩]
        simpa using hε
    refine Metric.mem_thickening_iff.2 ⟨(projIcc (0 : ℝ) 1 zero_le_one s,
      projIcc (0 : ℝ) 1 zero_le_one t, z), ⟨Subtype.coe_prop _, Subtype.coe_prop _, hz⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq]
    simpa [Real.dist_eq, hε] using ⟨hd hs, hd ht⟩
  exact ⟨ε, hε, fun p hp => (H (h p hp)).1.continuousWithinAt,
    fun p hp hp' => hp.2.2 ((H (h p hp)).2 hp').2 ((H (h p hp)).2 hp').1⟩

end FurtherTheory.GraphHQFT.RibbonGraph

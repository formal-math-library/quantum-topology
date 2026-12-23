/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Graph

/-!
# Refinements of upright graphs

An upright graph is refined by cutting its arcs at small coupons with one input and one output.  The
arcs of the refinement run on those of the graph, at any speed.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement`: refinements, seen through a map of the
  manifolds.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.height`: the place of a point of the parallel copy
  of an arc on that of the arc on which it runs.
-/

open Set RibbonGraphB
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- Points on the lines of an embedded box have heights that depend continuously on them. -/
theorem exists_continuous_height {Y K : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace K]
    {F : ℝ × ℝ × ℝ → Y} (hF : ContinuousOn F box) (hi : InjOn F box) {s z : K → ℝ} {u : K → Y}
    (hs : ∀ k, s k ∈ Icc (0 : ℝ) 1) (hz : ∀ k, z k ∈ Icc (-1 : ℝ) 1) (hu : Continuous u)
    (h : ∀ k, ∃ t ∈ Icc (0 : ℝ) 1, u k = F (s k, t, z k)) :
    ∃ θ : C(K, I), ∀ k, u k = F (s k, θ k, z k) := by
  have : CompactSpace box := isCompact_iff_compactSpace.1
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  choose θ hθ hu' using h
  have he : Topology.IsEmbedding (box.domRestrict F) := by
    have hc : Topology.IsClosedEmbedding (box.domRestrict F) :=
      hF.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)
    exact hc.isEmbedding
  have hc : Continuous fun k => (⟨(s k, θ k, z k), hs k, hθ k, hz k⟩ : box) :=
    he.continuous_iff.2 (hu.congr hu')
  exact ⟨⟨fun k => ⟨θ k, hθ k⟩, (continuous_subtype_val.comp hc).snd.fst.subtype_mk _⟩, hu'⟩

namespace UprightGraph

variable {V W : HQFT.Cobordism.{0} 2}

/-- The upright graph `Γ'` **refines** the upright graph `Γ`, seen through the embedding `j`.  The
coupons of `Γ` are coupons of `Γ'`, the other coupons of `Γ'` have one input and one output and lie
on arcs of `Γ`, which run straight through their middle thirds, and an arc of `Γ'` runs on an arc of
`Γ`. -/
structure Refinement (Γ' : UprightGraph W) (Γ : UprightGraph V) (j : V.W → W.W) where
  continuous : Continuous j
  injective : Function.Injective j
  mapsTo_boundary : MapsTo j ((𝓡∂ (2 + 1)).boundary V.W) ((𝓡∂ (2 + 1)).boundary W.W)
  mapsTo_support : MapsTo j Γ.support Γ'.support
  /-- The arc of `Γ` on which an arc of `Γ'` runs. -/
  arc : Γ'.Arc → Γ.Arc
  /-- A coupon of `Γ` in `Γ'`. -/
  coupon : Γ.Coupon → Γ'.Coupon
  injective_coupon : coupon.Injective
  size_eq : ∀ c, Γ'.size (coupon c) = Γ.size c
  arc_leg : ∀ top c i, arc (Γ'.leg top ⟨coupon c, i⟩) = Γ.leg top ⟨c, i.cast (size_eq c)⟩
  coupon_eq : ∀ c, EqOn (Γ'.coupon (coupon c)) (j ∘ Γ.coupon c) box
  arc_eq : ∀ r, ∀ q ∈ box, ∃ t ∈ Icc (0 : ℝ) 1, Γ'.arc r q = j (Γ.arc (arc r) (q.1, t, q.2.2))
  size_inserted : ∀ c ∉ range coupon, Γ'.size c = 1
  arc_inserted : ∀ c ∉ range coupon, ∀ i i', arc (Γ'.leg true ⟨c, i⟩) = arc (Γ'.leg false ⟨c, i'⟩)
  coupon_inserted : ∀ c ∉ range coupon, ∀ i : Fin (Γ'.size c), ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      Γ'.coupon c (portPlace 1 0 s, t, z) = j (Γ.arc (arc (Γ'.leg false ⟨c, i⟩)) (s, t', z))

namespace Refinement

variable {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W} (F : Γ'.Refinement Γ j)

include F in
theorem continuousOn_comp_arc (r : Γ.Arc) : ContinuousOn (j ∘ Γ.arc r) box :=
  F.continuous.comp_continuousOn (Γ.continuousOn_arc r)

include F in
theorem injOn_comp_arc (r : Γ.Arc) : InjOn (j ∘ Γ.arc r) box :=
  F.injective.injOn.comp (Γ.isThick_arc r).injOn_box (mapsTo_univ _ _)

theorem exists_height (r : Γ'.Arc) : ∃ θ : C(I, I), ∀ t,
    (Γ'.front r t : W.W) = j (Γ.front (F.arc r) (θ t)) :=
  exists_continuous_height (F.continuousOn_comp_arc (F.arc r)) (F.injOn_comp_arc (F.arc r))
    (fun _ => by norm_num) (fun _ => by norm_num)
    (continuous_subtype_val.comp (Γ'.front r).continuous)
    fun t => F.arc_eq r (1 / 2, t, 1) ⟨by norm_num, t.2, by norm_num⟩

/-- The place of a point of the parallel copy of an arc on that of the arc on which it runs. -/
def height (r : Γ'.Arc) : C(I, I) :=
  (F.exists_height r).choose

theorem front_eq (r : Γ'.Arc) (t : I) :
    (Γ'.front r t : W.W) = j (Γ.front (F.arc r) (F.height r t)) :=
  (F.exists_height r).choose_spec t

/-- There is only one such place. -/
theorem eq_height {r : Γ'.Arc} {s t : I} (h : (Γ'.front r t : W.W) = j (Γ.front (F.arc r) s)) :
    F.height r t = s :=
  Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (F.injOn_comp_arc _
    ⟨by norm_num, (F.height r t).2, by norm_num⟩ ⟨by norm_num, s.2, by norm_num⟩
      ((F.front_eq r t).symm.trans h)))

/-- The interior of an arc of the refinement runs in the interior of an arc. -/
theorem mem_Ioo {r : Γ'.Arc} {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (ht : q.2.1 ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht' : t ∈ Icc (0 : ℝ) 1) (h : Γ'.arc r q = j (Γ.arc (F.arc r) (q.1, t, q.2.2))) :
    t ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ e, t ≠ level e := by
    rintro e rfl
    by_cases hr : F.arc r ∈ range (Γ.leg !e)
    · obtain ⟨a, ha⟩ := hr
      have h₁ := Γ.arc_level (!e) a hq.1 hq.2.2
      rw [ha, Bool.not_not] at h₁
      have hb : (portPlace (Γ.size a.1) a.2 q.1, level (!e), q.2.2) ∈ box :=
        ⟨portPlace_mem a.2 hq.1, level_mem _, hq.2.2⟩
      obtain ⟨top, -, -, h₃⟩ := Γ'.arc_coupon r (F.coupon a.1) q hq _ hb
        (h.trans ((congrArg j h₁).trans (F.coupon_eq a.1 hb).symm))
      cases top <;> simp [level] at h₃ <;> simp [h₃] at ht
    · obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc (F.arc r)
      obtain ⟨U', -, hU', -, -, H'⟩ := Γ'.isThick_arc r
      have hb := F.mapsTo_boundary ((H (q.1, level e, q.2.2) ⟨hU ⟨hq.1, level_mem e, hq.2.2⟩,
        fun _ => (level_mem e).1, fun _ => (level_mem e).2⟩).2.1.2 ⟨e, hr, rfl⟩)
      rw [← h] at hb
      obtain ⟨e', -, he'⟩ := (H' q ⟨hU' hq, fun _ => ht.1.le, fun _ => ht.2.le⟩).2.1.1 hb
      cases e' <;> simp [level] at he' <;> simp [he'] at ht
  exact ⟨ht'.1.lt_of_ne' (by simpa [level] using key false),
    ht'.2.lt_of_ne (by simpa [level] using key true)⟩

end Refinement

end UprightGraph

end FurtherTheorems.GraphHQFT

end

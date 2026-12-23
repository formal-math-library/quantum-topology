/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CutBox
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Seam

/-!
# The boxes of a part of a ribbon graph

The ribbon graph of a piece is given the boxes of a larger graph, cut off at the boundary of the
piece.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.IsSeam.graph`: the ribbon graph with these boxes.
* `FurtherTheorems.GraphHQFT.Thickening.IsSeam.sameStrata`: it has the same strata.
-/

open Set Function Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick within level_false level_true)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Δ : RibbonGraph W} {j : V.W → W.W}
  {arc : Fin Γ.arcs → Fin Δ.arcs} {coupon : Fin Γ.coupons → Fin Δ.coupons} {ι : Type}
  {tip : ι → Fin Γ.arcs × Bool} {joint : ι → Fin Δ.coupons × Bool} {tail : ι → ℝ × ℝ × ℝ → W.W}

namespace IsSeam

variable (h : IsSeam j arc coupon tip joint tail)

/-- The continuations of an arc. -/
def tails (r : Fin Γ.arcs) : Bool → ℝ × ℝ × ℝ → W.W :=
  (h.cutArc r).choose

theorem tails_tip (i : ι) : h.tails (tip i).1 (tip i).2 = tail i :=
  (h.cutArc (tip i).1).choose_spec.1 i rfl

/-- The new box of an arc. -/
def cutBox (r : Fin Γ.arcs) : CutBox j {e | ∀ c top, (arc r, e) ∉ Δ.legs c top}
    {e | (r, e) ∈ range tip} (Γ.arc r) (Δ.arc (arc r)) (h.tails r) :=
  Classical.choice ((h.cutArc r).choose_spec.2.nonempty_cutBox h.isPiece)

/-- The new box of a coupon, which is the old one. -/
def couponBox (_ : IsSeam j arc coupon tip joint tail) (c : Fin Γ.coupons) : ℝ × ℝ × ℝ → V.W :=
  have : Nonempty V.W := ⟨Γ.coupon c 0⟩
  invFun j ∘ Δ.coupon (coupon c)

theorem apply_couponBox {c : Fin Γ.coupons} {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    j (h.couponBox c p) = Δ.coupon (coupon c) p :=
  have : Nonempty V.W := ⟨Γ.coupon c 0⟩
  invFun_eq ⟨_, (h.coupon_eq c hp).symm⟩

/-- The boxes of the coupons are the old ones. -/
theorem couponBox_eq {c : Fin Γ.coupons} {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    h.couponBox c p = Γ.coupon c p :=
  h.isPiece.isClosedEmbedding.injective ((h.apply_couponBox hp).trans (h.coupon_eq c hp))

include h in
theorem notMem_range_tip {r : Fin Γ.arcs} {e : Bool} {c : Fin Γ.coupons} {top : Bool}
    (hr : (r, e) ∈ Γ.legs c top) : (r, e) ∉ range tip := fun he =>
  (h.free_iff (r, e)).2 (.inr he) c top hr

/-- The new box of an arc is in the old arc and in its continuations. -/
theorem apply_cutBox (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (withHeight (h.cutBox r).height p ∈ box ∧
        j ((h.cutBox r).toFun p) = Δ.arc (arc r) (withHeight (h.cutBox r).height p)) ∨
      ∃ i, (tip i).1 = r ∧ j ((h.cutBox r).toFun p) ∈ tail i '' beyond (tip i).2 := by
  have hm := (h.cutBox r).height_mem hp.1 hp.2.2 hp.2.1
  rw [(h.cutBox r).apply hp]
  by_cases h₀ : ∀ e, 0 ≤ inward e ((h.cutBox r).height p)
  · exact .inl ⟨⟨hp.1, ⟨h₀ false, sub_nonneg.1 (h₀ true)⟩, hp.2.2⟩, prolonged_of_mem h₀⟩
  · push Not at h₀
    obtain ⟨e, he⟩ := h₀
    have hE : (r, e) ∈ range tip := by_contra fun hE => he.not_ge ((hm e).2 hE)
    obtain ⟨i, hi⟩ := id hE
    refine .inr ⟨i, congrArg Prod.fst hi, withHeight (h.cutBox r).height p, ?_, ?_⟩
    · rw [hi]
      exact ⟨⟨hp.1, trivial, hp.2.2⟩, (hm e).1 hE, he⟩
    · rw [prolonged_of_neg he, ← h.tails_tip, hi]

include h in
theorem setOf_free (r : Fin Γ.arcs) : {e | ∀ c top, (r, e) ∉ Γ.legs c top} =
    {e | ∀ c top, (arc r, e) ∉ Δ.legs c top} ∪ {e | (r, e) ∈ range tip} :=
  ext fun e => h.free_iff (r, e)

theorem isThick_couponBox (c : Fin Γ.coupons) : IsThick V ∅ (h.couponBox c) := by
  have : Nonempty V.W := ⟨Γ.coupon c 0⟩
  have hc := Δ.isThick_coupon (coupon c)
  have hc' := Γ.isThick_coupon c
  have hw : ∀ p, p ∈ within ∅ := fun p => ⟨fun h => h.elim, fun h => h.elim⟩
  rw [← union_empty ∅]
  refine h.isPiece.isThick_invFun hc (eventually_nhdsSet_iff_forall.2 fun p hp => ?_)
  have h₁ : Δ.coupon (coupon c) p ∈ interior (range j) := by
    obtain ⟨U, -, hU, -, -, H⟩ := hc'
    rw [h.coupon_eq c hp]
    by_contra h₁
    obtain ⟨e, he, -⟩ := (H p ⟨hU hp, hw p⟩).2.1.1 ((h.isPiece.mem_boundary_iff _).2 (.inr h₁))
    exact he
  have h₂ := hc.contMDiffWithinAt hp
  rw [eq_univ_of_forall hw] at h₂
  filter_upwards [h₂.contMDiffAt univ_mem |>.continuousAt (isOpen_interior.mem_nhds h₁)]
    with q hq _
  exact iff_of_true (interior_subset hq) (hw q)

/-- Near an attached end the new box of an arc is the old one. -/
theorem exists_apply_eq {r : Fin Γ.arcs} {e : Bool} {c : Fin Γ.coupons} {top : Bool}
    (hr : (r, e) ∈ Γ.legs c top) : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ,
      |t| < δ → j ((h.cutBox r).toFun (s, level e + t, z)) =
        Δ.arc (arc r) (s, level e + t, z) := by
  have hE := h.notMem_range_tip hr
  obtain ⟨U, hU, hb, H⟩ := mem_nhdsSet_iff_exists.1 (h.cutBox r).apply_eq
  obtain ⟨η, hη, hηU⟩ := exists_wideBox_subset hU hb
  refine ⟨min η (1 / 2), by positivity, fun s hs z hz t ht => ?_⟩
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.1 ht
  rw [abs_lt] at ht₁ ht₂
  have he : |inward e (level e + t)| < 1 / 2 := by
    cases e <;> simp only [inward, level_false, level_true, cond_true, cond_false, abs_lt] <;>
      constructor <;> linarith
  obtain ⟨he₁, he₂⟩ := abs_lt.1 he
  have hne : ∀ e', e' ≠ e → 0 ≤ inward e' (level e + t) := fun e' he' => by
    obtain rfl : e' = !e := by cases e <;> cases e' <;> simp_all
    rw [inward_not]
    linarith
  have hp : (s, level e + t, z) ∈ wideBox η := by
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
    cases e <;> simp only [level_false, level_true] <;> constructor <;> linarith
  have hl : withHeight (h.cutBox r).height (s, level e + t, z) = (s, level e + t, z) := by
    rw [withHeight, (h.cutBox r).height_of_notMem hE he₂.le]
  refine (H (hηU hp) (mem_within_iff_inward.2 fun e' he' => hne e' ?_)).trans ?_
  · rintro rfl
    rw [← h.setOf_free] at he'
    exact he' c top hr
  · rw [hl]
    by_cases h₀ : ∀ e', 0 ≤ inward e' (level e + t)
    · exact prolonged_of_mem h₀
    · push Not at h₀
      obtain ⟨e', he'⟩ := h₀
      obtain rfl : e' = e := by_contra fun hn => he'.not_ge (hne e' hn)
      rw [prolonged_of_neg he']
      exact congrFun ((h.cutArc r).choose_spec.2.hasTails.eq_of_notMem e' hE) _

/-- **The ribbon graph of the piece with the boxes of the larger one**, cut off at its boundary. -/
def graph : RibbonGraph V where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs := Γ.legs
  arc r := (h.cutBox r).toFun
  coupon := h.couponBox
  isThick_arc r := h.setOf_free r ▸ (h.cutBox r).isThick
  isThick_coupon := h.isThick_couponBox
  arc_eq_coupon c top i := by
    have : Nonempty V.W := ⟨Γ.coupon c 0⟩
    obtain ⟨δ, hδ, H⟩ := h.exists_apply_eq (List.get_mem (Γ.legs c top) i)
    obtain ⟨δ', hδ', H'⟩ := Δ.arc_eq_coupon (coupon c) top
      (i.cast (RibbonGraph.length_of_eq_map (h.legs_eq c top)).symm)
    refine ⟨min δ δ', by positivity, fun s hs z hz t ht => ?_⟩
    obtain ⟨ht, ht'⟩ := lt_min_iff.1 ht
    have h₁ := H s hs z hz t ht
    have h₂ := H' s hs z hz t ht'
    rw [RibbonGraph.get_of_eq_map (h.legs_eq c top)] at h₂
    simp only [Fin.val_cast, RibbonGraph.length_of_eq_map (h.legs_eq c top)] at h₂
    exact (leftInverse_invFun h.isPiece.isClosedEmbedding.injective _).symm.trans
      (congrArg (invFun j) (h₁.trans h₂))
  coupon_disjoint c c' hc := by
    have hb : ∀ c, h.couponBox c '' box = Γ.coupon c '' box := fun c =>
      image_congr fun p hp => h.couponBox_eq hp
    rw [hb, hb]
    exact Γ.coupon_disjoint c c' hc
  arc_disjoint r r' hr := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    have he := congrArg j he
    rcases h.apply_cutBox r hp with ⟨hq, h₁⟩ | ⟨i, hi, h₁⟩ <;>
      rcases h.apply_cutBox r' hp' with ⟨hq', h₂⟩ | ⟨i', hi', h₂⟩
    · exact disjoint_left.1 (Δ.arc_disjoint _ _ (h.injective_arc.ne hr))
        (mem_image_of_mem _ hq) ⟨_, hq', h₂.symm.trans (he.trans h₁)⟩
    · exact disjoint_left.1 (h.tail_arc i' r (hi' ▸ hr)) (he ▸ h₂) ⟨_, hq, h₁.symm⟩
    · exact disjoint_left.1 (h.tail_arc i r' (hi ▸ hr.symm)) h₁ ⟨_, hq', h₂.symm.trans he⟩
    · refine disjoint_left.1 (h.tail_disjoint (show i ≠ i' from fun hi'' => hr ?_)) h₁ (he ▸ h₂)
      rw [← hi, ← hi', hi'']
  arc_coupon r c p hp q hq hpq := by
    have he := (congrArg j hpq).trans (h.apply_couponBox hq)
    rcases h.apply_cutBox r hp with ⟨hq', h₁⟩ | ⟨i, hi, h₁⟩
    · obtain ⟨e, top, hm, hl⟩ := Δ.arc_coupon _ _ _ hq' _ hq (h₁.symm.trans he)
      rw [h.legs_eq, List.mem_map] at hm
      obtain ⟨⟨r', e'⟩, hm, hr⟩ := hm
      obtain ⟨hr, rfl⟩ := Prod.ext_iff.1 hr
      obtain rfl : r' = r := h.injective_arc hr
      refine ⟨e', top, hm, ?_⟩
      have h₂ : inward e' ((h.cutBox r').height p) = 0 := inward_eq_zero_iff.2 hl
      have h₃ := (h.cutBox r').inward_height_le_iff hp.1 hp.2.2 e' hp.2.1 (level_mem_Icc e')
      have h₄ : (h.cutBox r').height (p.1, level e', p.2.2) = level e' :=
        (h.cutBox r').height_of_notMem (h.notMem_range_tip hm)
          (by rw [inward_eq_zero_iff.2 rfl]; norm_num) _ _
      rw [h₄, inward_eq_zero_iff.2 rfl] at h₃
      exact inward_eq_zero_iff.1 (le_antisymm (h₃.1 h₂.le) (inward_nonneg hp e'))
    · exact (disjoint_left.1 (h.tail_coupon i c) h₁ ⟨q, hq, he.symm⟩).elim
  end_notMem r e he := by
    have h₁ := (h.cutBox r).apply_level e
    exact fun hm => Γ.end_notMem r e he (h₁ ▸ hm)

/-- It has the same strata. -/
def sameStrata : SameStrata Γ h.graph where
  arc := .refl _
  coupon := .refl _
  legs_eq _ _ := (List.map_id _).symm
  image_coupon c := by
    rw [image_image, image_image]
    exact image_congr fun x hx => (h.couponBox_eq (sheet_mem_box hx)).symm
  coupon_eq c x hx y hy hxy := by
    have h₁ := Γ.injOn_thick (.inr c) (sheet_mem_box hx) (sheet_mem_box hy)
      (hxy.trans (h.couponBox_eq (sheet_mem_box hy)))
    obtain rfl : x = y := Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h₁)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₁)
    refine ⟨fun _ => Iff.rfl, ?_⟩
    have h₂ : (fun z => Γ.coupon c (x.1, x.2, z)) =ᶠ[𝓝 0] fun z => h.couponBox c (x.1, x.2, z) := by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with z hz
      exact (h.couponBox_eq ⟨hx.1, hx.2, hz⟩).symm
    rw [speed_congr_of_eventuallyEq h₂]
    exact SameRay.rfl
  image_arc r := (h.cutBox r).image_midline.symm
  arc_eq r := (h.cutBox r).mid_eq

/-- **The arcs of the larger graph are those of the piece**, shortened at its boundary. -/
theorem exists_arc_eq (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
    Δ.arc (arc r) p = j (h.graph.arc r (p.1, t, p.2.2)) ∧ (t = p.2.1 ∨
      ∃ e, (r, e) ∈ range tip ∧ |p.2.1 - level e| < 1 / 2 ∧ |t - level e| < 1 / 2) := by
  let b := h.cutBox r
  have h₀ := inward_nonneg hp
  have habs : ∀ e {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → |t - level e| = inward e t := fun e t ht => by
    cases e
    · exact (congrArg _ (sub_zero t)).trans (abs_of_nonneg ht.1)
    · exact (abs_sub_comm t 1).trans (abs_of_nonneg (sub_nonneg.2 ht.2))
  have key : ∀ t ∈ Icc (0 : ℝ) 1, b.height (p.1, t, p.2.2) = p.2.1 →
      Δ.arc (arc r) p = j (h.graph.arc r (p.1, t, p.2.2)) := fun t ht hl => by
    refine ((b.apply (p := (p.1, t, p.2.2)) ⟨hp.1, ht, hp.2.2⟩).trans ?_).symm
    rw [withHeight, hl]
    exact prolonged_of_mem h₀
  by_cases hE : ∀ e, (r, e) ∈ range tip → 1 / 2 ≤ inward e p.2.1
  · exact ⟨p.2.1, hp.2.1, key _ hp.2.1 (b.height_eq _ _ _ hE), .inl rfl⟩
  · push Not at hE
    obtain ⟨e, he, hpe⟩ := hE
    obtain ⟨t, ht, hl⟩ := b.exists_height_eq hp.1 hp.2.2 (w := p.2.1)
      fun e => ⟨fun _ => (by norm_num : -(1 / 6 : ℝ) ≤ 0).trans (h₀ e), fun _ => h₀ e⟩
    refine ⟨t, ht, key t ht hl, .inr ⟨e, he, (habs e hp.2.1).trans_lt hpe, (habs e ht).trans_lt ?_⟩⟩
    rwa [← b.inward_height_lt_iff hp.1 hp.2.2 e ht, hl]

/-- The middles of the arcs have the same framing lines. -/
theorem arc_half (r : Fin Γ.arcs) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    j (h.graph.arc r (1 / 2, 1 / 2, z)) = Δ.arc (arc r) (1 / 2, 1 / 2, z) := by
  refine ((h.cutBox r).apply ⟨by norm_num, by norm_num, hz⟩).trans ?_
  rw [withHeight, (h.cutBox r).height_half]
  exact prolonged_of_mem fun e => by cases e <;> norm_num [inward]

theorem eventually_apply_level (r : Fin Γ.arcs) (e : Bool) : ∀ᶠ q in 𝓝ˢ unitTile,
    j (h.graph.arc r (q.1, level e, q.2)) = prolonged (Δ.arc (arc r)) (h.tails r)
      (q.1, (h.cutBox r).height (q.1, level e, q.2), q.2) := by
  have hc : Continuous fun q : ℝ × ℝ => (q.1, level e, q.2) := by fun_prop
  have hm : MapsTo (fun q : ℝ × ℝ => (q.1, level e, q.2)) unitTile box := fun q hq =>
    ⟨hq.1, level_mem_Icc e, hq.2⟩
  filter_upwards [(hc.tendsto_nhdsSet hm).eventually (h.cutBox r).apply_eq] with q hq
  exact hq (mem_within_iff_inward.2 fun e' _ => inward_nonneg (mid_mem_box (level_mem_Icc e)) e')

/-- The squares at the ends on the boundary of the piece are those of the continuations. -/
theorem eventually_arc_tip (i : ι) {u : ℝ} (hu : inward (tip i).2 u = -(1 / 6)) :
    ∀ᶠ q in 𝓝ˢ unitTile, j (h.graph.arc (tip i).1 (q.1, level (tip i).2, q.2)) =
      tail i (q.1, u, q.2) := by
  filter_upwards [h.eventually_apply_level (tip i).1 (tip i).2] with q hq
  have h₁ := (h.cutBox (tip i).1).height_level (tip i).2 (mem_range_self i) q.1 q.2
  rw [hq, inward_injective _ (h₁.trans hu.symm), prolonged_of_neg (e := (tip i).2)
    (by simp only [hu]; norm_num), h.tails_tip]

/-- The squares at the other ends are the same. -/
theorem eventually_arc_free {a : Fin Γ.arcs × Bool} (ha : a ∉ range tip) :
    ∀ᶠ q in 𝓝ˢ unitTile, j (h.graph.arc a.1 (q.1, level a.2, q.2)) =
      Δ.arc (arc a.1) (q.1, level a.2, q.2) := by
  filter_upwards [h.eventually_apply_level a.1 a.2] with q hq
  rw [hq, (h.cutBox a.1).height_of_notMem ha (by rw [inward_eq_zero_iff.2 rfl]; norm_num)]
  exact prolonged_of_mem fun e => inward_nonneg (mid_mem_box (level_mem_Icc a.2)) e

end IsSeam

end FurtherTheorems.GraphHQFT.Thickening

end

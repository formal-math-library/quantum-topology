/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Insertion
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponSlab
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.ThickChart

/-!
# Paths off an inserted coupon

A coupon inserted in an arc of a ribbon graph can be pushed away sideways from any compact set that
does not meet the old graph.  So the homotopy classes of paths off the graph stay the same.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.exists_push`: the push.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.bijective_map`: the homotopy classes of paths.
-/

open Set Topology RibbonGraphB FurtherTheorems.GraphHQFT
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

section Stretch

variable {c k a μ : ℝ}

/-- The displacement of the point `a` when `[-c / k, c / k]` is stretched onto `[-c, c]` and all
points beyond `±c` are fixed. -/
def spread (c k a : ℝ) : ℝ :=
  max (-c) (min c (k * max (-c) (min c a))) - max (-c) (min c a)

theorem continuous_spread : Continuous (spread c k) := by
  unfold spread
  fun_prop

theorem spread_neg (hc : 0 ≤ c) : spread c k (-a) = -spread c k a := by
  have h : ∀ b, max (-c) (min c (-b)) = -max (-c) (min c b) := fun b => by
    rcases le_total b c with h₁ | h₁ <;> rcases le_total (-c) b with h₂ | h₂ <;>
      simp only [min_def, max_def] <;> split_ifs <;> linarith
  rw [spread, spread, h, mul_neg, h]
  ring

theorem spread_of_le (hc : 0 < c) (hk : 1 ≤ k) (ha : c ≤ a) : spread c k a = 0 := by
  have h : max (-c) (min c a) = c := by rw [min_eq_left ha, max_eq_right (by linarith)]
  rw [spread, h, min_eq_left (by nlinarith), max_eq_right (by linarith), sub_self]

theorem spread_of_nonneg (hc : 0 < c) (hk : 1 ≤ k) (ha : 0 ≤ a) (hac : a ≤ c) :
    spread c k a = min c (k * a) - a := by
  have h : max (-c) (min c a) = a := by rw [min_eq_right hac, max_eq_right (by linarith)]
  rw [spread, h, max_eq_right (le_min (by linarith) (by nlinarith))]

theorem spread_nonneg (hc : 0 < c) (hk : 1 ≤ k) (ha : 0 ≤ a) : 0 ≤ spread c k a := by
  rcases le_total a c with h | h
  · rw [spread_of_nonneg hc hk ha h, sub_nonneg]
    exact le_min h (by nlinarith)
  · exact (spread_of_le hc hk h).ge

theorem abs_add_spread (hc : 0 < c) (hk : 1 ≤ k) (hμ : 0 ≤ μ) :
    |a + μ * spread c k a| = |a| + μ * spread c k |a| := by
  have h : ∀ {a}, 0 ≤ a → |a + μ * spread c k a| = a + μ * spread c k a := fun ha =>
    abs_of_nonneg (add_nonneg ha (mul_nonneg hμ (spread_nonneg hc hk ha)))
  rcases abs_cases a with ⟨e, ha⟩ | ⟨e, ha⟩ <;> rw [e]
  · exact h ha
  · rw [← h (a := -a) (by linarith), spread_neg hc.le, ← abs_neg]
    ring_nf

theorem abs_le_abs_add_spread (hc : 0 < c) (hk : 1 ≤ k) (hμ : 0 ≤ μ) :
    |a| ≤ |a + μ * spread c k a| := by
  rw [abs_add_spread hc hk hμ]
  exact le_add_of_nonneg_right (mul_nonneg hμ (spread_nonneg hc hk (abs_nonneg a)))

theorem abs_add_spread_le (hc : 0 < c) (hk : 1 ≤ k) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) {b : ℝ}
    (hb : c ≤ b) (ha : |a| ≤ b) : |a + μ * spread c k a| ≤ b := by
  rw [abs_add_spread hc hk hμ]
  rcases le_total |a| c with h | h
  · rw [spread_of_nonneg hc hk (abs_nonneg a) h]
    have h₁ := min_le_left c (k * |a|)
    nlinarith [mul_nonneg (sub_nonneg.2 hμ') (sub_nonneg.2 h)]
  · rwa [spread_of_le hc hk h, mul_zero, add_zero]

theorem le_abs_add_spread (hc : 0 < c) (hk : 1 ≤ k) (ha : c ≤ k * |a|) :
    c ≤ |a + 1 * spread c k a| := by
  rw [abs_add_spread hc hk zero_le_one]
  rcases le_total |a| c with h | h
  · rw [spread_of_nonneg hc hk (abs_nonneg a) h, min_eq_left ha]
    linarith
  · rwa [spread_of_le hc hk h, mul_zero, add_zero]

end Stretch

section Transport

variable {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W}

/-- A homotopy of space that is constant outside a compact set near an embedded box acts on the
manifold. -/
theorem exists_transport (C : ThickChart ∅ f) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hd : K ⊆ C.dom) {θ : I × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} (hθ : Continuous θ)
    (hm : ∀ τ, ∀ p ∈ K, θ (τ, p) ∈ K) (hi : ∀ τ, ∀ p ∉ K, θ (τ, p) = p) :
    ∃ Ψ : C(I × W.W, W.W), (∀ τ, ∀ p ∈ C.dom, Ψ (τ, f p) = f (θ (τ, p))) ∧
      ∀ τ, ∀ w ∉ f '' K, Ψ (τ, w) = w := by
  classical
  have hw : C.dom ∩ within ∅ = C.dom := by simp [within]
  have ho : IsOpen (f '' C.dom) := hw ▸ C.isOpen_image
  have hf : ContinuousOn f C.dom := hw ▸ C.continuousOn
  have hinv : ∀ p ∈ C.dom, C.inv (f p) = p := fun p hp => C.inv_apply p (hw.symm ▸ hp)
  have hθd : ∀ τ, ∀ p ∈ C.dom, θ (τ, p) ∈ C.dom := fun τ p hp => by
    by_cases h : p ∈ K
    · exact hd (hm τ p h)
    · exact (hi τ p h).symm ▸ hp
  let Ψ : I × W.W → W.W := fun x =>
    if x.2 ∈ f '' C.dom then f (θ (x.1, C.inv x.2)) else x.2
  have h₁ : ∀ τ, ∀ p ∈ C.dom, Ψ (τ, f p) = f (θ (τ, p)) := fun τ p hp =>
    (if_pos ⟨p, hp, rfl⟩).trans (congrArg (fun p => f (θ (τ, p))) (hinv p hp))
  have h₂ : ∀ τ, ∀ w ∉ f '' K, Ψ (τ, w) = w := fun τ w h => by
    by_cases hw : w ∈ f '' C.dom
    · obtain ⟨p, hp, rfl⟩ := hw
      rw [h₁ τ p hp, hi τ p fun hK => h ⟨p, hK, rfl⟩]
    · exact if_neg hw
  refine ⟨⟨Ψ, continuous_iff_continuousAt.2 ?_⟩, h₁, h₂⟩
  rintro ⟨τ, w⟩
  by_cases hw' : w ∈ f '' C.dom
  · obtain ⟨p, hp, rfl⟩ := hw'
    have h : ContinuousAt (fun x : I × W.W => f (θ (x.1, C.inv x.2))) (τ, f p) := by
      have hi' : ContinuousAt (fun x : I × W.W => C.inv x.2) (τ, f p) :=
        ContinuousAt.comp (g := C.inv) ((hw ▸ C.continuousOn_inv).continuousAt
          (ho.mem_nhds ⟨p, hp, rfl⟩)) continuousAt_snd
      refine ContinuousAt.comp (g := f) (f := fun x : I × W.W => θ (x.1, C.inv x.2)) ?_
        (hθ.continuousAt.comp (continuousAt_fst.prodMk hi'))
      rw [hinv p hp]
      exact hf.continuousAt (C.isOpen_dom.mem_nhds (hθd τ p hp))
    exact h.congr (Filter.mem_of_superset ((ho.preimage continuous_snd).mem_nhds ⟨p, hp, rfl⟩)
      fun x hx => (if_pos hx).symm)
  · have hc : IsClosed (f '' K) := (hK.image_of_continuousOn (hf.mono hd)).isClosed
    exact continuousAt_snd.congr (Filter.mem_of_superset
      ((hc.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hw' (image_mono hd h))
        fun x hx => (h₂ x.1 x.2 hx).symm)

end Transport

section Path

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y} (Ψ : C(I × Y, Y))
  (hS : ∀ τ, ∀ y ∉ S, Ψ (τ, y) ∉ S) {p q : ↥Sᶜ} (hp : ∀ τ, Ψ (τ, p) = p) (hq : ∀ τ, Ψ (τ, q) = q)

/-- The image of a path at the time `τ` of a homotopy that fixes its ends. -/
def pushPath (γ : Path p q) (τ : I) : Path p q where
  toFun t := ⟨Ψ (τ, γ t), hS τ _ (γ t).2⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [hp])
  target' := Subtype.ext (by simp [hq])

theorem homotopic_pushPath (h₀ : ∀ y, Ψ (0, y) = y) (γ : Path p q) :
    γ.Homotopic (pushPath Ψ hS hp hq γ 1) :=
  ⟨⟨⟨⟨fun x => pushPath Ψ hS hp hq γ x.1 x.2, by
      exact (Ψ.continuous.comp (by fun_prop : Continuous fun x : I × I =>
        (x.1, (γ x.2 : Y)))).subtype_mk _⟩, fun t => Subtype.ext (h₀ _), fun _ => rfl⟩,
    fun τ t ht => by
      rcases ht with rfl | rfl
      · exact (pushPath Ψ hS hp hq γ τ).source.trans γ.source.symm
      · exact (pushPath Ψ hS hp hq γ τ).target.trans γ.target.symm⟩⟩

end Path

namespace RibbonGraph.Insertion

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

/-- The square of a coupon in its box. -/
def square : Set (ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}

theorem square_subset_box : square ⊆ box := fun p hp => ⟨hp.1, hp.2.1, by rw [hp.2.2]; norm_num⟩

/-- The pieces are attached in the middles of the bases. -/
theorem portPlace_new (top : Bool) (i : Fin (Γ'.legs (J.coupon none) top).length) :
    portPlace (Γ'.legs (J.coupon none) top).length i (1 / 2) = 1 / 2 := by
  have hl : (Γ'.legs (J.coupon none) top).length = 1 := by
    cases top
    exacts [by rw [J.legs_false]; rfl, by rw [J.legs_true]; rfl]
  have hi : (i : ℕ) = 0 := by have := i.2; omega
  rw [hi, hl, portPlace]
  norm_num

/-- The middle line of the new coupon is on the old graph. -/
theorem middle_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ'.coupon (J.coupon none) (1 / 2, t, 0) ∈ Γ.support := by
  obtain ⟨t', ht', h⟩ := J.inserted t ht 0 (by norm_num)
  exact h ▸ .inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨rfl, ht', rfl⟩⟩)

/-- The new graph has no other points than the old one and the new coupon. -/
theorem support_subset_union :
    Γ'.support ⊆ Γ.support ∪ Γ'.coupon (J.coupon none) '' square := by
  rintro w (h | h) <;> obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 h
  · obtain ⟨_ | c, rfl⟩ := J.coupon.surjective e
    · exact .inr (mem_image_of_mem _ hp)
    · exact .inl (.inl (mem_iUnion.2 ⟨c, p, hp, (J.coupon_eq c (square_subset_box hp)).symm⟩))
  · obtain ⟨s, t, z⟩ := p
    obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    obtain ⟨t', ht', h⟩ := J.exists_arc_mid e ht (z := 0) (by norm_num)
    exact .inl (h ▸ .inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨rfl, ht', rfl⟩⟩))

/-- The new coupon meets the old graph in its middle line only. -/
theorem fst_eq_half {q : ℝ × ℝ × ℝ} (hq : q ∈ square)
    (h : Γ'.coupon (J.coupon none) q ∈ Γ.support) : q.1 = 1 / 2 := by
  have hqb := square_subset_box hq
  rcases h with h | h <;> obtain ⟨e, h⟩ := mem_iUnion.1 h
  · obtain ⟨p, hp, h⟩ := h
    rw [← J.coupon_eq e (square_subset_box hp)] at h
    exact ((Γ'.coupon_disjoint _ _ (J.coupon.injective.ne (Option.some_ne_none e))).ne_of_mem
      (mem_image_of_mem _ (square_subset_box hp)) (mem_image_of_mem _ hqb) h).elim
  · rcases J.arc_subset e h with h | ⟨p, hp, h⟩
    · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := mem_iUnion.1 h
      have hb : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
      obtain ⟨a, top, hm, ha⟩ := Γ'.arc_coupon r _ _ hb q hqb h
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      have h' := Γ'.arc_level _ top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
      rw [hi, ← ha] at h'
      rw [Γ'.injOn_thick (.inr _) hqb (joint_mem i _ top (by norm_num) (by norm_num))
        (h.symm.trans h'), joint]
      split_ifs
      · exact (congrArg (portPlace _ _) (by norm_num)).trans (J.portPlace_new top i)
      · exact J.portPlace_new top i
    · rw [Γ'.injOn_thick (.inr _) hqb (square_subset_box ⟨by rw [hp.1]; norm_num, hp.2⟩) h.symm]
      exact hp.1

include J

/-- **The push.**  The new coupon can be pushed away from a compact set off the old graph, by a
homotopy of the manifold that keeps both complements and fixes a closed set off the new graph. -/
theorem exists_push {L B : Set W.W} (hL : IsClosed L) (hL' : L ⊆ Γ.supportᶜ) (hB : IsClosed B)
    (hB' : B ⊆ Γ'.supportᶜ) : ∃ Ψ : C(I × W.W, W.W), (∀ w, Ψ (0, w) = w) ∧
      (∀ τ, ∀ w ∈ B, Ψ (τ, w) = w) ∧ (∀ τ, ∀ w ∉ Γ.support, Ψ (τ, w) ∉ Γ.support) ∧
      (∀ τ, ∀ w ∉ Γ'.support, Ψ (τ, w) ∉ Γ'.support) ∧ ∀ w ∈ L, Ψ (1, w) ∉ Γ'.support := by
  let c := J.coupon none
  obtain ⟨C⟩ := nonempty_thickChart (Γ'.isThick_coupon c)
  have hw : C.dom ∩ within ∅ = C.dom := by simp [within]
  have hf : ContinuousOn (Γ'.coupon c) C.dom := hw ▸ C.continuousOn
  have hinj : InjOn (Γ'.coupon c) C.dom := fun p hp q hq h => by
    rw [← C.inv_apply p (hw.symm ▸ hp), h, C.inv_apply q (hw.symm ▸ hq)]
  have hQ : IsCompact square := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hQd : square ⊆ C.dom := square_subset_box.trans C.box_subset
  have hQs : ∀ q ∈ square, Γ'.coupon c q ∈ Γ'.support := fun q hq =>
    .inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
  -- a neighbourhood of the square
  obtain ⟨ε, hε, H⟩ := (Metric.hasBasis_nhdsSet_thickening hQ).eventually_iff.1
    (eventually_nhdsSet_iff_forall.2 fun p hp => ((C.isOpen_dom.eventually_mem (hQd hp)).and
      (Γ'.eventually_mem_shadow c (square_subset_box hp))).and
        ((hf.continuousAt (C.isOpen_dom.mem_nhds (hQd hp))).eventually
          (hB.isOpen_compl.eventually_mem fun h => hB' h (hQs p hp))))
  obtain ⟨d, hd, hdε⟩ := exists_between hε
  obtain ⟨e, he'⟩ : ∃ e, e = 1 / 2 + d := ⟨_, rfl⟩
  have he : 0 < e := by linarith
  let K : Set (ℝ × ℝ × ℝ) := Metric.closedBall (1 / 2) e ×ˢ Metric.closedBall (1 / 2) e ×ˢ
    Metric.closedBall 0 d
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKt : ∀ p ∈ K, p ∈ Metric.thickening ε square := by
    rintro ⟨s, t, z⟩ ⟨hs, ht, hz⟩
    have h : ∀ {s : ℝ}, s ∈ Metric.closedBall (1 / 2) e →
        |s - projIcc (0 : ℝ) 1 zero_le_one s| < ε := fun {s} hs => by
      rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le] at hs
      rcases le_total s 0 with h | h
      · rw [projIcc_of_le_left _ h, abs_lt]
        constructor <;> linarith [hs.1]
      rcases le_total 1 s with h' | h'
      · rw [projIcc_of_right_le _ h', abs_lt]
        constructor <;> linarith [hs.2]
      · rw [projIcc_of_mem _ ⟨h, h'⟩]
        simpa using hε
    refine Metric.mem_thickening_iff.2 ⟨(projIcc (0 : ℝ) 1 zero_le_one s,
      projIcc (0 : ℝ) 1 zero_le_one t, 0), ⟨Subtype.coe_prop _, Subtype.coe_prop _, rfl⟩, ?_⟩
    rw [mem_closedBall_iff_norm, Real.norm_eq_abs, sub_zero] at hz
    rw [Prod.dist_eq, Prod.dist_eq]
    simpa [Real.dist_eq] using ⟨h hs, h ht, hz.trans_lt hdε⟩
  have hKd : K ⊆ C.dom := fun p hp => (H (hKt p hp)).1.1
  -- the points of the compact set on the square keep away from the middle line
  have hL₁ : IsCompact (square ∩ Γ'.coupon c ⁻¹' L) :=
    hQ.of_isClosed_subset ((hf.mono hQd).preimage_isClosed_of_isClosed hQ.isClosed hL)
      inter_subset_left
  obtain ⟨δ, hδ, hδL⟩ := hL₁.exists_forall_le' (f := fun p => |p.1 - 1 / 2|) (a := 0) (by fun_prop)
    (by
      rintro ⟨s, t, z⟩ ⟨⟨-, ht, rfl : z = 0⟩, hq⟩
      refine abs_pos.2 fun h => hL' hq ?_
      obtain rfl : s = 1 / 2 := by linarith
      exact J.middle_mem ht)
  let k : ℝ := max 1 (e / δ)
  have hk : 1 ≤ k := le_max_left _ _
  let χ : ℝ × ℝ × ℝ → ℝ := fun p => max 0 (1 - (|p.2.2| + max 0 (|p.2.1 - 1 / 2| - 1 / 2)) / d)
  let θ : I × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun x =>
    (x.2.1 + x.1 * χ x.2 * spread e k (x.2.1 - 1 / 2), x.2.2)
  have hθ : Continuous θ := by
    have := continuous_spread (c := e) (k := k)
    fun_prop
  have hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1 := fun p => ⟨le_max_left _ _, max_le zero_le_one
    (sub_le_self _ (div_nonneg (add_nonneg (abs_nonneg _) (le_max_left _ _)) hd.le))⟩
  have hμ : ∀ (τ : I) p, 0 ≤ τ * χ p ∧ τ * χ p ≤ 1 := fun τ p =>
    ⟨mul_nonneg τ.2.1 (hχ p).1, mul_le_one₀ τ.2.2 (hχ p).1 (hχ p).2⟩
  have hθ₁ : ∀ τ p, (θ (τ, p)).1 - 1 / 2 =
      (p.1 - 1 / 2) + τ * χ p * spread e k (p.1 - 1 / 2) := fun τ p => by
    simp only [θ]
    ring
  have hfar : ∀ {a : ℝ}, e ≤ |a| → spread e k a = 0 := fun {a} ha => by
    rcases abs_cases a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at ha
    · exact spread_of_le he hk ha
    · rw [← neg_neg a, spread_neg he.le, spread_of_le he hk ha, neg_zero]
  have hle : ∀ τ p, |p.1 - 1 / 2| ≤ |(θ (τ, p)).1 - 1 / 2| := fun τ p => by
    rw [hθ₁]
    exact abs_le_abs_add_spread he hk (hμ τ p).1
  have hm : ∀ τ, ∀ p ∈ K, θ (τ, p) ∈ K := fun τ p hp => by
    refine ⟨?_, hp.2⟩
    rw [mem_closedBall_iff_norm, hθ₁]
    exact abs_add_spread_le he hk (hμ τ p).1 (hμ τ p).2 le_rfl (mem_closedBall_iff_norm.1 hp.1)
  have hi : ∀ τ, ∀ p ∉ K, θ (τ, p) = p := fun τ p hp => by
    suffices h : (τ : ℝ) * χ p * spread e k (p.1 - 1 / 2) = 0 from
      Prod.ext ((congrArg (p.1 + ·) h).trans (add_zero _)) rfl
    by_cases h₁ : p.1 ∈ Metric.closedBall (1 / 2) e
    · suffices h : χ p = 0 by simp [h]
      refine max_eq_left (sub_nonpos.2 ((one_le_div hd).2 ?_))
      by_cases h₂ : p.2.1 ∈ Metric.closedBall (1 / 2) e
      · have h₃ : ¬ p.2.2 ∈ Metric.closedBall 0 d := fun h₃ => hp ⟨h₁, h₂, h₃⟩
        rw [mem_closedBall_iff_norm, Real.norm_eq_abs, sub_zero, not_le] at h₃
        linarith [le_max_left 0 (|p.2.1 - 1 / 2| - 1 / 2)]
      · rw [mem_closedBall_iff_norm, Real.norm_eq_abs, not_le] at h₂
        linarith [le_max_right 0 (|p.2.1 - 1 / 2| - 1 / 2), abs_nonneg p.2.2]
    · rw [mem_closedBall_iff_norm, Real.norm_eq_abs, not_le] at h₁
      rw [hfar h₁.le, mul_zero]
  obtain ⟨Ψ, h₁, h₂⟩ := exists_transport C hK hKd hθ hm hi
  have hQK : square ⊆ K := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le]
    · constructor <;> linarith [hp.1.1, hp.1.2]
    · constructor <;> linarith [hp.2.1.1, hp.2.1.2]
    · rw [hp.2.2, sub_zero]
      constructor <;> linarith
  have hfix : ∀ τ p, (θ (τ, p)).1 = 1 / 2 → θ (τ, p) = p := fun τ p h => by
    have h₀ := hle τ p
    rw [h, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h₀
    exact Prod.ext (h.trans h₀.symm) rfl
  have hsq : ∀ τ p, θ (τ, p) ∈ square → p ∈ square := fun τ p hp => by
    refine ⟨?_, hp.2⟩
    have h := (hle τ p).trans (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ :
      |(θ (τ, p)).1 - 1 / 2| ≤ 1 / 2)
    rw [abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hnew : ∀ τ, ∀ p ∈ K, Γ'.coupon c (θ (τ, p)) ∈ Γ'.support →
      θ (τ, p) ∈ square ∨ θ (τ, p) = p := fun τ p hp h => by
    obtain ⟨h₃ | ⟨top, i, h₃, -⟩, h₄⟩ := (H (hKt _ (hm τ p hp))).1.2.2 h
    · exact .inl ⟨h₃.1, h₃.2, h₄⟩
    · exact .inr (hfix τ p (h₃.trans (J.portPlace_new top i)))
  have hold : ∀ τ, ∀ w ∉ Γ.support, Ψ (τ, w) ∉ Γ.support := fun τ w hw h => by
    by_cases hwK : w ∈ Γ'.coupon c '' K
    · obtain ⟨p, hp, rfl⟩ := hwK
      rw [h₁ τ p (hKd hp)] at h
      rcases hnew τ p hp (J.support_subset h) with h' | h'
      · exact hw (hfix τ p (J.fst_eq_half h' h) ▸ h)
      · exact hw (h' ▸ h)
    · exact hw (h₂ τ w hwK ▸ h)
  refine ⟨Ψ, fun w => ?_, fun τ w hw => h₂ τ w ?_, hold, fun τ w hw h => ?_, fun w hw h => ?_⟩
  · by_cases hwK : w ∈ Γ'.coupon c '' K
    · obtain ⟨p, hp, rfl⟩ := hwK
      rw [h₁ 0 p (hKd hp)]
      simp [θ]
    · exact h₂ 0 w hwK
  · rintro ⟨p, hp, rfl⟩
    exact (H (hKt p hp)).2 hw
  · by_cases hwK : w ∈ Γ'.coupon c '' K
    · obtain ⟨p, hp, rfl⟩ := hwK
      rw [h₁ τ p (hKd hp)] at h
      rcases hnew τ p hp h with h' | h'
      · exact hw (hQs p (hsq τ p h'))
      · exact hw (h' ▸ h)
    · exact hw (h₂ τ w hwK ▸ h)
  · have hw' := hL' hw
    obtain ⟨q, hq, hq'⟩ := (J.support_subset_union h).resolve_left (hold 1 w hw')
    by_cases hwK : w ∈ Γ'.coupon c '' K
    · obtain ⟨p, hp, rfl⟩ := hwK
      rw [h₁ 1 p (hKd hp)] at hq'
      obtain rfl := hinj (hQd hq) (hKd (hm 1 p hp)) hq'
      have hp' := hsq 1 p hq
      have h₅ := hδL p ⟨hp', hw⟩
      have h₆ : χ p = 1 := by
        have h₇ : |p.2.1 - 1 / 2| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [hp'.2.1.1], by linarith [hp'.2.1.2]⟩
        simp only [χ, show p.2.2 = 0 from hp'.2.2, max_eq_left (sub_nonpos.2 h₇)]
        norm_num
      have h₇ : e ≤ k * |p.1 - 1 / 2| := by
        refine ((div_le_iff₀ hδ).1 (le_max_right 1 (e / δ))).trans ?_
        exact mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hk)
      have h₈ := le_abs_add_spread he hk h₇
      have h₉ : |(θ (1, p)).1 - 1 / 2| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      rw [hθ₁, h₆, Icc.coe_one, one_mul] at h₉
      linarith
    · rw [h₂ 1 w hwK] at hq'
      exact hwK ⟨q, hQK hq, hq'⟩

/-- **Paths off the graph** have the same homotopy classes before and after a coupon is inserted. -/
theorem bijective_map (p q : ↥Γ'.supportᶜ) : Function.Bijective
    fun β : Path.Homotopic.Quotient p q => β.map J.incl := by
  have hB : ({(p : W.W), (q : W.W)} : Set W.W) ⊆ Γ'.supportᶜ := by
    rintro _ (rfl | rfl)
    exacts [p.2, q.2]
  constructor
  · intro β₀ β₁ h
    induction β₀ using Path.Homotopic.Quotient.ind with | mk β₀ =>
    induction β₁ using Path.Homotopic.Quotient.ind with | mk β₁ =>
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact h
    obtain ⟨Ψ, h₀, hfix, -, hnew, h₁⟩ := J.exists_push (L := range fun x => (H x : W.W))
      (isCompact_range (by fun_prop)).isClosed (by rintro _ ⟨x, rfl⟩; exact (H x).2)
      (Set.toFinite _).isClosed hB
    have hp : ∀ τ, Ψ (τ, p) = p := fun τ => hfix τ p (.inl rfl)
    have hq : ∀ τ, Ψ (τ, q) = q := fun τ => hfix τ q (.inr rfl)
    refine Path.Homotopic.Quotient.eq.2 ((homotopic_pushPath Ψ hnew hp hq h₀ β₀).trans
      (.trans ?_ (homotopic_pushPath Ψ hnew hp hq h₀ β₁).symm))
    refine ⟨⟨⟨⟨fun x => ⟨Ψ (1, H x), h₁ _ ⟨x, rfl⟩⟩, by fun_prop⟩, fun t => Subtype.ext ?_,
      fun t => Subtype.ext ?_⟩, fun τ t ht => Subtype.ext ?_⟩⟩
    · exact congrArg (fun w : ↥Γ.supportᶜ => Ψ (1, (w : W.W))) (H.apply_zero t)
    · exact congrArg (fun w : ↥Γ.supportᶜ => Ψ (1, (w : W.W))) (H.apply_one t)
    · exact congrArg (fun w : ↥Γ.supportᶜ => Ψ (1, (w : W.W))) (H.eq_fst τ ht)
  · intro β
    induction β using Path.Homotopic.Quotient.ind with | mk β =>
    obtain ⟨Ψ, h₀, hfix, hold, -, h₁⟩ := J.exists_push (L := range fun t => (β t : W.W))
      (isCompact_range (by fun_prop)).isClosed (by rintro _ ⟨t, rfl⟩; exact (β t).2)
      (Set.toFinite _).isClosed hB
    refine ⟨.mk ⟨⟨fun t => ⟨Ψ (1, β t), h₁ _ ⟨t, rfl⟩⟩, by fun_prop⟩,
      Subtype.ext ((congrArg (fun w : ↥Γ.supportᶜ => Ψ (1, (w : W.W))) β.source).trans
        (hfix 1 p (.inl rfl))),
      Subtype.ext ((congrArg (fun w : ↥Γ.supportᶜ => Ψ (1, (w : W.W))) β.target).trans
        (hfix 1 q (.inr rfl)))⟩, ?_⟩
    exact (Path.Homotopic.Quotient.eq.2 (homotopic_pushPath Ψ hold
      (fun τ => hfix τ p (.inl rfl)) (fun τ => hfix τ q (.inr rfl)) h₀ β)).symm

end RibbonGraph.Insertion

end FurtherTheory.GraphHQFT

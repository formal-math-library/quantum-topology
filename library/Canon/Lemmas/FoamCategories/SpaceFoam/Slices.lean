/-
The words of the slices of a foam.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Reading
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The words of the slices of a foam

The slices of a left-directed foam near a given height are read as words which are put together from
the strands near its vertices.

## Main definition

* `FoamCat.SpaceFoam.HasGerm`: the word of the slices near a point.

## Main results

* `FoamCat.SpaceFoam.IsNodeAt.hasGerm_dom`, `FoamCat.SpaceFoam.IsNodeAt.hasGerm_cod`: the strands
  below and above a node.
* `FoamCat.SpaceFoam.eventually_isSlice`: the slices near a given height.
* `FoamCat.SpaceFoam.IsSlice.unique`: a slice has one word.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {I J : Set ℝ} {a b s t σ : ℝ} {k : ℕ}
  {w w' : List ℕ} {f : ℂ → ℝ}

/-- Slices side by side. -/
theorem IsSlice.union (h : F.IsSlice I t w) (h' : F.IsSlice J t w') (hI : ∀ x ∈ I, x ≤ b)
    (hJ : ∀ x ∈ J, b ≤ x) (hb : ∀ k, F.gap k ⟨b, t⟩ ≠ 0) : F.IsSlice (I ∪ J) t (w ++ w') := by
  rw [isSlice_iff] at h h' ⊢
  obtain ⟨⟨L, rfl, h₁, h₂⟩, h₃, h₄⟩ := h
  obtain ⟨⟨L', rfl, h₁', h₂'⟩, h₃', h₄'⟩ := h'
  refine ⟨⟨L ++ L', by simp, ?_, fun x k => ?_⟩, fun x hx k hk => ?_, fun i hi hi' => ?_⟩
  · rw [List.map_append, List.pairwise_append]
    refine ⟨h₁, h₁', fun x hx y hy => ?_⟩
    obtain ⟨⟨x, k⟩, hxk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨⟨y, l⟩, hyl, rfl⟩ := List.mem_map.1 hy
    rw [← h₂] at hxk
    rw [← h₂'] at hyl
    refine lt_of_lt_of_le ((hI x hxk.1).lt_of_ne ?_) (hJ y hyl.1)
    rintro rfl
    exact hb k hxk.2
  · rw [List.mem_append, ← h₂, ← h₂', mem_union, or_and_right]
  · exact hx.elim (fun hx => h₃ x hx k hk) fun hx => h₃' x hx k hk
  · exact hi'.elim (h₄ i hi) (h₄' i hi)

/-- A slice without vertices. -/
theorem isSlice_nil (h : ∀ x ∈ I, ∀ k, F.gap k ⟨x, t⟩ ≠ 0)
    (hd : ∀ i, (F.dot i).im = t → (F.dot i).re ∉ I) : F.IsSlice I t [] :=
  isSlice_iff.2 ⟨⟨[], rfl, .nil, fun x k => by simpa using fun hx => h x hx k⟩,
    fun x hx k hk => (h x hx k hk).elim, hd⟩

theorem strictMonoOn_re (hf : ContDiff ℝ ∞ f) (h : ∀ x ∈ Ioo a b, 0 < σ * dx f ⟨x, t⟩) :
    StrictMonoOn (fun x : ℝ => σ * f ⟨x, t⟩) (Icc a b) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => σ * f ⟨x, t⟩) (σ * dx f ⟨x, t⟩) x := fun x =>
    (hasDerivAt_dx (z := ⟨x, t⟩) (hf.differentiable (by simp) _)).const_mul σ
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  exact h x (by rwa [interior_Icc] at hx)

theorem strictMonoOn_im {x : ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ t ∈ Ioo a b, 0 < σ * dt f ⟨x, t⟩) :
    StrictMonoOn (fun t : ℝ => σ * f ⟨x, t⟩) (Icc a b) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => σ * f ⟨x, t⟩) (σ * dt f ⟨x, t⟩) t := fun t =>
    (hasDerivAt_dt (z := ⟨x, t⟩) (hf.differentiable (by simp) _)).const_mul σ
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  exact h x (by rwa [interior_Icc] at hx)

/-- A slice with one vertex. -/
theorem isSlice_singleton (hF : ContDiff ℝ ∞ (F.gap k)) (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, 0 < σ * dx (F.gap k) ⟨x, t⟩) (ha : σ * F.gap k ⟨a, t⟩ < 0)
    (hb : 0 < σ * F.gap k ⟨b, t⟩) (hk : ∀ l ≠ k, ∀ x ∈ Icc a b, F.gap l ⟨x, t⟩ ≠ 0)
    (hd : ∀ i, (F.dot i).im = t → (F.dot i).re ∉ Icc a b) : F.IsSlice (Icc a b) t [k] := by
  have hm := strictMonoOn_re hF h
  have hc : ContinuousOn (fun x : ℝ => σ * F.gap k ⟨x, t⟩) (Icc a b) := fun x _ =>
    ((hasDerivAt_dx (z := ⟨x, t⟩) (hF.differentiable (by simp) _)).const_mul
      σ).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, h₀ : σ * F.gap k ⟨ξ, t⟩ = 0⟩ := intermediate_value_Ioo hab hc ⟨ha, hb⟩
  have hσ : σ ≠ 0 := by
    rintro rfl
    simp at ha
  have hz : ∀ x ∈ Icc a b, F.gap k ⟨x, t⟩ = 0 ↔ x = ξ := fun x hx => by
    rw [← hm.injOn.eq_iff hx (Ioo_subset_Icc_self hξ)]
    simp [hσ, h₀]
  refine isSlice_iff.2 ⟨⟨[(ξ, k)], rfl, by simp, fun x l => ?_⟩, fun x hx l hl => ?_, hd⟩
  · rw [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hl⟩
      obtain rfl : l = k := by_contra fun h => hk l h x hx hl
      exact ⟨(hz x hx).1 hl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Ioo_subset_Icc_self hξ, (hz x (Ioo_subset_Icc_self hξ)).2 rfl⟩
  · obtain rfl : l = k := by_contra fun h => hk l h x hx hl
    obtain rfl := (hz x hx).1 hl
    exact fun h' => by simpa [h'] using h x hξ

/-- A neighbourhood of a point contains boxes about the point. -/
theorem eventually_box {P : ℂ → Prop} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, P w) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝 z.im, ∀ x ∈ Icc (z.re - δ) (z.re + δ), ∀ s' ∈ uIcc z.im s,
      P ⟨x, s'⟩ := by
  have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (z.re, z.im), P ⟨p.1, p.2⟩ :=
    (Complex.equivRealProdCLM.symm.continuous.tendsto' (z.re, z.im) z rfl).eventually h
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h₁
  obtain ⟨p, hp, q, hq, h₁⟩ := h₁
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.1 hp
  obtain ⟨ε', hε', hq⟩ := Metric.eventually_nhds_iff.1 hq
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  filter_upwards [Metric.ball_mem_nhds _ hε'] with s hs x hx s' hs'
  refine h₁ (hp ?_) (hq ?_)
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hδ.2]
  · refine lt_of_le_of_lt ?_ (Metric.mem_ball.1 hs)
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc hs'

/-- Near the point `x` the slices at the heights of the filter `l` are read as the word `w`. -/
def HasGerm (F : SpaceFoam ι) (l : Filter ℝ) (x : ℝ) (w : List ℕ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ s in l, F.IsSlice (Icc (x - δ) (x + δ)) s w

/-- The gaps which do not vanish at a point keep their signs near this point. -/
theorem IsLeftDirected.eventually_pos {N : ℕ} (hF : F.IsLeftDirected κ N) {z : ℂ} {S : Set ℕ}
    (h : ∀ k ∉ S, F.gap k z ≠ 0) : ∀ᶠ w in 𝓝 z, ∀ k ∉ S, 0 < F.gap k z * F.gap k w := by
  have h₁ : ∀ᶠ w in 𝓝 z, ∀ k ∈ Finset.range N, k ∉ S → 0 < F.gap k z * F.gap k w := by
    refine (Finset.eventually_all _).2 fun k _ => ?_
    by_cases hk : k ∈ S
    · simp [hk]
    · filter_upwards [(continuous_const.mul
        (hF.smooth k).continuous).continuousAt.eventually_const_lt (mul_self_pos.2 (h k hk))]
        with w hw _ using hw
  filter_upwards [h₁] with w hw k hk
  by_cases hN : N ≤ k
  · simp [hF.outer k (.inr hN)]
  · exact hw k (Finset.mem_range.2 (not_le.1 hN)) hk

/-- The other gaps do not vanish near a point. -/
theorem IsLeftDirected.eventually_ne {N : ℕ} (hF : F.IsLeftDirected κ N) {z : ℂ} {S : Set ℕ}
    (h : ∀ k ∉ S, F.gap k z ≠ 0) : ∀ᶠ w in 𝓝 z, ∀ k ∉ S, F.gap k w ≠ 0 :=
  (hF.eventually_pos h).mono fun _ hw k hk => right_ne_zero_of_mul (hw k hk).ne'

/-- The dots are isolated. -/
theorem eventually_dot [Finite ι] (F : SpaceFoam ι) (z : ℂ) :
    ∀ᶠ w in 𝓝 z, ∀ i, F.dot i = w → w = z := by
  refine Filter.eventually_all.2 fun i => ?_
  by_cases h : F.dot i = z
  · filter_upwards with w hw
    rw [← hw, h]
  · filter_upwards [isOpen_ne.mem_nhds (Ne.symm h)] with w hw hw'
    exact (hw hw'.symm).elim

theorem continuous_slice (hf : Continuous f) (x : ℝ) : Continuous fun s : ℝ => f ⟨x, s⟩ :=
  hf.comp (Complex.equivRealProdCLM.symm.continuous.comp (.prodMk continuous_const continuous_id))

/-- Foams which depend on a parameter have one vertex near a seam which is not horizontal. -/
theorem eventually_isSlice_singleton {Q : Type*} {l : Filter Q} {H : Q → SpaceFoam ι} {τ : Q → ℝ}
    {x m : ℝ} (hm : 0 < m) (hH : ∀ q, ContDiff ℝ ∞ ((H q).gap k))
    (h₀ : Tendsto (fun q => (H q).gap k ⟨x, τ q⟩) l (𝓝 0))
    (h₁ : ∀ᶠ p in l ×ˢ 𝓝 x, m < σ * dx ((H p.1).gap k) ⟨p.2, τ p.1⟩ ∧
      (∀ j ≠ k, (H p.1).gap j ⟨p.2, τ p.1⟩ ≠ 0) ∧ ∀ i, (H p.1).dot i ≠ ⟨p.2, τ p.1⟩) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ q in l, (H q).IsSlice (Icc (x - δ) (x + δ)) (τ q) [k] := by
  obtain ⟨p, hp, r, hr, h₁⟩ := Filter.eventually_prod_iff.1 h₁
  replace h₀ := h₀.const_mul σ
  rw [mul_zero] at h₀
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_closedBall_subset hr)]
    with δ hδ hr
  rw [mem_Ioi] at hδ
  rw [Real.closedBall_eq_Icc] at hr
  filter_upwards [hp, h₀.eventually (Ioo_mem_nhds (neg_lt_zero.2 (mul_pos hm hδ)) (mul_pos hm hδ))]
    with q hq h₀
  have h₂ := fun y hy => h₁ hq (hr (a := y) hy)
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => σ * (H q).gap k ⟨y, τ q⟩)
      (σ * dx ((H q).gap k) ⟨y, τ q⟩) y := fun y =>
    (hasDerivAt_dx (z := ⟨y, τ q⟩) ((hH q).differentiable (by simp) _)).const_mul σ
  have h₃ := (convex_Icc (x - δ) (x + δ)).mul_sub_lt_image_sub_of_lt_deriv
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (C := m) fun y hy => by
      rw [(hd y).deriv]
      exact (h₂ y (interior_subset hy)).1
  have hx : x ∈ Icc (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have h₄ := h₃ (x - δ) (left_mem_Icc.2 (by linarith)) x hx (by linarith)
  have h₅ := h₃ x hx (x + δ) (right_mem_Icc.2 (by linarith)) (by linarith)
  rw [sub_sub_cancel] at h₄
  rw [add_sub_cancel_left] at h₅
  exact isSlice_singleton (hH q) (by linarith)
    (fun y hy => hm.trans (h₂ y (Ioo_subset_Icc_self hy)).1) (by linarith [h₀.2])
    (by linarith [h₀.1]) (fun j hj y hy => (h₂ y hy).2.1 j hj) fun i hi hy =>
      (h₂ _ hy).2.2 i (Complex.ext rfl hi)

/-- Near a point of the plane where a seam is not horizontal there is only this seam. -/
theorem hasGerm_vertex [Finite ι] {N : ℕ} (hF : F.IsLeftDirected κ N) {z : ℂ} (h : F.gap k z = 0)
    (h' : dx (F.gap k) z ≠ 0) (hk : ∀ l ≠ k, F.gap l z ≠ 0) (hd : ∀ i, F.dot i ≠ z) :
    F.HasGerm (𝓝 z.im) z.re [k] := by
  have hf := hF.smooth k
  have h₁ := (continuous_const (y := dx (F.gap k) z).mul
    (contDiff_dx hf).continuous).continuousAt.eventually_const_lt (half_lt_self (mul_self_pos.2 h'))
  refine eventually_isSlice_singleton (H := fun _ => F) (τ := id) (σ := dx (F.gap k) z)
    (half_pos (mul_self_pos.2 h')) (fun _ => hf)
    ((continuous_slice hf.continuous _).tendsto' _ _ h) ?_
  filter_upwards [(tendsto_snd.prodMk_nhds tendsto_fst).eventually
    (Complex.equivRealProdCLM.symm.continuous.tendsto' (z.re, z.im) z rfl |>.eventually
      ((h₁.and (hF.eventually_ne (S := {k}) (by simpa using hk))).and (F.eventually_dot z)))]
    with p hp
  exact ⟨hp.1.1, hp.1.2, fun i hi => hd i (hi.trans (hp.2 i hi))⟩

/-- Where all sheets are apart or lie on each other, there is no vertex. -/
theorem hasGerm_nil [Finite ι] {N : ℕ} (hF : F.IsLeftDirected κ N) {z : ℂ}
    (h : ∀ k, F.gap k z ≠ 0) : F.HasGerm (𝓝[≠] z.im) z.re [] := by
  filter_upwards [eventually_box ((hF.eventually_ne (S := ∅) (by simpa using h)).and
    (F.eventually_dot z))] with δ hδ
  filter_upwards [nhdsWithin_le_nhds hδ, self_mem_nhdsWithin] with s hs hs'
  refine isSlice_nil (fun x hx k => (hs x hx s right_mem_uIcc).1 k (notMem_empty _))
    fun i hi hx => ?_
  have := (hs _ hx s right_mem_uIcc).2 i (Complex.ext rfl hi)
  exact hs' (congrArg Complex.im this)

/-- A function has one sign on a line about a nondegenerate critical point where it vanishes. -/
theorem pos_of_fold (hf : ContDiff ℝ ∞ f) {z : ℂ} {δ : ℝ}
    (h : ∀ x ∈ Icc (z.re - δ) (z.re + δ), 0 < σ * dx (dx f) ⟨x, z.im⟩) (h₀ : f z = 0)
    (h₁ : dx f z = 0) {x : ℝ} (hx : x ∈ Icc (z.re - δ) (z.re + δ)) (hxz : x ≠ z.re) :
    0 < σ * f ⟨x, z.im⟩ := by
  have hδ : 0 ≤ δ := by linarith [hx.1, hx.2]
  have hz : z.re ∈ Icc (z.re - δ) (z.re + δ) := ⟨by linarith, by linarith⟩
  have hm := strictMonoOn_re (t := z.im) (contDiff_dx hf) fun x hx => h x (Ioo_subset_Icc_self hx)
  rcases hxz.lt_or_gt with hlt | hgt
  · have := strictMonoOn_re (a := x) (b := z.re) (t := z.im) (σ := -σ) hf fun y hy => by
      have := hm ⟨hx.1.trans hy.1.le, hy.2.le.trans hz.2⟩ hz hy.2
      simp only [h₁, mul_zero] at this
      linarith
    have := this (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    simp only [h₀, mul_zero] at this
    linarith
  · have := strictMonoOn_re (a := z.re) (b := x) (t := z.im) (σ := σ) hf fun y hy => by
      have := hm hz ⟨hz.1.trans hy.1.le, hy.2.le.trans hx.2⟩ hy.1
      simpa only [h₁, mul_zero] using this
    have := this (left_mem_Icc.2 hgt.le) (right_mem_Icc.2 hgt.le) hgt
    simpa only [h₀, mul_zero] using this

/-- Above a minimum of a seam there are two vertices. -/
theorem hasGerm_cup [Finite ι] {N : ℕ} (hF : F.IsLeftDirected κ N) {z : ℂ}
    (h : F.IsNodeAt κ z (.cup k)) : F.HasGerm (𝓝[>] z.im) z.re [k, k] := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
  have hf := hF.smooth k
  set σ := dx (dx (F.gap k)) z with hσ
  have h₅ : ∀ᶠ w in 𝓝 z, 0 < -σ * dt (F.gap k) w :=
    (continuous_const.mul (contDiff_dt hf).continuous).continuousAt.eventually_const_lt
      (by simpa using h₂)
  have h₆ : ∀ᶠ w in 𝓝 z, 0 < σ * dx (dx (F.gap k)) w :=
    (continuous_const.mul
      (contDiff_dx (contDiff_dx hf)).continuous).continuousAt.eventually_const_lt
        (mul_self_pos.2 (left_ne_zero_of_mul h₂.ne))
  filter_upwards [eventually_box ((h₅.and h₆).and ((hF.eventually_ne (S := {k})
    (by simpa using h₃)).and (F.eventually_dot z))), self_mem_nhdsWithin] with δ hδ hδ₀
  rw [mem_Ioi] at hδ₀
  have hz : z.re ∈ Icc (z.re - δ) (z.re + δ) := ⟨by linarith, by linarith⟩
  have hl : z.re - δ ∈ Icc (z.re - δ) (z.re + δ) := left_mem_Icc.2 (by linarith)
  have hr : z.re + δ ∈ Icc (z.re - δ) (z.re + δ) := right_mem_Icc.2 (by linarith)
  have h₇ := fun x hx => (hδ.self_of_nhds x hx z.im left_mem_uIcc).1.2
  have hm := strictMonoOn_re (t := z.im) (σ := σ) (contDiff_dx hf) fun x hx =>
    h₇ x (Ioo_subset_Icc_self hx)
  have hc : ∀ {g : ℂ → ℝ} {x : ℝ}, Continuous g → ContinuousAt (fun s : ℝ => σ * g ⟨x, s⟩) z.im :=
    fun hg => (continuous_const.mul (continuous_slice hg _)).continuousAt
  have hd := (contDiff_dx hf).continuous
  have e₁ := (hc hf.continuous).eventually_const_lt
    (pos_of_fold hf h₇ h₀ h₁ hl (by linarith))
  have e₂ := (hc hf.continuous).eventually_const_lt
    (pos_of_fold hf h₇ h₀ h₁ hr (by linarith))
  have e₃ := (hc hd).eventually_lt_const (by simpa [h₁] using hm hl hz (by linarith))
  have e₄ := (hc hd).eventually_const_lt (by simpa [h₁] using hm hz hr (by linarith))
  filter_upwards [nhdsWithin_le_nhds hδ, self_mem_nhdsWithin, nhdsWithin_le_nhds e₁,
    nhdsWithin_le_nhds e₂, nhdsWithin_le_nhds e₃, nhdsWithin_le_nhds e₄] with s hs hs' e₁ e₂ e₃ e₄
  have hm := strictMonoOn_re (t := s) (σ := σ) (contDiff_dx hf) fun x hx =>
    (hs x (Ioo_subset_Icc_self hx) s right_mem_uIcc).1.2
  obtain ⟨m, hm', h₈ : σ * dx (F.gap k) ⟨m, s⟩ = 0⟩ := intermediate_value_Ioo (hl.2)
    (fun x _ => ((hasDerivAt_dx (z := ⟨x, s⟩) ((contDiff_dx hf).differentiable (by simp)
      _)).const_mul σ).continuousAt.continuousWithinAt) ⟨e₃, e₄⟩
  have hm'' := Ioo_subset_Icc_self hm'
  have l₁ : ∀ x ∈ Ioo (z.re - δ) m, 0 < -σ * dx (F.gap k) ⟨x, s⟩ := fun x hx => by
    have := hm ⟨hx.1.le, hx.2.le.trans hm''.2⟩ hm'' hx.2
    simp only [h₈] at this
    linarith
  have l₂ : ∀ x ∈ Ioo m (z.re + δ), 0 < σ * dx (F.gap k) ⟨x, s⟩ := fun x hx => by
    have := hm hm'' ⟨hm''.1.trans hx.1.le, hx.2.le⟩ hx.1
    simpa only [h₈] using this
  have h₉ : σ * F.gap k ⟨m, s⟩ < 0 := by
    have h₁₀ : σ * F.gap k ⟨z.re, s⟩ < 0 := by
      have := strictMonoOn_im (x := z.re) (a := z.im) (b := s) (σ := -σ) hf fun t ht =>
        (hs _ hz t (by rw [uIcc_of_le (le_of_lt hs')]; exact Ioo_subset_Icc_self ht)).1.1
      have := this (left_mem_Icc.2 (le_of_lt hs')) (right_mem_Icc.2 (le_of_lt hs')) hs'
      simp only [h₀, mul_zero] at this
      linarith
    refine lt_of_le_of_lt ?_ h₁₀
    rcases le_total m z.re with hle | hle
    · exact (strictMonoOn_re hf l₂).monotoneOn ⟨le_rfl, hm''.2⟩ ⟨hle, hz.2⟩ hle
    · have := (strictMonoOn_re hf l₁).monotoneOn ⟨hz.1, hle⟩ ⟨hm''.1, le_rfl⟩ hle
      linarith
  have hk : ∀ l ≠ k, ∀ x ∈ Icc (z.re - δ) (z.re + δ), F.gap l ⟨x, s⟩ ≠ 0 := fun l hl x hx =>
    (hs x hx s right_mem_uIcc).2.1 l hl
  have hdot : ∀ i, (F.dot i).im = s → (F.dot i).re ∉ Icc (z.re - δ) (z.re + δ) := fun i hi hx =>
    h₄ i ((hs _ hx s right_mem_uIcc).2.2 i (Complex.ext rfl hi) ▸ Complex.ext rfl hi)
  rw [← Icc_union_Icc_eq_Icc hm''.1 hm''.2]
  refine IsSlice.union (w := [k]) (w' := [k]) (b := m)
    (isSlice_singleton hf hm''.1 l₁ (by linarith) (by linarith)
      (fun l hl x hx => hk l hl x ⟨hx.1, hx.2.trans hm''.2⟩)
      fun i hi hx => hdot i hi ⟨hx.1, hx.2.trans hm''.2⟩)
    (isSlice_singleton hf hm''.2 l₂ h₉ e₂ (fun l hl x hx => hk l hl x ⟨hm''.1.trans hx.1, hx.2⟩)
      fun i hi hx => hdot i hi ⟨hm''.1.trans hx.1, hx.2⟩) (fun x hx => hx.2) (fun x hx => hx.1)
    fun l => ?_
  by_cases hl : l = k
  · subst hl
    exact right_ne_zero_of_mul h₉.ne
  · exact hk l hl m hm''

/-- Above a maximum of a seam there is no vertex. -/
theorem hasGerm_cap [Finite ι] {N : ℕ} (hF : F.IsLeftDirected κ N) {z : ℂ}
    (h : F.IsNodeAt κ z (.cap k)) : F.HasGerm (𝓝[>] z.im) z.re [] := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
  have hf := hF.smooth k
  set σ := dx (dx (F.gap k)) z with hσ
  have h₅ : ∀ᶠ w in 𝓝 z, 0 < σ * dt (F.gap k) w :=
    (continuous_const.mul (contDiff_dt hf).continuous).continuousAt.eventually_const_lt h₂
  have h₆ : ∀ᶠ w in 𝓝 z, 0 < σ * dx (dx (F.gap k)) w :=
    (continuous_const.mul
      (contDiff_dx (contDiff_dx hf)).continuous).continuousAt.eventually_const_lt
        (mul_self_pos.2 (left_ne_zero_of_mul h₂.ne'))
  filter_upwards [eventually_box ((h₅.and h₆).and ((hF.eventually_ne (S := {k})
    (by simpa using h₃)).and (F.eventually_dot z))), self_mem_nhdsWithin] with δ hδ hδ₀
  have h₇ : ∀ x ∈ Icc (z.re - δ) (z.re + δ), 0 ≤ σ * F.gap k ⟨x, z.im⟩ := fun x hx => by
    by_cases hxz : x = z.re
    · rw [hxz, h₀, mul_zero]
    · exact (pos_of_fold hf (fun x hx => (hδ.self_of_nhds x hx z.im left_mem_uIcc).1.2) h₀ h₁ hx
        hxz).le
  filter_upwards [nhdsWithin_le_nhds hδ, self_mem_nhdsWithin] with s hs hs'
  refine isSlice_nil (fun x hx l => ?_) fun i hi hx => ?_
  · by_cases hl : l = k
    · subst hl
      have := strictMonoOn_im (x := x) (a := z.im) (b := s) (σ := σ) hf fun t ht =>
        (hs x hx t (by rw [uIcc_of_le (le_of_lt hs')]; exact Ioo_subset_Icc_self ht)).1.1
      have := this (left_mem_Icc.2 (le_of_lt hs')) (right_mem_Icc.2 (le_of_lt hs')) hs'
      exact right_ne_zero_of_mul ((h₇ x hx).trans_lt this).ne'
    · exact (hs x hx s right_mem_uIcc).2.1 l hl
  · exact h₄ i ((hs _ hx s right_mem_uIcc).2.2 i (Complex.ext rfl hi) ▸ Complex.ext rfl hi)

/-- The sign of a function on a line through a point where it vanishes. -/
theorem eventually_pos_line (hf : Differentiable ℝ f) {z : ℂ} {c : ℝ} (h₀ : f z = 0)
    (h : 0 < σ * (dt f z - c * dx f z)) :
    ∀ᶠ s in 𝓝[>] z.im, 0 < σ * f ⟨z.re - c * (s - z.im), s⟩ := by
  have h₁ : HasDerivAt (fun s : ℝ => (⟨z.re - c * (s - z.im), s⟩ : ℂ)) (Complex.I - c) z.im := by
    have h2 := (((Complex.ofRealCLM.hasDerivAt (x := z.im)).sub_const (z.im : ℂ)).mul_const
      (Complex.I - c)).const_add z
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    apply Complex.ext
    · simp
      ring
    · simp
  have h₂ : HasDerivAt (fun s : ℝ => σ * f ⟨z.re - c * (s - z.im), s⟩)
      (σ * (dt f z - c * dx f z)) z.im := by
    have h3 := (hf ⟨z.re - c * (z.im - z.im), z.im⟩).hasFDerivAt.comp_hasDerivAt z.im
      (f := fun s : ℝ => (⟨z.re - c * (s - z.im), s⟩ : ℂ)) h₁
    refine (h3.const_mul σ).congr_deriv ?_
    have : (⟨z.re - c * (z.im - z.im), z.im⟩ : ℂ) = z := by simp
    have hc : (c : ℂ) = c • (1 : ℂ) := by simp
    rw [this, map_sub, hc, map_smul]
    rfl
  have h₃ := eventually_nhdsWithin_sign_eq_of_deriv_pos (by rwa [h₂.deriv]) (by simp [h₀])
  filter_upwards [nhdsWithin_le_nhds h₃, self_mem_nhdsWithin] with s hs hs'
  rw [sign_pos (sub_pos.2 hs')] at hs
  exact sign_eq_one_iff.1 hs

/-- Above a crossing the two vertices have changed places. -/
theorem hasGerm_cross [Finite ι] {N l : ℕ} (hF : F.IsLeftDirected κ N) {z : ℂ}
    (h : F.IsNodeAt κ z (.cross k l)) : F.HasGerm (𝓝[>] z.im) z.re [l, k] := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hf := hF.smooth k
  have hg := hF.smooth l
  set σ := dx (F.gap k) z with hσ
  set τ := dx (F.gap l) z with hτ
  obtain ⟨c, hc, hc'⟩ := exists_between h₄
  have h₇ : ∀ᶠ w in 𝓝 z, 0 < σ * dx (F.gap k) w :=
    (continuous_const.mul (contDiff_dx hf).continuous).continuousAt.eventually_const_lt
      (mul_self_pos.2 h₂)
  have h₈ : ∀ᶠ w in 𝓝 z, 0 < τ * dx (F.gap l) w :=
    (continuous_const.mul (contDiff_dx hg).continuous).continuousAt.eventually_const_lt
      (mul_self_pos.2 h₃)
  have hkl : k ≠ l := by
    rintro rfl
    exact h₄.false
  -- the line between the two seams
  have h₉ := eventually_pos_line (σ := -σ) (c := c) (hf.differentiable (by simp)) h₀ (by
    have : -σ * (dt (F.gap k) z - c * σ) = (c - dt (F.gap k) z / σ) * (σ * σ) := by
      field_simp
      ring
    rw [← hσ, this]
    exact mul_pos (sub_pos.2 hc) (mul_self_pos.2 h₂))
  have h₁₀ := eventually_pos_line (σ := τ) (c := c) (hg.differentiable (by simp)) h₁ (by
    have : τ * (dt (F.gap l) z - c * τ) = (dt (F.gap l) z / τ - c) * (τ * τ) := by
      field_simp
    rw [← hτ, this]
    exact mul_pos (sub_pos.2 hc') (mul_self_pos.2 h₃))
  filter_upwards [eventually_box ((h₇.and h₈).and ((hF.eventually_ne (S := {k, l})
    (by simpa using h₅)).and (F.eventually_dot z))), self_mem_nhdsWithin] with δ hδ hδ₀
  rw [mem_Ioi] at hδ₀
  have hz : z.re ∈ Icc (z.re - δ) (z.re + δ) := ⟨by linarith, by linarith⟩
  have hl : z.re - δ ∈ Icc (z.re - δ) (z.re + δ) := left_mem_Icc.2 (by linarith)
  have hr : z.re + δ ∈ Icc (z.re - δ) (z.re + δ) := right_mem_Icc.2 (by linarith)
  have hm := strictMonoOn_re (t := z.im) (σ := σ) hf fun x hx =>
    (hδ.self_of_nhds x (Ioo_subset_Icc_self hx) z.im left_mem_uIcc).1.1
  have hn := strictMonoOn_re (t := z.im) (σ := τ) hg fun x hx =>
    (hδ.self_of_nhds x (Ioo_subset_Icc_self hx) z.im left_mem_uIcc).1.2
  have e₁ := (continuous_const.mul (continuous_slice hf.continuous
    _)).continuousAt.eventually_const_lt (by simpa [h₀] using hm hz hr (by linarith))
  have e₂ := (continuous_const.mul (continuous_slice hg.continuous
    _)).continuousAt.eventually_lt_const (by simpa [h₁] using hn hl hz (by linarith))
  have e₃ : ∀ᶠ s in 𝓝 z.im, z.re - c * (s - z.im) ∈ Icc (z.re - δ) (z.re + δ) :=
    (by fun_prop : Continuous fun s => z.re - c * (s - z.im)).continuousAt.eventually_mem
      (Icc_mem_nhds (by simp [hδ₀]) (by simp [hδ₀]))
  filter_upwards [nhdsWithin_le_nhds hδ, h₉, h₁₀, nhdsWithin_le_nhds e₁, nhdsWithin_le_nhds e₂,
    nhdsWithin_le_nhds e₃] with s hs h₉ h₁₀ e₁ e₂ e₃
  set m := z.re - c * (s - z.im)
  have hm := strictMonoOn_re (t := s) (σ := σ) hf fun x hx =>
    (hs x (Ioo_subset_Icc_self hx) s right_mem_uIcc).1.1
  have hn := strictMonoOn_re (t := s) (σ := τ) hg fun x hx =>
    (hs x (Ioo_subset_Icc_self hx) s right_mem_uIcc).1.2
  have hk : ∀ j, j ≠ k → j ≠ l → ∀ x ∈ Icc (z.re - δ) (z.re + δ), F.gap j ⟨x, s⟩ ≠ 0 :=
    fun j hj hj' x hx => (hs x hx s right_mem_uIcc).2.1 j (by simp [hj, hj'])
  have hdot : ∀ i, (F.dot i).im = s → (F.dot i).re ∉ Icc (z.re - δ) (z.re + δ) := fun i hi hx =>
    h₆ i ((hs _ hx s right_mem_uIcc).2.2 i (Complex.ext rfl hi) ▸ Complex.ext rfl hi)
  have h₁₁ : ∀ x ∈ Icc (z.re - δ) m, F.gap k ⟨x, s⟩ ≠ 0 := fun x hx => by
    have := hm.monotoneOn ⟨hx.1, hx.2.trans e₃.2⟩ e₃ hx.2
    exact right_ne_zero_of_mul (this.trans_lt (by linarith)).ne
  have h₁₂ : ∀ x ∈ Icc m (z.re + δ), F.gap l ⟨x, s⟩ ≠ 0 := fun x hx => by
    have := hn.monotoneOn e₃ ⟨e₃.1.trans hx.1, hx.2⟩ hx.1
    exact right_ne_zero_of_mul (h₁₀.trans_le this).ne'
  rw [← Icc_union_Icc_eq_Icc e₃.1 e₃.2]
  refine IsSlice.union (w := [l]) (w' := [k]) (b := m)
    (isSlice_singleton (σ := τ) hg e₃.1 (fun x hx => (hs x ⟨hx.1.le, hx.2.le.trans e₃.2⟩ s
      right_mem_uIcc).1.2) e₂ h₁₀ (fun j hj x hx => ?_)
      fun i hi hx => hdot i hi ⟨hx.1, hx.2.trans e₃.2⟩)
    (isSlice_singleton (σ := σ) hf e₃.2 (fun x hx => (hs x ⟨e₃.1.trans hx.1.le, hx.2.le⟩ s
      right_mem_uIcc).1.1) (by linarith) e₁ (fun j hj x hx => ?_)
      fun i hi hx => hdot i hi ⟨e₃.1.trans hx.1, hx.2⟩) (fun x hx => hx.2) (fun x hx => hx.1)
    fun j => ?_
  · by_cases hj' : j = k
    · exact hj' ▸ h₁₁ x hx
    · exact hk j hj' hj x ⟨hx.1, hx.2.trans e₃.2⟩
  · by_cases hj' : j = l
    · exact hj' ▸ h₁₂ x hx
    · exact hk j hj hj' x ⟨e₃.1.trans hx.1, hx.2⟩
  · by_cases hj : j = k
    · exact hj ▸ h₁₁ m ⟨e₃.1, le_rfl⟩
    · by_cases hj' : j = l
      · exact hj' ▸ h₁₂ m ⟨le_rfl, e₃.2⟩
      · exact hk j hj hj' m e₃

/-- Above a node there are the strands above it. -/
theorem IsNodeAt.hasGerm_cod [Finite ι] {N : ℕ} {g : Node} {z : ℂ} (h : F.IsNodeAt κ z g)
    (hF : F.IsLeftDirected κ N) : F.HasGerm (𝓝[>] z.im) z.re g.cod := by
  cases g with
  | cup k => exact hasGerm_cup hF h
  | cap k => exact hasGerm_cap hF h
  | cross k l => exact hasGerm_cross hF h
  | dot b a j =>
    exact (hasGerm_nil hF h.1).mono fun δ h => h.filter_mono (nhdsWithin_mono _ fun s hs => hs.ne')

theorem flip_flip (F : SpaceFoam ι) : F.flip.flip = F := by
  simp [SpaceFoam.flip]

theorem IsNodeAt.hasGerm_dom [Finite ι] {N : ℕ} {g : Node} {z : ℂ} (h : F.IsNodeAt κ z g)
    (hF : F.IsLeftDirected κ N) : F.HasGerm (𝓝[<] z.im) z.re g.dom := by
  have h₁ := IsNodeAt.hasGerm_cod (IsNodeAt.flip (z := starRingEnd ℂ z) (by simpa using h)) hF.flip
  filter_upwards [h₁] with δ hδ
  filter_upwards [tendsto_neg_nhdsLT.eventually hδ] with s hs
  simpa [flip_flip] using hs.flip

/-- The slices of foams which depend on a parameter are put together from the parts near their
vertices. -/
theorem eventually_isSlice_flatMap {Q : Type*} {l : Filter Q} {H : Q → SpaceFoam ι} {τ : Q → ℝ}
    {L : List (ℝ × List ℕ)} (hL : (L.map Prod.fst).Pairwise (· < ·))
    (hab : ∀ p ∈ L, a < p.1 ∧ p.1 < b)
    (h : ∀ p ∈ L, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ q in l,
      (H q).IsSlice (Icc (p.1 - δ) (p.1 + δ)) (τ q) p.2)
    (h₀ : ∀ c d, Icc c d ⊆ Icc a b → (∀ p ∈ L, p.1 ∉ Icc c d) →
      ∀ᶠ q in l, (H q).IsSlice (Icc c d) (τ q) []) :
    ∀ᶠ q in l, (H q).IsSlice (Icc a b) (τ q) (L.flatMap Prod.snd) := by
  have hw : ∀ {q c d x}, (H q).IsSlice (Icc c d) (τ q) [] → x ∈ Icc c d → ∀ k,
      (H q).gap k ⟨x, τ q⟩ ≠ 0 := fun hq hx k hk => by
    obtain ⟨xs, -, -, h⟩ := hq.exists_zip
    simpa using (h _ k).1 ⟨hx, hk⟩
  induction L generalizing a with
  | nil => exact h₀ a b subset_rfl (by simp)
  | cons p L ih =>
    obtain ⟨x, w⟩ := p
    rw [List.map_cons, List.pairwise_cons] at hL
    obtain ⟨hax, hxb⟩ := hab (x, w) List.mem_cons_self
    have e₀ : ∀ {y}, x < y → ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ < y := fun {y} hy => by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hy)] with δ hδ
      linarith [hδ.2]
    have e₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a < x - δ := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hax)] with δ hδ
      linarith [hδ.2]
    obtain ⟨δ, h₁, h₂, h₃, h₄, hδ⟩ := ((h (x, w) List.mem_cons_self).and (e₁.and ((e₀ hxb).and
      (((Filter.eventually_all_finite L.finite_toSet).2 fun p hp =>
        e₀ (hL.1 _ (List.mem_map_of_mem hp))).and self_mem_nhdsWithin)))).exists
    have i₁ := h₀ a (x - δ) (Icc_subset_Icc_right (by linarith)) (List.forall_mem_cons.2
      ⟨fun h => by linarith [h.2], fun p hp h => by linarith [h.2, h₄ p hp]⟩)
    have i₂ := ih (a := x + δ) hL.2 (fun p hp => ⟨h₄ p hp, (hab p (List.mem_cons_of_mem _ hp)).2⟩)
      (fun p hp => h p (List.mem_cons_of_mem _ hp)) fun c d hcd hL =>
        h₀ c d (hcd.trans (Icc_subset_Icc_left (by linarith))) (List.forall_mem_cons.2
          ⟨fun h => by linarith [(hcd h).1], hL⟩)
    have i₃ := h₀ (x + δ) (x + δ) (by simpa using ⟨by linarith, h₃.le⟩) (List.forall_mem_cons.2
      ⟨fun h => by linarith [h.1], fun p hp h => by linarith [h.2, h₄ p hp]⟩)
    filter_upwards [h₁, i₁, i₂, i₃] with q h₁ i₁ i₂ i₃
    have := (i₁.union h₁ (fun x hx => hx.2) (fun x hx => hx.1)
      (hw i₁ (right_mem_Icc.2 h₂.le))).union i₂ (b := x + δ)
        (fun y hy => hy.elim (fun hy => by linarith [hy.2]) fun hy => hy.2) (fun x hx => hx.1)
          (hw i₃ (left_mem_Icc.2 le_rfl))
    rwa [Icc_union_Icc_eq_Icc h₂.le (by linarith), Icc_union_Icc_eq_Icc (by linarith) h₃.le] at this

/-- The slices at nearby heights are put together from the germs of the vertices. -/
theorem eventually_isSlice [Finite ι] {N : ℕ} (hF : F.IsLeftDirected κ N) {l : Filter ℝ}
    (hl : l ≤ 𝓝 t) {L : List (ℝ × List ℕ)} (hL : (L.map Prod.fst).Pairwise (· < ·))
    (hab : ∀ p ∈ L, a < p.1 ∧ p.1 < b) (h : ∀ p ∈ L, F.HasGerm l p.1 p.2)
    (h₀ : ∀ x ∈ Icc a b, (∀ p ∈ L, p.1 ≠ x) →
      (∀ k, F.gap k ⟨x, t⟩ ≠ 0) ∧ ∀ i, F.dot i ≠ ⟨x, t⟩) :
    ∀ᶠ s in l, F.IsSlice (Icc a b) s (L.flatMap Prod.snd) := by
  have hc : Continuous fun p : ℝ × ℝ => (⟨p.2, p.1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (.prodMk continuous_snd continuous_fst)
  refine eventually_isSlice_flatMap (H := fun _ => F) (τ := id) hL hab h fun c d hcd hL => ?_
  have h₁ : ∀ᶠ s in 𝓝 t, ∀ x ∈ Icc c d, (∀ k, F.gap k ⟨x, s⟩ ≠ 0) ∧ ∀ i, F.dot i ≠ ⟨x, s⟩ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    obtain ⟨h₂, h₃⟩ := h₀ x (hcd hx) fun p hp h => hL p hp (h ▸ hx)
    have h₄ := (hF.eventually_ne (S := ∅) (by simpa using h₂)).and (F.eventually_dot ⟨x, t⟩)
    filter_upwards [(hc.tendsto' (t, x) ⟨x, t⟩ rfl).eventually h₄] with p hp
    exact ⟨fun k => hp.1 k (notMem_empty _), fun i hi => h₃ i (hi.trans (hp.2 i hi))⟩
  filter_upwards [hl h₁] with s hs
  exact isSlice_nil (fun x hx => (hs x hx).1) fun i hi hx => (hs _ hx).2 i (Complex.ext rfl hi)

/-- A slice has one word. -/
theorem IsSlice.unique (h : F.IsSlice I t w) (h' : F.IsSlice I t w') : w = w' := by
  rw [isSlice_iff] at h h'
  obtain ⟨⟨L, rfl, h₁, h₂⟩, -⟩ := h
  obtain ⟨⟨M, rfl, h₁', h₂'⟩, -⟩ := h'
  rw [List.pairwise_map] at h₁ h₁'
  have : Std.Irrefl fun p q : ℝ × ℕ => p.1 < q.1 := ⟨fun p => lt_irrefl _⟩
  rw [h₁.eq_of_mem_iff h₁' fun p => by rw [← h₂, ← h₂']]

end FoamCat.SpaceFoam

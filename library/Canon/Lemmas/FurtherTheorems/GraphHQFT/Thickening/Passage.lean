/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Narrowing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Seam
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Arcs that leave a piece of a manifold through coupons

A ribbon graph in a piece of a manifold is a part of a larger one.  Its arcs that end on the
boundary of the piece go on there in boxes along the middle lines of coupons.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.onward`: the coordinates of the box beyond the end of an arc.
* `FurtherTheorems.GraphHQFT.Thickening.IsPassage`: the box in which an arc goes on through a coupon.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.isSeam`: the boxes of the arcs are cut off straight.
-/

open Set Function Filter Topology RibbonGraphB
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph GGraph IsThick joint)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The coordinates, in a box that begins at its level `top` where an arc ends at its level `e`, of
the points beyond this end.  The box is a third as long as the arc. -/
def onward (top e : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if e = top then (1 - p.1, level top - 3 * (p.2.1 - level e), p.2.2)
  else (p.1, level top + 3 * (p.2.1 - level e), p.2.2)

theorem inward_onward (top e : Bool) (p : ℝ × ℝ × ℝ) :
    inward top (onward top e p).2.1 = -3 * inward e p.2.1 := by
  cases e <;> cases top <;> simp [onward, inward, level] <;> ring

theorem onward_half (top e : Bool) (u z : ℝ) :
    onward top e (1 / 2, u, z) = (1 / 2, (onward top e (mid u)).2.1, z) := by
  unfold onward mid
  split_ifs <;> norm_num

theorem contDiff_onward (top e : Bool) : ContDiff ℝ ∞ (onward top e) := by
  unfold onward
  split_ifs <;> fun_prop

theorem injective_onward (top e : Bool) : Injective (onward top e) := by
  rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
  unfold onward at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h ⊢ <;>
    exact ⟨by linarith [h.1], by linarith [h.2.1], h.2.2⟩

theorem det_fderiv_onward (top e : Bool) (p : ℝ × ℝ × ℝ) :
    (fderiv ℝ (onward top e) p).det = 3 := by
  have h₁ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h₃ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.comp p hasFDerivAt_snd
  by_cases h : e = top
  · have h' : onward top e = fun p => (1 - p.1, level top - 3 * (p.2.1 - level e), p.2.2) :=
      funext fun p => if_pos h
    rw [h', ((h₁.const_sub 1).prodMk ((((h₂.sub_const (level e)).const_mul 3).const_sub
      (level top)).prodMk h₃)).fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, spaceCoord]
  · have h' : onward top e = fun p => (p.1, level top + 3 * (p.2.1 - level e), p.2.2) :=
      funext fun p => if_neg h
    rw [h', (h₁.prodMk ((((h₂.sub_const (level e)).const_mul 3).const_add
      (level top)).prodMk h₃)).fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, spaceCoord]

theorem mem_Icc_of_inward {e : Bool} {t : ℝ} (h : inward e t ∈ Icc (0 : ℝ) 1) :
    t ∈ Icc (0 : ℝ) 1 := by
  cases e
  · exact h
  · obtain ⟨h₀, h₁⟩ := h
    simp only [inward, cond_true] at h₀ h₁
    constructor <;> linarith

theorem onward_mem_box {top e : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ FurtherTheorems.GraphHQFT.column)
    (h : inward e p.2.1 ∈ Icc (-(1 / 6)) 0) : onward top e p ∈ box := by
  have h₁ : inward top (onward top e p).2.1 ∈ Icc (0 : ℝ) 1 := by
    rw [inward_onward]
    constructor <;> linarith [h.1, h.2]
  obtain ⟨⟨h₂, h₃⟩, -, h₄⟩ := hp
  refine ⟨?_, mem_Icc_of_inward h₁, ?_⟩ <;> unfold onward <;> split_ifs
  exacts [⟨by simpa using h₃, by simpa using h₂⟩, ⟨h₂, h₃⟩, h₄, h₄]

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Γ' : RibbonGraph W} {j : V.W → W.W}

/-- **The box `D` in which an arc goes on through a coupon.**  The end `a` of an arc of a ribbon
graph in `W` is alone at the base `top` of the coupon `c`.  Near the middle line of this coupon the
box `D` has the same strip.  The line runs on the arc `r` of a piece, which `j` maps to `W`, until
it leaves the piece at half its height. -/
structure IsPassage (j : V.W → W.W) (N : Narrowing Γ') (r : Fin Γ.arcs) (a : Fin Γ'.arcs × Bool)
    (c : Fin Γ'.coupons) (top : Bool) (D : ℝ × ℝ × ℝ → W.W) : Prop where
  legs_eq : Γ'.legs c top = [a]
  size_lt : N.size a < 1
  isThick : IsThick W ∅ D
  image_subset : D '' box ⊆ Γ'.coupon c '' box
  exists_base : ∃ δ > 0, ∀ s ∈ Ioo (-δ) (1 + δ), ∀ z ∈ Ioo (-1 - δ) (1 + δ), ∀ t, |t| < δ →
    D (s, level top + t, z) =
      Γ'.coupon c (1 / 2 + N.size a * (s - 1 / 2) / 3, level top + t, N.size a * z)
  strip_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, D (1 / 2, t, z) = N.coupon c (1 / 2, t, z)
  mem_range_iff : ∀ᶠ p in 𝓝ˢ box, D p ∈ range j ↔ inward top p.2.1 ≤ 1 / 2
  exists_line : ∀ t, inward top t ∈ Icc (0 : ℝ) (1 / 2) → ∃ t' ∈ Icc (0 : ℝ) 1,
    j (Γ.arc r (mid t')) = D (mid t) ∧
      SameRay ℝ (speed fun z => j (Γ.arc r (1 / 2, t', z))) (speed fun z => D (1 / 2, t, z))

namespace IsPassage

variable {N : Narrowing Γ'} {r : Fin Γ.arcs} {a : Fin Γ'.arcs × Bool} {c : Fin Γ'.coupons}
  {top : Bool} {D : ℝ × ℝ × ℝ → W.W} (h : IsPassage j N r a c top D)

include h

/-- At the end of the arc both boxes agree. -/
theorem eventually_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ FurtherTheorems.GraphHQFT.column)
    (he : inward a.2 p.2.1 = 0) : D ∘ onward top a.2 =ᶠ[𝓝 p] N.rebox.graph.arc a.1 := by
  obtain ⟨δ, hδ, hD⟩ := h.exists_base
  have hn : (Γ'.legs c top).length = 1 := by rw [h.legs_eq]; rfl
  let i : Fin (Γ'.legs c top).length := ⟨0, hn ▸ one_pos⟩
  have hi : (Γ'.legs c top).get i = a := List.mem_singleton.1
    ((congrArg ((Γ'.legs c top).get i ∈ ·) h.legs_eq).mp (List.get_mem _ i))
  obtain ⟨δ', hδ', hA⟩ := Γ'.arc_eq_coupon c top i
  rw [hi] at hA
  have hw₀ := (N.size_mem a).1
  have hw₁ := h.size_lt
  set w := N.size a
  obtain ⟨⟨h₁, h₂⟩, -, h₃, h₄⟩ := hp
  have e₁ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, w * |q.1 - 1 / 2| < 1 / 2 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by
      have : |p.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith)
  have e₂ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, w * |q.2.2| < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by
      have := abs_le.2 ⟨h₃, h₄⟩
      nlinarith)
  have e₃ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, |q.2.1 - level a.2| < min (min δ' (δ / 3)) (1 / 4) :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by
      rw [inward_eq_zero_iff.1 he, sub_self, abs_zero]
      positivity)
  have e₄ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo (-δ) (1 + δ) :=
    continuousAt_fst.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith))
  have e₅ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.2.2 ∈ Ioo (-1 - δ) (1 + δ) :=
    (continuousAt_snd.comp continuousAt_snd).eventually_mem
      (Ioo_mem_nhds (by dsimp; linarith) (by dsimp; linarith))
  filter_upwards [e₁, e₂, e₃, e₄, e₅] with q e₁ e₂ e₃ e₄ e₅
  obtain ⟨s, t, z⟩ := q
  obtain ⟨t, rfl⟩ : ∃ t', t = level a.2 + t' := ⟨t - level a.2, by ring⟩
  simp only [add_sub_cancel_left, lt_min_iff] at e₁ e₂ e₃ e₄ e₅
  obtain ⟨⟨e₆, e₇⟩, e₈⟩ := e₃
  have e₉ : N.rebox.graph.arc a.1 (s, level a.2 + t, z) =
      Γ'.arc a.1 (1 / 2 + w * (s - 1 / 2), level a.2 + t, w * z) := by
    change Γ'.arc a.1 (N.change a.1 _) = _
    rw [Narrowing.change, N.width_level a e₈]
  rw [← abs_of_pos hw₀, ← abs_mul, abs_lt] at e₁ e₂
  rw [e₉, hA _ ⟨by linarith [e₁.1], by linarith [e₁.2]⟩ _ ⟨e₂.1.le, e₂.2.le⟩ t e₆]
  have e₁₀ : |3 * t| < δ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  by_cases ha : a.2 = top
  · refine (congrArg D (?_ : _ = (1 - s, level top + -(3 * t), z))).trans
      ((hD _ ⟨by linarith [e₄.2], by linarith [e₄.1]⟩ z e₅ _ (by rwa [abs_neg])).trans
        (congrArg (Γ'.coupon c) ?_))
    · rw [onward, if_pos ha, add_sub_cancel_left, sub_eq_add_neg (level top)]
    · rw [joint, if_pos ha]
      refine Prod.ext ?_ (Prod.ext (sub_eq_add_neg _ _).symm rfl)
      norm_num [portPlace, i, hn]
      ring
  · refine (congrArg D (?_ : _ = (s, level top + 3 * t, z))).trans
      ((hD _ e₄ z e₅ _ e₁₀).trans (congrArg (Γ'.coupon c) ?_))
    · rw [onward, if_neg ha, add_sub_cancel_left]
    · rw [joint, if_neg ha]
      refine Prod.ext ?_ rfl
      norm_num [portPlace, i, hn]
      ring

/-- Beyond the end of the arc the box meets no arc. -/
theorem notMem_arc {r' : Fin Γ'.arcs} (hr : ∀ e, (r', e) ∉ Γ'.legs c !top) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ beyond a.2) : D (onward top a.2 p) ∉ N.rebox.graph.arc r' '' box := by
  obtain ⟨hp, hpe⟩ := hp
  have hb := onward_mem_box (top := top) hp ⟨hpe.1, hpe.2.le⟩
  rintro ⟨q, hq, hqp⟩
  obtain ⟨p', hp', hp''⟩ := h.image_subset (mem_image_of_mem _ hb)
  obtain ⟨e, top', hm, he⟩ := Γ'.arc_coupon r' c _ (N.mapsTo_change r' hq) p' hp'
    (Eq.trans hqp hp''.symm)
  obtain rfl | rfl : top' = top ∨ top' = !top := by cases top <;> cases top' <;> simp
  · rw [h.legs_eq, List.mem_singleton] at hm
    subst hm
    have he' : inward e q.2.1 = 0 := inward_eq_zero_iff.2 he
    have hq' : q ∈ FurtherTheorems.GraphHQFT.column := ⟨hq.1, trivial, hq.2.2⟩
    have h₁ := ((h.eventually_eq hq' he').self_of_nhds).trans hqp
    have h₂ := FurtherTheory.GraphHQFT.IsThick.injOn_box h.isThick (onward_mem_box hq' (by
      rw [he']; norm_num)) hb h₁
    rw [injective_onward _ _ h₂] at he'
    exact hpe.2.ne he'
  · exact hr e hm

/-- Beyond the end of the arc the box is regular. -/
theorem isRegularAt {p : ℝ × ℝ × ℝ} (hp : p ∈ FurtherTheorems.GraphHQFT.column)
    (he : inward a.2 p.2.1 ∈ Icc (-(1 / 6)) 0) : IsRegularAt (D ∘ onward top a.2) p := by
  obtain ⟨η, hη, -, hr⟩ := exists_isRegularAt h.isThick
  have hb := onward_mem_box (top := top) hp he
  exact (hr _ ⟨⟨hb.1, trivial, hb.2.2⟩, ⟨by linarith [hb.2.1.1], by linarith [hb.2.1.2]⟩,
    fun h => h.elim, fun h => h.elim⟩).comp (contDiff_onward _ _)
      (by rw [det_fderiv_onward]; norm_num)

/-- The box leaves the piece at a sixth of the length of the arc. -/
theorem eventually_mem_range_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ FurtherTheorems.GraphHQFT.column)
    (he : inward a.2 p.2.1 ∈ Icc (-(1 / 6)) 0) :
    ∀ᶠ q in 𝓝 p, (D ∘ onward top a.2) q ∈ range j ↔ -(1 / 6) ≤ inward a.2 q.2.1 := by
  filter_upwards [(contDiff_onward top a.2).continuous.continuousAt.eventually
    (eventually_nhdsSet_iff_forall.1 h.mem_range_iff _ (onward_mem_box hp he))] with q hq
  rw [comp_apply, hq, inward_onward]
  constructor <;> intro <;> linarith

theorem image_beyond_subset :
    D ∘ onward top a.2 '' beyond a.2 ⊆ Γ'.coupon c '' box := by
  rintro _ ⟨p, hp, rfl⟩
  exact h.image_subset (mem_image_of_mem _ (onward_mem_box hp.1 ⟨hp.2.1, hp.2.2.le⟩))

end IsPassage

section Seam

variable {X : Type*} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {g : P.mapClass.Rep}
  {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}

/-- An arc of a part that reaches the boundary does so at its end. -/
theorem level_of_isPart (F : GGraph.IsPart g h j arc coupon) (hj : Continuous j) (hi : Injective j)
    {r : Fin P.graph.arcs} {p : ℝ × ℝ × ℝ} (hp : p ∈ box) {e : Bool}
    (he : Q.graph.arc (arc r) p = j (P.graph.arc r (p.1, level e, p.2.2))) : p.2.1 = level e := by
  obtain ⟨hs, hu, hz⟩ := hp
  have hb : ∀ k : I, ((p.1, (k : ℝ), p.2.2) : ℝ × ℝ × ℝ) ∈ box := fun k => ⟨hs, k.2, hz⟩
  have hJ : InjOn (j ∘ P.graph.arc r) box := fun q hq q' hq' h =>
    P.graph.injOn_thick (.inl r) hq hq' (hi h)
  obtain ⟨θ, hθ⟩ := exists_continuous_height
    (hj.comp_continuousOn (P.graph.continuousOn_thick (.inl r))) hJ (s := fun _ : I => p.1)
    (z := fun _ => p.2.2) (fun _ => hs) (fun _ => hz)
    ((Q.graph.continuousOn_thick (.inl (arc r))).comp_continuous (by fun_prop) hb) fun k => by
      obtain ⟨t, ht, h, -⟩ := F.2.2.1 r _ (hb k)
      exact ⟨t, ht, h⟩
  have hθi : Injective θ := fun k k' hk => Subtype.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
    (Q.graph.injOn_thick (.inl (arc r)) (hb k) (hb k')
      ((hθ k).trans (by rw [hk]; exact (hθ k').symm))))
  have hcl : ∀ k : I, (θ k : ℝ) = k ∨
      ∃ e, |(k : ℝ) - level e| < 1 / 2 ∧ |(θ k : ℝ) - level e| < 1 / 2 := fun k => by
    obtain ⟨t, ht, h, h'⟩ := F.2.2.1 r _ (hb k)
    obtain rfl : t = θ k := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
      (@hJ (p.1, t, p.2.2) ⟨hs, ht, hz⟩ _ (hb (θ k)) (h.symm.trans (hθ k)))
    exact h'.imp id fun ⟨e, _, _, h⟩ => ⟨e, h⟩
  let m : I := ⟨1 / 2, by norm_num⟩
  let k : I := ⟨p.2.1, hu⟩
  have h₀ : (θ k : ℝ) = level e := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
    (@hJ _ (hb (θ k)) (p.1, level e, p.2.2) ⟨hs, RibbonGraph.level_mem e, hz⟩
      ((hθ k).symm.trans he))
  have h₁ : (θ m : ℝ) = 1 / 2 := by
    rcases hcl m with h | ⟨e', h, -⟩
    · exact h
    · cases e' <;> norm_num [m, level, abs_lt] at h
  rcases hcl k with h | ⟨e', h₂, h₃⟩
  · exact h.symm.trans h₀
  rw [h₀] at h₃
  obtain rfl : e' = e := by
    cases e' <;> cases e <;> first | rfl | norm_num [level] at h₃
  by_contra hne
  have h₄ := (θ 0).2.1
  have h₅ := (θ 1).2.2
  rcases θ.continuous.strictMono_of_inj hθi with hm | hm <;> cases e' <;>
    simp only [level, Bool.false_eq_true, if_true, if_false] at h₀ h₂ hne
  · have h₆ : θ 0 < θ k := hm (lt_of_le_of_ne hu.1 (Ne.symm hne) : (0 : ℝ) < p.2.1)
    have h₇ : (θ 0 : ℝ) < θ k := h₆
    linarith
  · have h₆ : θ k < θ 1 := hm (lt_of_le_of_ne hu.2 hne : p.2.1 < (1 : ℝ))
    have h₇ : (θ k : ℝ) < θ 1 := h₆
    linarith
  · have h₆ : θ m < θ k := hm (by linarith [(abs_lt.1 h₂).2] : p.2.1 < (1 / 2 : ℝ))
    have h₇ : (θ m : ℝ) < θ k := h₆
    linarith
  · have h₆ : θ k < θ m := hm (by linarith [(abs_lt.1 h₂).1] : (1 / 2 : ℝ) < p.2.1)
    have h₇ : (θ k : ℝ) < θ m := h₆
    linarith

/-- **A ribbon graph in a piece of a manifold**, whose arcs leave the piece through coupons, has
boxes that are cut off straight from those of the larger graph. -/
theorem isSeam (F : GGraph.IsPart g h j arc coupon) (H : IsPiece j) {N : Narrowing Q.graph}
    {ι : Type} {tip : ι → Fin P.graph.arcs × Bool} {c : ι → Fin Q.graph.coupons} {top : Bool}
    {D : ι → ℝ × ℝ × ℝ → Q.space.W} (harc : Injective arc) (htip : Injective tip)
    (hc : Injective c) (hfree : ∀ i c top, tip i ∉ P.graph.legs c top)
    (hout : ∀ r, ∀ p ∈ box, j (P.graph.arc r p) ∉ interior (range j) →
      ∃ i, (tip i).1 = r ∧ p.2.1 = level (tip i).2)
    (hcoupon : ∀ c', N.coupon (coupon c') = Q.graph.coupon (coupon c'))
    (hne : ∀ i c', c i ≠ coupon c') (hother : ∀ i r e, (arc r, e) ∉ Q.graph.legs (c i) !top)
    (hD : ∀ i, IsPassage (Γ := P.graph) j N (tip i).1 (arc (tip i).1, (tip i).2) (c i) top (D i)) :
    IsSeam (Γ := P.graph) (Δ := N.rebox.graph) j arc coupon tip (fun i => (c i, top))
      fun i => D i ∘ onward top (tip i).2 := by
  have hbd : ∀ a, (∀ c top, a ∉ P.graph.legs c top) → a ∉ range tip →
      ∀ c top, (arc a.1, a.2) ∉ Q.graph.legs c top := by
    intro a ha hat
    have hb : ((1 / 2, level a.2, 0) : ℝ × ℝ × ℝ) ∈ box :=
      ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩
    have h₁ : j (P.graph.tip a) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W :=
      ((H.mem_boundary_iff _).1 (RibbonGraph.tip_mem_boundary_iff.2 ha)).resolve_right fun h₁ => by
        obtain ⟨i, hi, hl⟩ := hout a.1 _ hb h₁
        exact hat ⟨i, Prod.ext hi (RibbonGraph.level_injective hl).symm⟩
    obtain ⟨t, ht, h₂, h₃⟩ := F.2.2.1 a.1 _ hb
    have h₅ : Q.graph.tip (arc a.1, a.2) = j (P.graph.arc a.1 (1 / 2, t, 0)) := h₂
    refine RibbonGraph.tip_mem_boundary_iff.1 ?_
    rw [h₅]
    rcases h₃ with h₃ | ⟨e, -, h₃, h₄, -⟩
    · rw [h₃]
      exact h₁
    · obtain rfl : e = a.2 := by
        cases e <;> cases h : a.2 <;> first | rfl | norm_num [level, h] at h₄
      rw [← ModelWithCorners.compl_boundary] at h₃
      exact (h₃ h₁).elim
  have hiff : ∀ a, (∀ c top, a ∉ P.graph.legs c top) ↔
      (∀ c top, (arc a.1, a.2) ∉ Q.graph.legs c top) ∨ a ∈ range tip := fun a => by
    refine ⟨fun ha => ?_, ?_⟩
    · by_cases hat : a ∈ range tip
      exacts [.inr hat, .inl (hbd a ha hat)]
    · rintro (ha | ⟨i, rfl⟩)
      · exact fun c top hm => ha (coupon c) top (by
          rw [F.1 c top]
          exact List.mem_map_of_mem hm)
      · exact hfree i
  refine ⟨H, harc, htip, F.1, fun c' => ?_, hiff, fun i => (hD i).legs_eq,
    fun i u t hu ht z hz => ?_, fun r => ?_, fun i r _ => ?_, fun i c' => ?_, fun i i' hi => ?_⟩
  · exact fun p hp => (congrFun (hcoupon c') p).trans (F.2.1 c' hp)
  · rw [comp_apply, onward_half]
    have h₁ := inward_onward top (tip i).2 (mid u)
    rw [inward_injective top (h₁.trans ht.symm)]
    refine (hD i).strip_eq t (mem_Icc_of_inward (e := top) ?_) z hz
    rw [ht]
    constructor <;> linarith [hu.1, hu.2]
  · classical
    let B := N.rebox.graph.arc (arc r)
    let T : Bool → ℝ × ℝ × ℝ → Q.space.W := fun e =>
      if h : ∃ i, tip i = (r, e) then D h.choose ∘ onward top e else B
    have hT : ∀ i e, tip i = (r, e) → T e = D i ∘ onward top e := fun i e hi => by
      have h : ∃ i, tip i = (r, e) := ⟨i, hi⟩
      refine (dif_pos h).trans ?_
      rw [htip (h.choose_spec.trans hi.symm)]
    have hE : ∀ i e, tip i = (r, e) → IsPassage (Γ := P.graph) j N r (arc r, e) (c i) top (D i) :=
      fun i e hi => by
        have h := hD i
        rwa [hi] at h
    refine ⟨T, fun i hi => hT i _ (Prod.ext hi rfl), ?_⟩
    refine ⟨?_, ?_, N.rebox.graph.isThick_arc _, ⟨fun e he => dif_neg he, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_⟩
    · refine disjoint_left.2 fun e he ⟨i, hi⟩ => he (c i) top ?_
      rw [show N.rebox.graph.legs (c i) top = _ from (hE i e hi).legs_eq]
      exact List.mem_singleton_self _
    · have h₁ := P.graph.isThick_arc r
      rwa [show {e | ∀ c top, (r, e) ∉ P.graph.legs c top} = _ from
        Set.ext fun e => hiff (r, e)] at h₁
    · rintro e ⟨i, hi⟩ p hp he
      rw [hT i e hi]
      exact (hE i e hi).isRegularAt hp he
    · rintro e ⟨i, hi⟩ p hp he
      rw [hT i e hi]
      exact (hE i e hi).eventually_eq hp he
    · have hmid : ∀ q ∈ FurtherTheorems.GraphHQFT.column, (∀ e, 0 ≤ inward e q.2.1) → q ∈ box :=
        fun q hq h => ⟨hq.1, ⟨h false, sub_nonneg.1 (h true)⟩, hq.2.2⟩
      have hend : ∀ q ∈ FurtherTheorems.GraphHQFT.column, (∀ e, ((r, e) ∈ range tip →
          -(1 / 6) ≤ inward e q.2.1) ∧ ((r, e) ∉ range tip → 0 ≤ inward e q.2.1)) →
          ∀ e, inward e q.2.1 < 0 → ∃ i, tip i = (r, e) ∧ q ∈ beyond e ∧
            prolonged B T q = (D i ∘ onward top e) q := fun q hq hqe e he => by
        obtain ⟨i, hi⟩ : (r, e) ∈ range tip := by_contra fun h => he.not_ge ((hqe e).2 h)
        refine ⟨i, hi, ⟨hq, (hqe e).1 ⟨i, hi⟩, he⟩, ?_⟩
        rw [prolonged_of_neg he, hT i e hi]
      have hmix : ∀ p ∈ FurtherTheorems.GraphHQFT.column, (∀ e, 0 ≤ inward e p.2.1) → ∀ i e,
          tip i = (r, e) → ∀ q ∈ beyond e, prolonged B T p ≠ (D i ∘ onward top e) q :=
        fun p hp hpm i e hi q hq h => (hE i e hi).notMem_arc (fun e' => hother i r e') hq
          ⟨p, hmid p hp hpm, (prolonged_of_mem hpm).symm.trans h⟩
      rintro p ⟨hp, hpe⟩ q ⟨hq, hqe⟩ hpq
      by_cases h₁ : ∀ e, 0 ≤ inward e p.2.1 <;> by_cases h₂ : ∀ e, 0 ≤ inward e q.2.1
      · rw [prolonged_of_mem h₁, prolonged_of_mem h₂] at hpq
        exact N.rebox.graph.injOn_thick (.inl (arc r)) (hmid p hp h₁) (hmid q hq h₂) hpq
      · push Not at h₂
        obtain ⟨e, he⟩ := h₂
        obtain ⟨i, hi, hqb, h₂⟩ := hend q hq hqe e he
        exact (hmix p hp h₁ i e hi q hqb (hpq.trans h₂)).elim
      · push Not at h₁
        obtain ⟨e, he⟩ := h₁
        obtain ⟨i, hi, hpb, h₁⟩ := hend p hp hpe e he
        exact (hmix q hq h₂ i e hi p hpb (hpq.symm.trans h₁)).elim
      · push Not at h₁ h₂
        obtain ⟨e, he⟩ := h₁
        obtain ⟨e', he'⟩ := h₂
        obtain ⟨i, hi, hpb, h₁⟩ := hend p hp hpe e he
        obtain ⟨i', hi', hqb, h₂⟩ := hend q hq hqe e' he'
        rw [h₁, h₂] at hpq
        by_cases hii : i = i'
        · subst hii
          obtain rfl : e = e' := congrArg Prod.snd (hi.symm.trans hi')
          exact injective_onward _ _ (FurtherTheory.GraphHQFT.IsThick.injOn_box (hE i e hi).isThick
            (onward_mem_box hpb.1 ⟨hpb.2.1, hpb.2.2.le⟩)
            (onward_mem_box hqb.1 ⟨hqb.2.1, hqb.2.2.le⟩) hpq)
        · exact ((Q.graph.coupon_disjoint _ _ (hc.ne hii)).ne_of_mem
            ((hE i e hi).image_beyond_subset ⟨p, hpb, rfl⟩)
            ((hE i' e' hi').image_beyond_subset ⟨q, hqb, rfl⟩) hpq).elim
    · intro p hp
      have hp' := N.mapsTo_change (arc r) hp
      obtain ⟨t, ht, h₁, -⟩ := F.2.2.1 r _ hp'
      by_contra hni
      obtain ⟨i, hi, rfl : t = _⟩ := hout r (_, t, _) ⟨hp'.1, ht, hp'.2.2⟩ (h₁ ▸ hni)
      have hcol : p ∈ FurtherTheorems.GraphHQFT.column := ⟨hp.1, trivial, hp.2.2⟩
      have hl : inward (tip i).2 p.2.1 = 0 := inward_eq_zero_iff.2
        (level_of_isPart F H.isClosedEmbedding.continuous H.isClosedEmbedding.injective hp' h₁)
      have h₂ := hE i (tip i).2 (Prod.ext hi rfl)
      have hl' : inward (tip i).2 p.2.1 ∈ Icc (-(1 / 6)) 0 := by rw [hl]; norm_num
      refine hni ?_
      rw [← (h₂.eventually_eq hcol hl).self_of_nhds, mem_interior_iff_mem_nhds,
        ← (h₂.isRegularAt hcol hl').1.map_nhds_eq', mem_map]
      filter_upwards [h₂.eventually_mem_range_iff hcol hl',
        (isOpen_Ioi.preimage (continuous_inward (tip i).2)).eventually_mem
          (show -(1 / 6) < inward (tip i).2 p.2.1 by rw [hl]; norm_num)] with q h₃ h₄
      exact h₃.2 (le_of_lt h₄)
    · rintro e ⟨i, hi⟩ p hp he
      rw [hT i e hi]
      exact (hE i e hi).eventually_mem_range_iff hp he
    · intro u hu
      obtain ⟨hw₀, hw₁⟩ := N.width_mem (arc r) u
      refine ⟨N.width (arc r) u, ⟨hw₀, hw₁⟩, fun z hz => ?_⟩
      obtain ⟨t, ht, h₁, h₂⟩ := F.2.2.1 r (1 / 2, u, N.width (arc r) u * z)
        ⟨by norm_num, hu, by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
      refine ⟨t, ht, h₁.symm.trans (congrArg (Q.graph.arc (arc r)) ?_),
        h₂.imp id fun ⟨e, h₃, h₄, h₅⟩ => ⟨e, ?_, h₅⟩⟩
      · simp [Narrowing.change]
      · rw [← ModelWithCorners.compl_boundary] at h₄
        obtain ⟨i, hi, hl⟩ := hout r _ ⟨by norm_num, RibbonGraph.level_mem e, by norm_num⟩
          (((H.mem_boundary_iff _).1 h₃).resolve_left h₄)
        exact ⟨i, Prod.ext hi (RibbonGraph.level_injective hl).symm⟩
    · rintro e ⟨i, hi⟩ u hu
      obtain ⟨t, ht, h₁, h₂⟩ := (hE i e hi).exists_line (onward top e (mid u)).2.1 (by
        rw [inward_onward, mid]
        constructor <;> linarith [hu.1, hu.2])
      refine ⟨t, ht, ?_, ?_⟩
      · rw [hT i e hi]
        refine h₁.trans (congrArg (D i) (onward_half top e u 0).symm)
      · rw [hT i e hi]
        simpa only [comp_apply, onward_half top e u] using h₂
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact (hD i).notMem_arc (fun e => hother i r e) hp
  · have h₁ := (hD i).image_beyond_subset
    have h₂ := N.image_coupon_subset (coupon c')
    exact (Q.graph.coupon_disjoint _ _ (hne i c')).mono h₁ h₂
  · exact (Q.graph.coupon_disjoint _ _ (hc.ne hi)).mono (hD i).image_beyond_subset
      (hD i').image_beyond_subset

end Seam

end FurtherTheorems.GraphHQFT.Thickening

end

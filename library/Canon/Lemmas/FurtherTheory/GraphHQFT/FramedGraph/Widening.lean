/-
Wider coupons of a framed graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.CouponBoxes
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.MoveCoupons

/-!
# Wider coupons

If the arcs leave the coupons of a framed graph straight, the coupons may be made a little wider,
and their points may be moved along the bases.

## Main definitions and results

* `FurtherTheory.GraphHQFT.IsWidening`: changes of the first coordinate of a coupon.
* `FurtherTheory.GraphHQFT.FramedGraph.exists_pos_couponsFit`: the changed coupons.
-/

open Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

/-- The function `H` makes the unit square at most `δ` wider on each side and keeps the heights. -/
structure IsWidening (δ : ℝ) (H : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ H
  fderiv_pos : ∀ q, 0 < fderiv ℝ H q (1, 0)
  left : ∀ t, H (0, t) ∈ Icc (-δ) 0
  right : ∀ t, H (1, t) ∈ Icc 1 (1 + δ)

namespace IsWidening

variable {δ : ℝ} {H : ℝ × ℝ → ℝ} (h : IsWidening δ H)

include h

theorem strictMono (t : ℝ) : StrictMono fun s => H (s, t) := by
  refine strictMono_of_deriv_pos fun s => ?_
  have h1 : HasDerivAt (fun s : ℝ => (s, t)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  exact ((h.contDiff.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s h1).deriv ▸
    h.fderiv_pos (s, t)

theorem apply_mem {q : ℝ × ℝ} (hq : q ∈ couponSquare) : H q ∈ Icc (-δ) (1 + δ) :=
  ⟨(h.left q.2).1.trans ((h.strictMono q.2).monotone hq.1.1),
    ((h.strictMono q.2).monotone hq.1.2).trans (h.right q.2).2⟩

theorem exists_apply_eq {q : ℝ × ℝ} (hq : q ∈ couponSquare) :
    ∃ s ∈ Icc (0 : ℝ) 1, H (s, q.2) = q.1 :=
  intermediate_value_Icc zero_le_one
    (h.contDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, q.2))).continuousOn
    ⟨(h.left q.2).2.trans hq.1.1, hq.1.2.trans (h.right q.2).1⟩

end IsWidening

namespace FramedGraph

variable {Ω : FramedGraph W ι κ} {F : κ → ℝ × ℝ × ℝ → W.W}

variable (Ω F) in
/-- The end `e` of the arc `r` leaves the base `top` of the coupon `c` straight at the place `x`. -/
def LeavesStraight (r : ι) (e : Bool) (c : κ) (top : Bool) (x : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), level e + t ∈ Icc (0 : ℝ) 1 → Ω.arc r (1 - (level e + t)) =
    F c (x, if e = top then level top - 3 * t else level top + 3 * t, 0)

/-- The derivatives of a changed coupon are positive. -/
theorem HasBoxes.isPositiveFrame_comp (hF : Ω.HasBoxes F) {c : κ} {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) {q : ℝ × ℝ} (hq : q ∈ couponSquare) (h0 : 0 < fderiv ℝ H q (1, 0))
    (h : IsPositiveFrame fun i => spaceVelocity (F c) (H q, q.2, 0) (coordVector i)) :
    IsPositiveFrame ![couponVelocity (fun q => F c (H q, q.2, 0)) q (1, 0),
      couponVelocity (fun q => F c (H q, q.2, 0)) q (0, 1), Ω.framing (F c (H q, q.2, 0))] := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (H q, q.2, (0 : ℝ)))
      ((fderiv ℝ H q).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) q :=
    (hH.differentiable (by simp) q).hasFDerivAt.prodMk
      (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  let L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F c) (H q, q.2, 0)
  have h2 (v : ℝ × ℝ) : chartCoords (couponVelocity (fun q => F c (H q, q.2, 0)) q v) =
      fderiv ℝ H q v • L (1, 0, 0) + v.2 • L (0, 1, 0) := by
    have h3 := (((hF.contMDiff c).mdifferentiable (by simp) (H q, q.2, 0)).hasMFDerivAt.comp q
      h1.hasMFDerivAt).hasMFDerivWithinAt (s := couponSquare)
    have h4 := congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => A v)
      (h3.mfderivWithin (uniqueDiffOn_couponSquare q hq).uniqueMDiffWithinAt)
    refine h4.trans (Eq.trans (b := L (fderiv ℝ H q v, v.2, 0)) rfl ?_)
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h3 : chartCoords (Ω.framing (F c (H q, q.2, 0))) = L (0, 0, 1) :=
    (hF.spaceVelocity_framing c _).symm
  have h4 : (Matrix.of fun i j => chartCoords ((![couponVelocity (fun q => F c (H q, q.2, 0)) q
      (1, 0), couponVelocity (fun q => F c (H q, q.2, 0)) q (0, 1),
        Ω.framing (F c (H q, q.2, 0))] : Fin 3 → TangentSpace (𝓡∂ (2 + 1))
          (F c (H q, q.2, 0))) i) j).det = fderiv ℝ H q (1, 0) *
            (Matrix.of fun i j => L (coordVector i) j).det := by
    refine (Matrix.det_fin_three _).trans (Eq.trans ?_
      (congrArg (fderiv ℝ H q (1, 0) * ·) (Matrix.det_fin_three _)).symm)
    simp only [Matrix.of_apply, Matrix.cons_val, h2, h3, coordVector]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [IsPositiveFrame] at h ⊢
  exact (mul_pos h0 h).trans_eq (by rw [mul_left_comm]; exact congrArg _ h4.symm)

/-- Between the heights of its bases, a thin neighbourhood of a coupon meets an arc that leaves it
straight in the ends of the arc alone. -/
theorem HasBoxes.eventually_arc_eq (hF : Ω.HasBoxes F) {r : ι} {c : κ}
    (hs : ∀ e, Ω.arc r (1 - level e) ∈ Ω.coupon c '' couponSquare → ∃ top, ∃ x ∈ Icc (0 : ℝ) 1,
      Ω.LeavesStraight F r e c top x) {q : ℝ × ℝ} (hq : q ∈ couponSquare) :
    ∀ᶠ p in 𝓝 (q.1, q.2, 0), ∀ τ ∈ Icc (0 : ℝ) 1, Ω.arc r τ = F c p → p.2.1 ∈ Icc (0 : ℝ) 1 →
      Ω.arc r τ ∈ Ω.coupon c '' couponSquare ∧ (p.2.1 = 0 ∨ p.2.1 = 1) := by
  refine (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun p τ => τ ∈ Icc (0 : ℝ) 1 →
    Ω.arc r τ = F c p → p.2.1 ∈ Icc (0 : ℝ) 1 → Ω.arc r τ ∈ Ω.coupon c '' couponSquare ∧
      (p.2.1 = 0 ∨ p.2.1 = 1)) fun τ₀ hτ₀ => ?_).mono fun p hp τ hτ => hp τ hτ hτ
  by_cases h0 : Ω.arc r τ₀ = F c (q.1, q.2, 0)
  · rw [hF.apply_zero c q hq] at h0
    obtain ⟨e, rfl⟩ : ∃ e, τ₀ = 1 - level e := by
      rcases (Ω.arc_coupon r c τ₀ hτ₀ q hq h0).1 with rfl | rfl
      exacts [⟨true, by simp [level]⟩, ⟨false, by simp [level]⟩]
    obtain ⟨top, x, hx, hl⟩ := hs e ⟨q, hq, h0.symm⟩
    obtain ⟨U, hU, hKU, hinj, -⟩ := hF.exists_injOn c
    have ht : Tendsto (fun z : (ℝ × ℝ × ℝ) × ℝ => 1 - z.2 - level e)
        (𝓝 ((q.1, q.2, 0), 1 - level e)) (𝓝 0) :=
      (by fun_prop : Continuous fun z : (ℝ × ℝ × ℝ) × ℝ => 1 - z.2 - level e).tendsto' _ _ (by simp)
    have hy : Tendsto (fun t : ℝ => (x, if e = top then level top - 3 * t else level top + 3 * t,
        (0 : ℝ))) (𝓝 0) (𝓝 (x, level top, 0)) := by
      refine Continuous.tendsto' ?_ _ _ (by simp)
      split_ifs <;> fun_prop
    filter_upwards [ht.eventually hl, ht.eventually (hy.eventually (hU.mem_nhds (hKU
      ⟨hx, RibbonGraph.level_mem top, rfl⟩))), (continuous_fst.tendsto _).eventually
        (hU.mem_nhds (hKU ⟨hq.1, hq.2, rfl⟩))] with z h1 h2 h3 h4 h5 h6
    set t := 1 - z.2 - level e with htd
    have h7 : 1 - (level e + t) = z.2 := by rw [htd]; ring
    have h8 : level e + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h4.2], by linarith [h4.1]⟩
    have h9 := hinj h2 h3 ((h1 h8).symm.trans (h7 ▸ h5))
    have h10 : t = 0 ∧ z.1.2.1 = level top := by
      rw [← h9] at h6 ⊢
      cases e <;> cases top <;> simp [level] at h6 h8 ⊢ <;> linarith
    have h11 : Ω.arc r z.2 = Ω.coupon c q := by
      rw [← h7, h10.1, add_zero]
      exact h0
    refine ⟨⟨q, hq, h11.symm⟩, h10.2 ▸ ?_⟩
    cases top <;> simp [level]
  · have h1 : Tendsto (fun z : (ℝ × ℝ × ℝ) × ℝ => Ω.arc r z.2)
        (𝓝[{z | z.2 ∈ Icc 0 1}] ((q.1, q.2, 0), τ₀)) (𝓝 (Ω.arc r τ₀)) :=
      ((Ω.contMDiffOn_arc r).continuousOn τ₀ hτ₀).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
          self_mem_nhdsWithin⟩)
    have h2 : Tendsto (fun z : (ℝ × ℝ × ℝ) × ℝ => F c z.1)
        (𝓝[{z | z.2 ∈ Icc 0 1}] ((q.1, q.2, 0), τ₀)) (𝓝 (F c (q.1, q.2, 0))) :=
      (((hF.contMDiff c).continuous.comp continuous_fst).tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [eventually_nhdsWithin_iff.1 ((h1.prodMk_nhds h2).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds h0))] with z hz h3 h4
    exact absurd h4 (hz h3)

/-- **Wider coupons.** -/
theorem exists_pos_couponsFit [Finite ι] [Finite κ] (hF : Ω.HasBoxes F)
    (hs : ∀ r e c, Ω.arc r (1 - level e) ∈ Ω.coupon c '' couponSquare → ∃ top, ∃ x ∈ Icc (0 : ℝ) 1,
      Ω.LeavesStraight F r e c top x) :
    ∃ δ > 0, ∀ H : κ → ℝ × ℝ → ℝ, (∀ c, IsWidening δ (H c)) →
      Ω.CouponsFit fun c q => F c (H c q, q.2, 0) := by
  choose U hU hKU hinj hUF using hF.exists_injOn
  have hc : ∀ c, IsCompact (Ω.coupon c '' couponSquare) := fun c =>
    isCompact_couponSquare.image_of_continuousOn (Ω.contMDiffOn_coupon c).continuousOn
  have hd : Pairwise (Function.onFun Disjoint fun c => 𝓝ˢ (Ω.coupon c '' couponSquare)) :=
    fun c c' hcc => (SeparatedNhds.of_isCompact_isCompact (hc c) (hc c') (disjoint_left.2 (by
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      exact hcc (Ω.coupon_injective c c' q hq q' hq' h.symm).1))).disjoint_nhdsSet
  obtain ⟨O, hO, hOd⟩ := hd.exists_mem_filter_of_disjoint
  have h1 : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ c, ∀ q ∈ couponSquare, q ∈ couponSquare →
      (q.1 + d, q.2, 0) ∈ U c ∧ F c (q.1 + d, q.2, 0) ∈ O c ∧ ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1,
        Ω.arc r τ = F c (q.1 + d, q.2, 0) →
          Ω.arc r τ ∈ Ω.coupon c '' couponSquare ∧ (q.2 = 0 ∨ q.2 = 1) := by
    refine eventually_all.2 fun c =>
      isCompact_couponSquare.eventually_forall_of_forall_eventually fun q hq => ?_
    have ht : Tendsto (fun z : ℝ × ℝ × ℝ => (z.2.1 + z.1, z.2.2, (0 : ℝ))) (𝓝 (0, q))
        (𝓝 (q.1, q.2, 0)) :=
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.2.1 + z.1, z.2.2, (0 : ℝ))).tendsto' _ _
        (by simp)
    have hO' : ∀ᶠ p in 𝓝 (q.1, q.2, (0 : ℝ)), F c p ∈ O c :=
      (hF.contMDiff c).continuous.continuousAt.eventually (hF.apply_zero c q hq ▸
        mem_nhdsSet_iff_forall.1 (hO c) _ (mem_image_of_mem _ hq))
    filter_upwards [ht.eventually ((hU c).mem_nhds (hKU c ⟨hq.1, hq.2, rfl⟩)), ht.eventually hO',
      eventually_all.2 fun r => ht.eventually (hF.eventually_arc_eq (fun e => hs r e c) hq)]
      with z h1 h2 h3 h4
    exact ⟨h1, h2, fun r τ hτ h => h3 r τ hτ h h4.2⟩
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, half_pos hε, fun H hH => ?_⟩
  have h2 (c : κ) {q : ℝ × ℝ} (hq : q ∈ couponSquare) : (H c q, q.2, 0) ∈ U c ∧
      F c (H c q, q.2, 0) ∈ O c ∧ ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1, Ω.arc r τ = F c (H c q, q.2, 0) →
        Ω.arc r τ ∈ Ω.coupon c '' couponSquare ∧ (q.2 = 0 ∨ q.2 = 1) := by
    obtain ⟨h3, h4⟩ := (hH c).apply_mem hq
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Icc (0 : ℝ) 1, |H c q - s| ≤ ε / 2 := by
      rcases le_total (H c q) 0 with h | h
      · exact ⟨0, by simp, by rw [abs_le]; constructor <;> linarith⟩
      rcases le_total (H c q) 1 with h' | h'
      · exact ⟨H c q, ⟨h, h'⟩, by rw [sub_self, abs_zero]; exact (half_pos hε).le⟩
      · exact ⟨1, by simp, by rw [abs_le]; constructor <;> linarith⟩
    have h5 := h1 (y := H c q - s) (by rw [Real.dist_0_eq_abs]; linarith) c (s, q.2) ⟨hs, hq.2⟩
      ⟨hs, hq.2⟩
    simpa only [add_sub_cancel] using h5
  exact {
    contMDiffOn := fun c => ((hF.contMDiff c).comp ((hH c).contDiff.prodMk
      (contDiff_snd.prodMk contDiff_const)).contMDiff).contMDiffOn
    injective := fun c c' q hq q' hq' h => by
      by_cases hcc : c = c'
      · subst hcc
        have h3 := hinj c (h2 c hq).1 (h2 c hq').1 h
        have h4 : q.2 = q'.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h3
        have h5 : H c q = H c q' := congrArg Prod.fst h3
        exact ⟨rfl, Prod.ext (((hH c).strictMono q.2).injective (h5.trans (by rw [h4]))) h4⟩
      · exact absurd h ((hOd hcc).ne_of_mem (h2 c hq).2.1 (h2 c' hq').2.1)
    arc_eq := fun r c τ hτ q hq h => (h2 c hq).2.2 r τ hτ h
    image_subset := by
      rintro c _ ⟨q, hq, rfl⟩
      obtain ⟨s, hs, h3⟩ := (hH c).exists_apply_eq hq
      refine ⟨(s, q.2), ⟨hs, hq.2⟩, ?_⟩
      simp only [h3]
      exact hF.apply_zero c q hq
    notMem_boundary := fun c q hq => (hUF c _ (h2 c hq).1).1
    isPositiveFrame := fun c q hq => hF.isPositiveFrame_comp (hH c).contDiff hq
      ((hH c).fderiv_pos q) (hUF c _ (h2 c hq).1).2 }

end FramedGraph

end FurtherTheory.GraphHQFT

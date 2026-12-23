/-
Framed graphs whose arcs leave the coupons straight.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.PushEnd
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Widening

/-!
# Making the attached ends of arcs straight

In a framed graph with coordinates around its coupons the arcs can be moved, near their ends on the
bases of coupons, until they leave the coupons straight.

## Main results

* `FurtherTheory.GraphHQFT.FramedGraph.IsBaseChart.exists_line`: one end made straight.
* `FurtherTheory.GraphHQFT.FramedGraph.exists_isotopic_isStraight`: all attached ends made straight.
-/

open Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ}
  {F : κ → ℝ × ℝ × ℝ → W.W} {c : κ} {E : ℝ × ℝ × ℝ → W.W} {U : Set (ℝ × ℝ × ℝ)} {r : ι} {e : Bool}
  {a : ℝ → ℝ × ℝ × ℝ}

/-- An arc leaves the coupon. -/
theorem IsBaseChart.eventually_notMem (hE : Ω.IsBaseChart c E U)
    (hl : ∀ᶠ τ in 𝓝[≥] 0, Ω.arc r (fromEnd e τ) = E (a τ)) :
    ∀ᶠ τ in 𝓝[>] 0, a τ ∉ baseSquare := by
  filter_upwards [hl.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
    Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ h₁ h₂ h₃
  obtain ⟨q, hq, h₄⟩ := hE.image.subset (mem_image_of_mem E h₃)
  have h₅ := (Ω.arc_coupon r c _ (fromEnd_mem ⟨h₂.1.le, h₂.2.le⟩) q hq (h₁.trans h₄.symm)).1
  have h₆ := fromEnd_eq_zero (e := e) h₅ (by rw [fromEnd_fromEnd]; exact h₂.2)
  rw [fromEnd_fromEnd] at h₆
  exact h₂.1.ne' h₆

/-- An arc does not leave the coupon along the framing. -/
theorem IsBaseChart.deriv_ne_zero (hE : Ω.IsBaseChart c E U) (ha : ContDiff ℝ ∞ a)
    (h₀ : a 0 ∈ baseSquare) (hl : ∀ᶠ τ in 𝓝[≥] 0, Ω.arc r (fromEnd e τ) = E (a τ)) :
    deriv (fun τ => (a τ).1) 0 ≠ 0 ∨ deriv (fun τ => (a τ).2.1) 0 ≠ 0 := by
  have hτ : fromEnd e 0 ∈ Icc (0 : ℝ) 1 := fromEnd_mem (left_mem_Icc.2 zero_le_one)
  have h₁ := ((ha.differentiable (by simp)) 0).hasDerivAt
  have h₂ : HasDerivAt (a ∘ fromEnd e) ((if e then (1 : ℝ) else -1) • deriv a 0) (fromEnd e 0) :=
    HasDerivAt.scomp_of_eq _ h₁ (hasDerivAt_fromEnd e _) (fromEnd_fromEnd e 0).symm
  have h₃ : Tendsto (fromEnd e) (𝓝[Icc 0 1] fromEnd e 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have := (contDiff_fromEnd e).continuous.tendsto (fromEnd e 0)
      rw [fromEnd_fromEnd] at this
      exact this.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun τ hτ => (fromEnd_mem hτ).1⟩
  have h₄ := (hE.linearIndependent (b := Ω.arc r) h₂ ((h₃.eventually hl).mono fun τ h => by
    rw [fromEnd_fromEnd] at h; exact h) hτ (by
      rw [Function.comp_apply, fromEnd_fromEnd]; exact hE.baseSquare_subset h₀)).1
        (Ω.linearIndependent_arc r _ hτ)
  refine h₄.imp (fun h h₅ => h ?_) fun h h₅ => h ?_
  · refine mul_eq_zero_of_right _ (.trans (HasDerivAt.deriv ?_).symm h₅)
    exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ h₁
  · refine mul_eq_zero_of_right _ (.trans (HasDerivAt.deriv ?_).symm h₅)
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _ h₁

/-- **An attached end made straight**, in coordinates at the base of the coupon. -/
theorem IsBaseChart.exists_line [Finite ι] [Finite κ] (hT : IsTangentField Ω.framing)
    (hE : Ω.IsBaseChart c E U) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h₀ : Ω.arc r (fromEnd e 0) = E (x, 0, 0)) :
    ∃ Ω' : FramedGraph W ι κ, Ω.MovesEnds Ω' {(r, e)} ∧
      ∀ᶠ τ in 𝓝[≥] 0, Ω'.arc r (fromEnd e τ) = E (x, 3 * τ, 0) := by
  have hx₀ : ((x, 0, 0) : ℝ × ℝ × ℝ) ∈ baseSquare := ⟨hx, by simp, rfl⟩
  obtain ⟨a, ha, ha₀, hl⟩ := hE.exists_lift ((Ω.contMDiffOn_arc r).comp
    (contDiff_fromEnd e).contMDiff.contMDiffOn fun τ hτ => fromEnd_mem hτ)
      (hE.baseSquare_subset hx₀) h₀
  -- first to the side
  obtain ⟨Ω₁, hΩ₁, a₁, ha₁, ha₁₀, hl₁, hs⟩ : ∃ Ω₁ : FramedGraph W ι κ, Ω.MovesEnds Ω₁ {(r, e)} ∧
      ∃ a₁ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ a₁ ∧ a₁ 0 = (x, 0, 0) ∧
        (∀ᶠ τ in 𝓝[≥] 0, Ω₁.arc r (fromEnd e τ) = E (a₁ τ)) ∧ deriv (fun τ => (a₁ τ).1) 0 ≠ 0 := by
    by_cases hs : deriv (fun τ => (a τ).1) 0 = 0
    · obtain ⟨k, hk, hp⟩ := isPush_side ha ha₀ (hE.eventually_notMem hl)
        ((hE.deriv_ne_zero ha (ha₀ ▸ hx₀) hl).resolve_left (not_not.2 hs))
      obtain ⟨Ω₁, hΩ₁, hl₁⟩ := hE.exists_movesEnds hT ha (by fun_prop) (ha₀ ▸ hx₀) (by simp) hl hp
      refine ⟨Ω₁, hΩ₁, _, ha.add (by fun_prop), by simp [ha₀], hl₁, ?_⟩
      have h₁ : HasDerivAt (fun τ => (a τ).1 + k * τ) (deriv (fun τ => (a τ).1) 0 + k * 1) 0 :=
        (ha.fst.differentiable (by simp) 0).hasDerivAt.add ((hasDerivAt_id' 0).const_mul k)
      rw [hs, zero_add, mul_one] at h₁
      exact fun h => hk (h₁.deriv.symm.trans h)
    · exact ⟨Ω, .refl _ _, a, ha, ha₀, hl, hs⟩
  -- then over the base
  have hE₁ := hΩ₁.isBaseChart hE
  have hT₁ : IsTangentField Ω₁.framing := hΩ₁.framing_eq ▸ hT
  obtain ⟨Ω₂, hΩ₂, hl₂⟩ := hE₁.exists_movesEnds hT₁ ha₁ (by fun_prop) (ha₁₀ ▸ hx₀) (by simp) hl₁
    (isPush_over ha₁ ha₁₀ (hE₁.eventually_notMem hl₁) hs
      (by positivity : 0 ≤ |deriv (fun τ => (a₁ τ).2.1) 0| + 4))
  set m := |deriv (fun τ => (a₁ τ).2.1) 0| + 4
  have hm : 3 < deriv (fun τ => (a₁ τ + (0, m * τ, 0)).2.1) 0 := by
    have h₁ : HasDerivAt (fun τ => (a₁ τ).2.1 + m * τ) (deriv (fun τ => (a₁ τ).2.1) 0 + m * 1) 0 :=
      (ha₁.snd.fst.differentiable (by simp) 0).hasDerivAt.add ((hasDerivAt_id' 0).const_mul m)
    refine lt_of_lt_of_eq ?_ h₁.deriv.symm
    linarith [neg_abs_le (deriv (fun τ => (a₁ τ).2.1) 0)]
  -- and onto a line
  have ha₂ : ContDiff ℝ ∞ fun τ => a₁ τ + (0, m * τ, 0) := ha₁.add (by fun_prop)
  have ha₂₀ : a₁ 0 + (0, m * 0, 0) = (x, 0, 0) := by simp [ha₁₀]
  obtain ⟨Ω₃, hΩ₃, hl₃⟩ := (hΩ₂.isBaseChart hE₁).exists_movesEnds (hΩ₂.framing_eq ▸ hT₁) ha₂
    (ContDiff.sub (by fun_prop) ha₂) (ha₂₀ ▸ hx₀) (by simp [ha₁₀]) hl₂ (isPush_line ha₂ ha₂₀ hm)
  refine ⟨Ω₃, (hΩ₁.trans hΩ₂ subset_rfl subset_rfl).trans hΩ₃ subset_rfl subset_rfl, ?_⟩
  simpa using hl₃

theorem fromBase_apply (top : Bool) (x y z : ℝ) :
    fromBase top (x, y, z) = (x, if top then 1 + y else -y, z) :=
  rfl

theorem fromEnd_zero (e : Bool) : fromEnd e 0 = 1 - level e := by
  cases e <;> simp [fromEnd, level]

theorem leavesStraight_of_eventually {top : Bool} {x : ℝ}
    (h : ∀ᶠ τ in 𝓝[≥] 0, Ω.arc r (fromEnd e τ) = F c (fromBase top (x, 3 * τ, 0))) :
    Ω.LeavesStraight F r e c top x := by
  have h₁ : Tendsto (fun t : ℝ => if e then -t else t) (𝓝 0) (𝓝 0) := by
    cases e
    · exact tendsto_id
    · simpa using (continuous_neg (G := ℝ)).tendsto 0
  filter_upwards [h₁.eventually (eventually_nhdsWithin_iff.1 h)] with t ht h₂
  cases e
  · have h₃ := ht (by simpa [level] using h₂.1)
    cases top <;> simpa [fromEnd, fromBase_apply, level, sub_eq_add_neg] using h₃
  · have h₃ := ht (by simpa [level] using h₂.2)
    cases top <;> simpa [fromEnd, fromBase_apply, level, sub_eq_add_neg] using h₃

/-- **The attached ends made straight.**  The framing, the coupons and the ends of the arcs stay. -/
theorem exists_isotopic_isStraight [Finite ι] [Finite κ] (hT : IsTangentField Ω.framing)
    (hF : Ω.HasBoxes F) :
    ∃ Ω' : FramedGraph W ι κ, Ω.Isotopic Ω' ∧ Ω'.framing = Ω.framing ∧ Ω'.coupon = Ω.coupon ∧
      (∀ r e, Ω'.arc r (1 - level e) = Ω.arc r (1 - level e)) ∧
      ∀ r e c top, ∀ x ∈ Icc (0 : ℝ) 1, Ω.arc r (1 - level e) = Ω.coupon c (x, level top) →
        Ω'.LeavesStraight F r e c top x := by
  have key (S : Set (ι × Bool)) (hS : S.Finite) : ∃ Ω' : FramedGraph W ι κ, Ω.MovesEnds Ω' S ∧
      (∀ r e, Ω'.arc r (1 - level e) = Ω.arc r (1 - level e)) ∧
      ∀ r e, (r, e) ∈ S → ∀ c top, ∀ x ∈ Icc (0 : ℝ) 1, Ω.arc r (1 - level e) =
        Ω.coupon c (x, level top) →
          ∀ᶠ τ in 𝓝[≥] 0, Ω'.arc r (fromEnd e τ) = F c (fromBase top (x, 3 * τ, 0)) := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨Ω, .refl _ _, fun _ _ => rfl, fun _ _ h => h.elim⟩
    | @insert p S hp _ ih =>
      obtain ⟨Ω₁, h₁, h₂, h₃⟩ := ih
      obtain ⟨r, e⟩ := p
      by_cases ha : ∃ c top, ∃ x ∈ Icc (0 : ℝ) 1, Ω.arc r (1 - level e) = Ω.coupon c (x, level top)
      · obtain ⟨c, top, x, hx, hr⟩ := ha
        obtain ⟨U, hE⟩ := hF.exists_isBaseChart c top
        have hq : ∀ top, ∀ x ∈ Icc (0 : ℝ) 1, (x, level top) ∈ couponSquare := fun top x hx =>
          ⟨hx, by cases top <;> simp [level]⟩
        have h₀ : F c (fromBase top (x, 0, 0)) = Ω.arc r (1 - level e) := by
          rw [hr, ← hF.apply_zero c _ (hq top x hx), fromBase_apply]
          cases top <;> simp [level]
        obtain ⟨Ω₂, h₄, h₅⟩ := (h₁.isBaseChart hE).exists_line (h₁.framing_eq ▸ hT) hx (r := r)
          (e := e) (by rw [fromEnd_zero, h₂, Function.comp_apply, h₀])
        refine ⟨Ω₂, h₁.trans h₄ (subset_insert _ _) (singleton_subset_iff.2 (mem_insert _ _)),
          fun r' e' => ?_, fun r' e' hr' c' top' x' hx' hc' => ?_⟩
        · by_cases he : (r', e') = (r, e)
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
            have h₆ := h₅.self_of_nhdsWithin self_mem_Ici
            rwa [mul_zero, Function.comp_apply, h₀, fromEnd_zero] at h₆
          · have h₆ := (h₄.eventually_arc_eq r' e' he).self_of_nhdsWithin self_mem_Ici
            rw [← h₂, ← fromEnd_zero, h₆]
        · by_cases he : (r', e') = (r, e)
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
            obtain ⟨rfl, h₆⟩ := Ω.coupon_injective _ _ _ (hq top x hx) _ (hq top' x' hx')
              (hr.symm.trans hc')
            obtain ⟨rfl, h₇⟩ := Prod.ext_iff.1 h₆
            obtain rfl : top = top' := by
              cases top <;> cases top' <;> first | rfl | exact absurd h₇ (by simp [level])
            exact h₅
          · filter_upwards [h₄.eventually_arc_eq r' e' he,
              h₃ r' e' (hr'.resolve_left he) c' top' x' hx' hc'] with τ h₆ h₇ using h₆.trans h₇
      · refine ⟨Ω₁, h₁.trans (.refl _ _) (subset_insert _ _) (empty_subset _), h₂,
          fun r' e' hr' c' top' x' hx' hc' => ?_⟩
        rcases hr' with he | hr'
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
          exact (ha ⟨c', top', x', hx', hc'⟩).elim
        · exact h₃ r' e' hr' c' top' x' hx' hc'
  obtain ⟨Ω', h, h', h''⟩ := key univ finite_univ
  exact ⟨Ω', h.isotopic, h.framing_eq, h.coupon_eq, h', fun r e c top x hx hr =>
    leavesStraight_of_eventually (h'' r e (mem_univ _) c top x hx hr)⟩

end FurtherTheory.GraphHQFT.FramedGraph

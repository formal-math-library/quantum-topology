/-
Pushing the end of an arc along a coupon.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.BaseChart
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.MoveArc

/-!
# Pushing the end of an arc at a coupon

A push in the coordinates at the base of a coupon is an isotopy of framed graphs.

## Main definition and result

* `FurtherTheory.GraphHQFT.FramedGraph.MovesEnds`: isotopies that change arcs near some ends only.
* `FurtherTheory.GraphHQFT.FramedGraph.IsBaseChart.exists_movesEnds`: the push.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ}

/-- The distance of the time `τ` from the end `e` of an arc; also the time at this distance. -/
def fromEnd (e : Bool) (τ : ℝ) : ℝ :=
  if e then τ else 1 - τ

theorem fromEnd_fromEnd (e : Bool) (τ : ℝ) : fromEnd e (fromEnd e τ) = τ := by
  cases e <;> simp [fromEnd]

theorem contDiff_fromEnd (e : Bool) : ContDiff ℝ ∞ (fromEnd e) := by
  cases e
  · exact (by fun_prop : ContDiff ℝ ∞ fun τ : ℝ => 1 - τ)
  · exact contDiff_id

theorem fromEnd_mem {e : Bool} {τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) : fromEnd e τ ∈ Icc (0 : ℝ) 1 := by
  cases e
  · exact ⟨by simpa [fromEnd] using h.2, by simpa [fromEnd] using h.1⟩
  · simpa [fromEnd] using h

theorem fromEnd_eq_zero {e : Bool} {τ : ℝ} (h : τ = 0 ∨ τ = 1) (h' : fromEnd e τ < 1) :
    fromEnd e τ = 0 := by
  rcases h with rfl | rfl <;> cases e <;> simp_all [fromEnd]

theorem hasDerivAt_fromEnd (e : Bool) (τ : ℝ) :
    HasDerivAt (fromEnd e) (if e then 1 else -1) τ := by
  cases e
  · exact (hasDerivAt_id' τ).const_sub 1
  · exact hasDerivAt_id' τ

/-- The base points of the boundary lie on the boundary. -/
theorem boundaryPoints_subset_boundary : boundaryPoints W ⊆ (𝓡∂ (2 + 1)).boundary W.W :=
  (union_subset_union (image_subset_range _ _) (image_subset_range _ _)).trans
    W.range_union.subset

/-- A curve that is nowhere vertical in coordinates is transversal to the framing. -/
theorem IsBaseChart.linearIndependent {c : κ} {E : ℝ × ℝ × ℝ → W.W} {U : Set (ℝ × ℝ × ℝ)}
    (hE : Ω.IsBaseChart c E U) {b : ℝ → W.W} {g : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} {v : ℝ × ℝ × ℝ}
    (hg : HasDerivAt g v τ) (hb : b =ᶠ[𝓝[Icc 0 1] τ] E ∘ g) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hU : g τ ∈ U) :
    LinearIndependent ℝ ![arcDeriv b τ, Ω.framing (b τ)] ↔ v.1 ≠ 0 ∨ v.2.1 ≠ 0 := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) E (g τ)
  have h₁ : chartCoords (arcDeriv b τ) = L v := by
    have h := ((hE.contMDiff.mdifferentiable (by simp) (g τ)).hasMFDerivAt.comp τ
      hg.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := Icc 0 1)
    rw [arcDeriv_congr hb hτ, arcDeriv, h.mfderivWithin
      (uniqueDiffOn_Icc zero_lt_one τ hτ).uniqueMDiffWithinAt]
    exact congrArg L (one_smul ℝ v)
  have h₂ : chartCoords (Ω.framing (b τ)) = L (0, 0, 1) := by
    rw [hb.self_of_nhdsWithin hτ, Function.comp_apply, ← hE.framing]
    rfl
  have h₃ : Function.Injective L :=
    ((hE.isLocalDiffeomorphAt _ hU).mfderivToContinuousLinearEquiv (by simp)).injective
  suffices LinearIndependent ℝ ![L v, L (0, 0, 1)] ↔ v.1 ≠ 0 ∨ v.2.1 ≠ 0 by
    rw [← h₁, ← h₂] at this
    exact this
  have h₄ : ![L v, L (0, 0, 1)] = L ∘ ![v, (0, 0, 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [h₄, show ⇑L = ⇑L.toLinearMap from rfl, LinearMap.linearIndependent_iff _
    (LinearMap.ker_eq_bot.2 h₃), LinearIndependent.pair_iff]
  refine ⟨fun h => ?_, fun h s t hst => ?_⟩
  · by_contra! h₀
    have h₅ := h 1 (-v.2.2) (by simp [Prod.ext_iff, h₀])
    exact one_ne_zero h₅.1
  · have hs : s = 0 := by
      rcases h with h | h
      · simpa [h] using congrArg Prod.fst hst
      · simpa [h] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hst
    exact ⟨hs, by simpa [hs] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst⟩

/-- The framed graph `Ω'` is isotopic to `Ω`.  The framing, the coupons and the arcs near their ends
outside `S` are the same. -/
structure MovesEnds (Ω Ω' : FramedGraph W ι κ) (S : Set (ι × Bool)) : Prop where
  isotopic : Ω.Isotopic Ω'
  framing_eq : Ω'.framing = Ω.framing
  coupon_eq : Ω'.coupon = Ω.coupon
  eventually_arc_eq : ∀ r e, (r, e) ∉ S →
    ∀ᶠ τ in 𝓝[≥] 0, Ω'.arc r (fromEnd e τ) = Ω.arc r (fromEnd e τ)

theorem MovesEnds.refl (Ω : FramedGraph W ι κ) (S : Set (ι × Bool)) : Ω.MovesEnds Ω S :=
  ⟨.refl, rfl, rfl, fun _ _ _ => .of_forall fun _ => rfl⟩

theorem MovesEnds.trans {Ω' Ω'' : FramedGraph W ι κ} {S S' T : Set (ι × Bool)}
    (h : Ω.MovesEnds Ω' S) (h' : Ω'.MovesEnds Ω'' S') (hS : S ⊆ T) (hS' : S' ⊆ T) :
    Ω.MovesEnds Ω'' T where
  isotopic := h.isotopic.trans h'.isotopic
  framing_eq := h'.framing_eq.trans h.framing_eq
  coupon_eq := h'.coupon_eq.trans h.coupon_eq
  eventually_arc_eq r e hr := by
    filter_upwards [h.eventually_arc_eq r e fun hr' => hr (hS hr'),
      h'.eventually_arc_eq r e fun hr' => hr (hS' hr')] with τ h₁ h₂ using h₂.trans h₁

/-- The coordinates at the base of a coupon depend on the coupon and the framing alone. -/
theorem MovesEnds.isBaseChart {Ω' : FramedGraph W ι κ} {S : Set (ι × Bool)} (h : Ω.MovesEnds Ω' S)
    {c : κ} {E : ℝ × ℝ × ℝ → W.W} {U : Set (ℝ × ℝ × ℝ)} (hE : Ω.IsBaseChart c E U) :
    Ω'.IsBaseChart c E U :=
  { hE with
    image := h.coupon_eq ▸ hE.image
    framing := h.framing_eq ▸ hE.framing }

/-- **Pushing an attached end**, in coordinates at the base of the coupon. -/
theorem IsBaseChart.exists_movesEnds [Finite ι] [Finite κ] (hT : IsTangentField Ω.framing)
    {c : κ} {E : ℝ × ℝ × ℝ → W.W} {U : Set (ℝ × ℝ × ℝ)} (hE : Ω.IsBaseChart c E U) {r : ι}
    {e : Bool} {a h : ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h)
    (h₀ : a 0 ∈ baseSquare) (hh₀ : h 0 = 0)
    (hl : ∀ᶠ τ in 𝓝[≥] 0, Ω.arc r (fromEnd e τ) = E (a τ)) (hp : IsPush a h) :
    ∃ Ω' : FramedGraph W ι κ, Ω.MovesEnds Ω' {(r, e)} ∧
      ∀ᶠ τ in 𝓝[≥] 0, Ω'.arc r (fromEnd e τ) = E (a τ + h τ) := by
  obtain ⟨ε, hε, hp⟩ := hp
  obtain ⟨η₁, hη₁, hU⟩ := exists_pushed_mem ha.continuous hh.continuous hh₀
    (hE.isOpen.mem_nhds (hE.baseSquare_subset h₀))
  obtain ⟨η₂, hη₂ : 0 < η₂, hl⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hl
  -- the arc is given by the curve up to the distance `2 * η`
  obtain ⟨η, hη, hηε, hη₁', hη₂', hη'⟩ :
      ∃ η > 0, 2 * η ≤ ε ∧ 2 * η ≤ η₁ ∧ 2 * η ≤ η₂ ∧ 2 * η < 1 := by
    refine ⟨min (min ε η₁) (min η₂ (1 / 2)) / 2, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ (two_ne_zero)]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)⟩
  have hend : Ω.arc r (fromEnd e 0) = E (a 0) := hl ⟨le_rfl, hη₂.le⟩
  have hmem : fromEnd e 0 ∈ Icc (0 : ℝ) 1 := fromEnd_mem (left_mem_Icc.2 zero_le_one)
  -- the other strata and the rest of the arc
  let K : Set W.W := ((⋃ r' : {r' // r' ≠ r}, Ω.arc r' '' Icc 0 1) ∪
    ⋃ c' : {c' // c' ≠ c}, Ω.coupon c' '' couponSquare) ∪
      Ω.arc r '' (Icc 0 1 ∩ {τ | η ≤ fromEnd e τ})
  have hK : IsClosed K := by
    refine ((isClosed_iUnion_of_finite fun r' => ?_).union
      (isClosed_iUnion_of_finite fun c' => ?_)).union ?_
    · exact (isCompact_Icc.image_of_continuousOn (Ω.contMDiffOn_arc r').continuousOn).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (Ω.contMDiffOn_coupon c').continuousOn).isClosed
    · exact ((isCompact_Icc.inter_right (isClosed_le continuous_const
        (contDiff_fromEnd e).continuous)).image_of_continuousOn
          ((Ω.contMDiffOn_arc r).continuousOn.mono inter_subset_left)).isClosed
  have hEK : E (a 0) ∉ K := by
    obtain ⟨q, hq, hq'⟩ := hE.image.subset (mem_image_of_mem E h₀)
    rintro ((hx | hx) | ⟨τ, hτ, hx⟩)
    · obtain ⟨r', τ, hτ, hx⟩ := mem_iUnion.1 hx
      exact r'.2 (Ω.arc_injective _ _ τ hτ _ hmem (hx.trans hend.symm)).1
    · obtain ⟨c', q', hq'', hx⟩ := mem_iUnion.1 hx
      exact c'.2 (Ω.coupon_injective _ _ q' hq'' q hq (hx.trans hq'.symm)).1
    · obtain rfl := (Ω.arc_injective _ _ τ hτ.1 _ hmem (hx.trans hend.symm)).2
      have h₁ := hτ.2
      rw [mem_ofPred, fromEnd_fromEnd] at h₁
      exact h₁.not_gt hη
  obtain ⟨η₃, hη₃, hN⟩ := exists_pushed_mem ha.continuous hh.continuous hh₀
    ((hK.isOpen_compl.preimage hE.contMDiff.continuous).mem_nhds hEK)
  obtain ⟨δ, hδ, hδη, hδ₃⟩ : ∃ δ > 0, δ < η ∧ δ ≤ η₃ :=
    ⟨min (η / 2) η₃, by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  -- the pushed arcs
  let b (u τ : ℝ) : W.W :=
    if fromEnd e τ < 2 * η then E (pushed a h δ u (fromEnd e τ)) else Ω.arc r τ
  have hb₁ : ∀ u τ, fromEnd e τ < 2 * η → b u τ = E (pushed a h δ u (fromEnd e τ)) :=
    fun u τ h => if_pos h
  have hb₂ : ∀ u, ∀ τ ∈ Icc (0 : ℝ) 1, δ ≤ fromEnd e τ → b u τ = Ω.arc r τ := by
    intro u τ hτ h
    by_cases h' : fromEnd e τ < 2 * η
    · rw [hb₁ u τ h', pushed, cutOff_of_ge hδ h, mul_zero, zero_smul, add_zero,
        ← hl ⟨(fromEnd_mem hτ).1, h'.le.trans hη₂'⟩, fromEnd_fromEnd]
    · exact if_neg h'
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushed a h δ p.1 (fromEnd e p.2) := by
    have h₁ := (contDiff_fromEnd e).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact (ha.comp h₁).add ((contDiff_fst.mul (contDiff_cutOff.comp h₁)).smul (hh.comp h₁))
  have hc : Continuous fun p : ℝ × ℝ => fromEnd e p.2 :=
    (contDiff_fromEnd e).continuous.comp continuous_snd
  have hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × ℝ => b p.1 p.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    intro p hp
    rcases lt_or_ge (fromEnd e p.2) (2 * η) with h | h
    · refine (((hE.contMDiff.comp hs.contMDiff) p).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with q hq using hb₁ _ _ hq
    · refine (((Ω.contMDiffOn_arc r).comp (t := Icc 0 1) (f := fun p : ℝ × ℝ => p.2)
        contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2) p hp).congr_of_eventuallyEq ?_
          (hb₂ _ _ hp.2 (by linarith))
      filter_upwards [self_mem_nhdsWithin, (continuousAt_const.eventually_lt hc.continuousAt
        (by linarith : δ < fromEnd e p.2)).filter_mono nhdsWithin_le_nhds] with q hq hq'
      exact hb₂ _ _ hq.2 hq'.le
  have hfit : ∀ u ∈ Icc (0 : ℝ) 1, Ω.FitsAs r (b u) := by
    intro u hu
    have hu' := hp δ ⟨hδ, by linarith⟩ u hu
    have hA : ∀ τ ∈ {τ | fromEnd e τ ≤ η} ∩ Icc (0 : ℝ) 1, fromEnd e τ ∈ Icc 0 η ∧
        b u τ = E (pushed a h δ u (fromEnd e τ)) ∧ pushed a h δ u (fromEnd e τ) ∈ U := by
      intro τ hτ
      have h₁ : fromEnd e τ ≤ η := hτ.1
      have h₂ := (fromEnd_mem (e := e) hτ.2).1
      exact ⟨⟨h₂, h₁⟩, hb₁ u τ (by linarith), hU δ u hu _ ⟨h₂, by linarith⟩⟩
    have hbd : ∀ τ ∈ {τ | fromEnd e τ ≤ η} ∩ Icc (0 : ℝ) 1, b u τ ∉ (𝓡∂ (2 + 1)).boundary W.W :=
      fun τ hτ => by
        rw [(hA τ hτ).2.1]
        exact hE.notMem_boundary _ (hA τ hτ).2.2
    have h₀' : pushed a h δ u 0 = a 0 := by rw [pushed, hh₀, smul_zero, add_zero]
    refine .of_local (A := {τ | fromEnd e τ ≤ η}) (N := Kᶜ) (isClosed_le
      (contDiff_fromEnd e).continuous continuous_const) ?_ (fun τ hτ h => ?_) (fun τ hτ => ?_)
      (fun τ hτ h => ?_) (fun r' hr' τ hτ h => ?_) (fun τ hτ τ' hτ' he => ?_)
      (fun τ hτ c' q hq he => ?_) (fun τ hτ => ⟨fun h => (hbd τ hτ h).elim, fun h => ?_⟩)
      (fun τ hτ h => ?_) (fun τ hτ => ?_) fun τ hτ h => (hbd τ hτ h).elim
    · exact hb.comp (f := fun τ : ℝ => (u, τ)) (by fun_prop : ContDiff ℝ ∞ fun τ : ℝ =>
        (u, τ)).contMDiff.contMDiffOn fun τ hτ => ⟨hu, hτ⟩
    · exact hb₂ u τ hτ (hδη.le.trans (not_le.1 h).le)
    · rcases le_total δ (fromEnd e τ) with h | h
      · exact .inl (hb₂ u τ hτ h)
      · right
        rw [hb₁ u τ (by linarith)]
        exact hN δ u hu _ ⟨(fromEnd_mem hτ).1, h.trans hδ₃⟩
    · exact not_lt.1 fun h' : η < fromEnd e τ => h (.inr (mem_image_of_mem _ ⟨hτ, h'.le⟩))
    · exact h (.inl (.inl (mem_iUnion.2 ⟨⟨r', hr'⟩, mem_image_of_mem _ hτ⟩)))
    · obtain ⟨h₁, h₂, h₃⟩ := hA τ hτ
      obtain ⟨h₁', h₂', h₃'⟩ := hA τ' hτ'
      rw [h₂, h₂'] at he
      have h₄ := hE.injOn h₃ h₃' he
      have hi : fromEnd e τ = fromEnd e τ' := by
        have h₅ : Icc 0 η ⊆ Icc 0 ε := Icc_subset_Icc_right (by linarith)
        have h₆ : Continuous (pushed a h δ u) := ha.continuous.add
          ((continuous_const.mul contDiff_cutOff.continuous).smul hh.continuous)
        exact hu'.1.elim
          (fun h₇ => injOn_of_deriv_ne_zero h₆.fst h₇ (h₅ h₁) (h₅ h₁') (congrArg Prod.fst h₄))
          fun h₇ => injOn_of_deriv_ne_zero h₆.snd.fst h₇ (h₅ h₁) (h₅ h₁')
            (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₄)
      rw [← fromEnd_fromEnd e τ, hi, fromEnd_fromEnd]
    · obtain ⟨h₁, h₂, h₃⟩ := hA τ hτ
      rcases le_total δ (fromEnd e τ) with h | h
      · exact Ω.arc_coupon r c' τ hτ.2 q hq (hb₂ u τ hτ.2 h ▸ he)
      · obtain rfl : c' = c := by
          by_contra hc'
          refine hN δ u hu _ ⟨h₁.1, h.trans hδ₃⟩ (.inl (.inr (mem_iUnion.2 ⟨⟨c', hc'⟩, q, hq, ?_⟩)))
          rw [← he, h₂]
        obtain ⟨p, hp', hp''⟩ := hE.image.symm.subset (mem_image_of_mem _ hq)
        rw [← he, h₂] at hp''
        have h₄ := hE.injOn (hE.baseSquare_subset hp') h₃ hp''
        have h₅ : fromEnd e τ = 0 := by
          by_contra h₆
          exact hu'.2 _ ⟨lt_of_le_of_ne h₁.1 (Ne.symm h₆), by linarith [h₁.2]⟩ (h₄ ▸ hp')
        refine Ω.arc_coupon r c' τ hτ.2 q hq ?_
        rw [← he, h₂, h₅, h₀', ← hend, ← h₅, fromEnd_fromEnd]
    · obtain ⟨h₁, h₂, h₃⟩ := hA τ hτ
      refine (h.2 c (hE.image.subset ?_)).elim
      rw [h₂, fromEnd_eq_zero h.1 (by linarith [h₁.2]), h₀']
      exact mem_image_of_mem _ h₀
    · exact hbd τ hτ (boundaryPoints_subset_boundary h)
    · obtain ⟨h₁, h₂, h₃⟩ := hA τ hτ
      have h₄ : Differentiable ℝ (pushed a h δ u) := (ha.add
        ((contDiff_const.mul contDiff_cutOff).smul hh)).differentiable (by simp)
      have h₅ := (h₄ (fromEnd e τ)).hasDerivAt
      refine (hE.linearIndependent (g := pushed a h δ u ∘ fromEnd e)
        (h₅.scomp τ (hasDerivAt_fromEnd e τ)) (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
          hτ.2 h₃).2 ?_
      · filter_upwards [(contDiff_fromEnd e).continuous.continuousAt.eventually_lt
          continuousAt_const (by linarith [h₁.2] : fromEnd e τ < 2 * η)] with t ht using hb₁ u t ht
      · have h₆ : (if e then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
        have h₇ : fromEnd e τ ∈ Icc 0 ε := ⟨h₁.1, by linarith [h₁.2]⟩
        exact hu'.1.imp
          (fun h => mul_ne_zero h₆ fun h₈ => h _ h₇ (((ContinuousLinearMap.fst ℝ ℝ
            (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ h₅).deriv.trans h₈))
          fun h => mul_ne_zero h₆ fun h₈ => h _ h₇ ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _ h₅).deriv.trans h₈)
  refine ⟨_, ⟨isotopic_replaceArc hT.contMDiff.continuous hb (fun τ hτ => ?_) hfit, rfl, rfl,
    fun r' e' hne => ?_⟩, ?_⟩
  · by_cases h : fromEnd e τ < 2 * η
    · rw [hb₁ 0 τ h, pushed, zero_mul, zero_smul, add_zero,
        ← hl ⟨(fromEnd_mem hτ).1, h.le.trans hη₂'⟩, fromEnd_fromEnd]
    · exact if_neg h
  · rcases eq_or_ne r' r with rfl | hr
    · have he : e' = !e := Bool.eq_not_iff.2 fun h => hne (h ▸ rfl)
      filter_upwards [Icc_mem_nhdsGE (by linarith : (0 : ℝ) < 1 - δ)] with τ hτ
      rw [replaceArc_arc_self, hb₂ 1 _ (fromEnd_mem ⟨hτ.1, hτ.2.trans (by linarith)⟩)]
      subst he
      cases e <;> simp [fromEnd] <;> linarith [hτ.2]
    · rw [replaceArc_arc_of_ne _ _ hr]
      exact .of_forall fun _ => rfl
  · filter_upwards [Icc_mem_nhdsGE (half_pos hδ)] with τ hτ
    rw [replaceArc_arc_self, hb₁ 1 _ (by rw [fromEnd_fromEnd]; linarith [hτ.2]), fromEnd_fromEnd,
      pushed, cutOff_of_le hδ hτ.2, one_mul, one_smul]

end FurtherTheory.GraphHQFT.FramedGraph

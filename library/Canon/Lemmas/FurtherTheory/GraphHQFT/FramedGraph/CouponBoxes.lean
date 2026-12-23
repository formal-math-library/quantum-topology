/-
Coordinates around the coupons of a framed graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.CouponField
import Canon.Lemmas.Manifold.AmbientFlow
import Canon.Lemmas.FurtherTheorems.FibredClass.TangentFlow

/-!
# Coordinates around the coupons of a framed graph

If the framing of a framed graph is a smooth field, every coupon is a square in coordinates whose
last one runs along the framing: the coordinates follow the flows of two fields along the coupon and
then that of the framing.

## Main results

* `FurtherTheory.GraphHQFT.FramedGraph.exists_hasBoxes`: the coordinates.
* `FurtherTheory.GraphHQFT.FramedGraph.HasBoxes.exists_injOn`: they are injective near the coupon.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

/-- Every coupon is a square in coordinates whose last one runs along the framing. -/
theorem exists_hasBoxes (Ω : FramedGraph W ι κ) (h : IsTangentField Ω.framing) :
    ∃ F, Ω.HasBoxes F := by
  have hflow : ∀ {V : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x}, IsTangentField V →
      ∃ Θ : ℝ → W.W → W.W,
        ContMDiff (𝓘(ℝ).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × W.W => Θ p.1 p.2) ∧
        (∀ x, Θ 0 x = x) ∧ (∀ x, IsMIntegralCurve (fun t => Θ t x) V) ∧
        ∀ s t x, Θ (s + t) x = Θ s (Θ t x) := fun hV =>
    FurtherTheorems.FibredClass.exists_contMDiff_flow_of_tangent hV.contMDiff hV.apply_zero
  obtain ⟨Θ, hΘ, hΘ0, hΘi, -⟩ := hflow h
  have hbox : ∀ c, ∃ f : ℝ × ℝ → W.W, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f ∧
      EqOn f (Ω.coupon c) couponSquare := by
    intro c
    obtain ⟨S, hS, hSc⟩ := Ω.exists_isTangentField_coupon c (1, 0)
    obtain ⟨T, hT, hTc⟩ := Ω.exists_isTangentField_coupon c (0, 1)
    obtain ⟨θ, hθ, hθ0, hθi, -⟩ := hflow hS
    obtain ⟨η, hη, hη0, hηi, -⟩ := hflow hT
    refine ⟨fun q => η q.2 (θ q.1 (Ω.coupon c 0)), ?_, ?_⟩
    · exact hη.comp (contDiff_snd.contMDiff.prodMk
        (hθ.comp (contDiff_fst.contMDiff.prodMk contMDiff_const)))
    · rintro ⟨s, t⟩ ⟨hs, ht⟩
      have hsub : ∀ {a σ : ℝ}, a ∈ Icc (0 : ℝ) 1 → σ ∈ uIcc 0 a → σ ∈ Icc (0 : ℝ) 1 := by
        intro a σ ha hσ
        rw [uIcc_of_le ha.1] at hσ
        exact ⟨hσ.1, hσ.2.trans ha.2⟩
      have h1 := Manifold.eqOn_uIcc_of_isMIntegralCurveOn hS.contMDiff
        ((hθi (Ω.coupon c 0)).isMIntegralCurveOn (uIcc 0 s))
        (Ω.isMIntegralCurveOn_coupon c hSc 0 fun σ hσ => by
          have := hsub hs hσ
          exact ⟨by simpa using this, by simp⟩) (by simp [hθ0]) right_mem_uIcc
      have h2 := Manifold.eqOn_uIcc_of_isMIntegralCurveOn hT.contMDiff
        ((hηi (Ω.coupon c (s, 0))).isMIntegralCurveOn (uIcc 0 t))
        (Ω.isMIntegralCurveOn_coupon c hTc (s, 0) fun σ hσ => by
          have := hsub ht hσ
          exact ⟨by simpa using hs, by simpa using this⟩) (by simp [hη0]) right_mem_uIcc
      simp at h1 h2
      simp [h1, h2]
  choose f hf hfc using hbox
  refine ⟨fun c p => Θ p.2.2 (f c (p.1, p.2.1)), fun c => ?_, fun c s t => ?_, fun c q hq => ?_⟩
  · exact hΘ.comp ((contDiff_snd.snd.contMDiff).prodMk ((hf c).comp
      (contDiff_fst.prodMk contDiff_snd.fst).contMDiff))
  · exact hΘi (f c (s, t))
  · rw [hΘ0]
    exact hfc c hq

namespace HasBoxes

variable {Ω : FramedGraph W ι κ} {F : κ → ℝ × ℝ × ℝ → W.W}

/-- The derivative of the coordinates on the coupon. -/
theorem spaceVelocity_coupon (h : Ω.HasBoxes F) (c : κ) {q : ℝ × ℝ} (hq : q ∈ couponSquare)
    (v : ℝ × ℝ) : chartCoords (spaceVelocity (F c) (q.1, q.2, 0) (v.1, v.2, 0)) =
      chartCoords (couponVelocity (Ω.coupon c) q v) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) q :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have h2 := ((((h.contMDiff c).mdifferentiable (by simp) (q.1, q.2, 0)).hasMFDerivAt.comp q
    h1.hasMFDerivAt).hasMFDerivWithinAt (s := couponSquare)).congr_of_eventuallyEq
      (f₁ := Ω.coupon c) (by
        filter_upwards [self_mem_nhdsWithin] with q' hq'
        exact (h.apply_zero c q' hq').symm) (h.apply_zero c q hq).symm
  rw [couponVelocity, h2.mfderivWithin (uniqueDiffOn_couponSquare q hq).uniqueMDiffWithinAt]
  rfl

/-- The derivative of the coordinates along the framing. -/
theorem spaceVelocity_framing (h : Ω.HasBoxes F) (c : κ) (p : ℝ × ℝ × ℝ) :
    chartCoords (spaceVelocity (F c) p (0, 0, 1)) = chartCoords (Ω.framing (F c p)) := by
  have h1 : HasFDerivAt (fun z : ℝ => (p.1, p.2.1, z))
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) p.2.2 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have h2 := ((h.contMDiff c).mdifferentiable (by simp) p).hasMFDerivAt.comp p.2.2
    h1.hasMFDerivAt
  have h3 := h.isMIntegralCurve c p.1 p.2.1 p.2.2
  have h4 := hasMFDerivAt_unique h2 h3
  exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1) h4).trans (one_smul ℝ _)

/-- On a coupon the derivative of the coordinates is positive. -/
theorem isPositiveFrame (h : Ω.HasBoxes F) (c : κ) {q : ℝ × ℝ} (hq : q ∈ couponSquare) :
    IsPositiveFrame fun i => spaceVelocity (F c) (q.1, q.2, 0) (coordVector i) := by
  have h1 : ∀ i, chartCoords (spaceVelocity (F c) (q.1, q.2, 0) (coordVector i)) =
      chartCoords (![couponVelocity (Ω.coupon c) q (1, 0), couponVelocity (Ω.coupon c) q (0, 1),
        Ω.framing (Ω.coupon c q)] i) := by
    intro i
    fin_cases i
    · exact h.spaceVelocity_coupon c hq (1, 0)
    · exact h.spaceVelocity_coupon c hq (0, 1)
    · exact (h.spaceVelocity_framing c _).trans (by rw [h.apply_zero c q hq]; rfl)
  have h2 := Ω.isPositiveFrame_coupon c q hq
  rw [IsPositiveFrame] at h2 ⊢
  simp_rw [h1, h.apply_zero c q hq]
  exact h2

/-- The coordinates around a coupon are injective near it, with values in the interior and positive
derivatives. -/
theorem exists_injOn (h : Ω.HasBoxes F) (c : κ) :
    ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} ⊆ U ∧ InjOn (F c) U ∧
      ∀ p ∈ U, F c p ∉ (𝓡∂ (2 + 1)).boundary W.W ∧
        IsPositiveFrame fun i => spaceVelocity (F c) p (coordVector i) := by
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hmem : ∀ p ∈ K, ∃ q ∈ couponSquare, p = (q.1, q.2, 0) := by
    rintro ⟨s, t, z⟩ ⟨hs, ht, rfl⟩
    exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  have hinj : InjOn (F c) K := by
    intro p hp p' hp' he
    obtain ⟨q, hq, rfl⟩ := hmem p hp
    obtain ⟨q', hq', rfl⟩ := hmem p' hp'
    rw [h.apply_zero c q hq, h.apply_zero c q' hq'] at he
    rw [(Ω.coupon_injective c c q hq q' hq' he).2]
  have hpos : ∀ p ∈ K, IsPositiveFrame fun i => spaceVelocity (F c) p (coordVector i) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hmem p hp
    exact h.isPositiveFrame c hq
  obtain ⟨t, ht, hti⟩ := hinj.exists_mem_nhdsSet hKc
    (fun p _ => (h.contMDiff c).continuous.continuousAt) fun p hp => by
      obtain ⟨Φ, hΦ, he⟩ := isLocalDiffeomorphAt_of_isPositiveFrame (h.contMDiff c) (hpos p hp)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb hab =>
        Φ.injOn ha hb ((he ha).symm.trans (hab.trans (he hb)))⟩
  have h1 : ∀ᶠ p in 𝓝ˢ K, p ∈ t ∧ F c p ∉ (𝓡∂ (2 + 1)).boundary W.W ∧
      IsPositiveFrame fun i => spaceVelocity (F c) p (coordVector i) := by
    refine Eventually.and ht ((eventually_nhdsSet_iff_forall.2 fun p hp => ?_).and
      (eventually_nhdsSet_iff_forall.2 fun p hp => ?_))
    · obtain ⟨q, hq, rfl⟩ := hmem p hp
      have h1 : F c (q.1, q.2, 0) ∈ (𝓡∂ (2 + 1)).interior W.W := by
        rw [h.apply_zero c q hq]
        exact Ω.isInteriorPoint_coupon c hq
      filter_upwards [(h.contMDiff c).continuous.continuousAt.eventually
        (((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds h1)] with p hp
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hp
    · exact eventually_isPositiveFrame
        (fun i => continuousAt_spaceVelocity (h.contMDiff c) (coordVector i)) (hpos p hp)
  obtain ⟨U, hU, hKU, hUt⟩ := mem_nhdsSet_iff_exists.1 h1
  exact ⟨U, hU, hKU, hti.mono fun p hp => (hUt hp).1, fun p hp => (hUt hp).2⟩

end HasBoxes

end FurtherTheory.GraphHQFT.FramedGraph

/-
Integrals along the orbits between saddles after a small change of the flow.
-/
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OrbitIntegral
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Circle
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Foot

/-!
# Orbits of least integral after a small change

A flow with a collar is changed in the collar between the times zero and one, and not at all over a
neighbourhood of one system of orbits between the saddles.  If this system has the least integral of
a one-form, with a gap, then it still has the least integral after every small change.

## Main definitions

* `FurtherProofs.TautFoliation.onLine`: a one-form on the direction of a line of a collar.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_forall_changed`
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M}
  {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  {C C' : X × ℝ → M.carrier} {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A one-form on the direction of a line of a collar. -/
def onLine (H : LinearZeroFlow M) (C : X × ℝ → M.carrier)
    (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (z : X) (t : ℝ) : ℝ :=
  l (C (z, t)) ![H.field (C (z, t))]

namespace IsFlowCollar

/-- A smooth one-form on the direction of the lines is continuous. -/
theorem continuous_onLine (hC : IsFlowCollar E H C) (hl : Manifold.IsSmoothForm (𝓡 3) l) :
    Continuous (uncurry (onLine H C l)) :=
  (hl.contMDiff_apply_vectorField H.contMDiff_field).continuous.comp hC.continuous

/-- Near a time at which two lines are equal a one-form has one value on their directions. -/
theorem onLine_eq (hC : IsFlowCollar E H C) (hC' : IsFlowCollar E H' C') {z z' : X} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, C' (z', s) = C (z, s)) : onLine H' C' l z' t = onLine H C l z t := by
  have h1 := H.isFlow.isIntegralCurve (C (z, 0)) t
  have h2 := H'.isFlow.isIntegralCurve (C' (z', 0)) t
  rw [show (fun t => H.flow t (C (z, 0))) = fun t => C (z, t) from funext (hC.flow_eq z)] at h1
  rw [show (fun t => H'.flow t (C' (z', 0))) = fun t => C' (z', t) from
    funext (hC'.flow_eq z')] at h2
  have h3 := h2.congr_of_eventuallyEq (h.mono fun s hs => hs.symm)
  have h4 : H'.field (C' (z', t)) = H.field (C (z, t)) := by
    have h5 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (hasMFDerivAt_unique h3 h1)
    change (1 : ℝ) • H'.field (C' (z', t)) = (1 : ℝ) • H.field (C (z, t)) at h5
    rwa [one_smul, one_smul] at h5
  rw [onLine, h4]
  rw [h.self_of_nhds, onLine]

/-- The integral along an orbit is the one along its line. -/
theorem orbitIntegral_eq (hC : IsFlowCollar E H C) (z : X) (s : ℝ) :
    orbitIntegral H l (C (z, s)) = ∫ t, onLine H C l z t := by
  rw [← integral_add_right_eq_self (onLine H C l z) s]
  exact integral_congr_ae (.of_forall fun t => by simp only; rw [onLine, hC.flow_collar])

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

/-- The lines from a saddle of index one, and those to a saddle of index two, form a closed set, and
near the saddle they are there at one time. -/
theorem isClosed_and_eventually (hC : IsFlowCollar E H C) (hH : H.HasBranchesToExtrema)
    {q : M.carrier} {U : Set M.carrier} (hU : U ∈ 𝓝 q) :
    (q ∈ H.zeros 1 → IsClosed (comingFrom C q) ∧
      ∀ᶠ t in atBot, ∀ z ∈ comingFrom C q, C (z, t) ∈ U) ∧
    (q ∈ H.zeros 2 → IsClosed (goingTo C q) ∧ ∀ᶠ t in atTop, ∀ z ∈ goingTo C q, C (z, t) ∈ U) := by
  have key : ∀ {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {C : X × ℝ → M.carrier}
      {q : M.carrier} {U : Set M.carrier}, IsFlowCollar E H C → H.HasBranchesToExtrema →
      U ∈ 𝓝 q → q ∈ H.zeros 1 → IsClosed (comingFrom C q) ∧
        ∀ᶠ t in atBot, ∀ z ∈ comingFrom C q, C (z, t) ∈ U := fun {M H C q U} hC hH hU hq => by
    obtain ⟨a, ha, har, h⟩ := hC.exists_circle hH hq
    refine ⟨har ▸ (isCompact_range ha.isEmbedding.continuous).isClosed, (h U hU).mono ?_⟩
    rw [← har]
    rintro t ht _ ⟨u, rfl⟩
    exact ht u
  refine ⟨key hC hH hU, fun hq => ?_⟩
  obtain ⟨h1, h2⟩ := key hC.reverse hH.reverse hU
    ((H.reverse_zeros (show 1 ≤ 3 by omega)).symm ▸ hq)
  rw [comingFrom_timeReversed] at h1 h2
  refine ⟨h1, (tendsto_neg_atTop_atBot.eventually h2).mono fun t ht z hz => ?_⟩
  have := ht z hz
  rwa [timeReversed, neg_neg] at this

/-- A form that vanishes near the saddles vanishes at the ends of the lines between them. -/
theorem exists_time_onLine_eq_zero (hC : IsFlowCollar E H C) (hH : H.HasBranchesToExtrema)
    (hz : ∀ q, q ∈ H.zeros 1 ∨ q ∈ H.zeros 2 → ∀ᶠ x in 𝓝 q, l x = 0) :
    ∃ T : ℝ, 1 < T ∧ (∀ q ∈ H.zeros 1, ∀ z ∈ comingFrom C q, ∀ t ≤ -T, onLine H C l z t = 0) ∧
      ∀ q ∈ H.zeros 2, ∀ z ∈ goingTo C q, ∀ t ≥ T, onLine H C l z t = 0 := by
  have h1 : ∀ᶠ t in atBot, ∀ q ∈ H.zeros 1, ∀ z ∈ comingFrom C q, onLine H C l z t = 0 :=
    (H.zeros 1).eventually_all.2 fun q hq => by
      filter_upwards [((hC.isClosed_and_eventually hH (hz q (.inl hq))).1 hq).2] with t ht z hzq
      rw [onLine, show l (C (z, t)) = 0 from ht z hzq]
      rfl
  have h2 : ∀ᶠ t in atTop, ∀ q ∈ H.zeros 2, ∀ z ∈ goingTo C q, onLine H C l z t = 0 :=
    (H.zeros 2).eventually_all.2 fun q hq => by
      filter_upwards [((hC.isClosed_and_eventually hH (hz q (.inr hq))).2 hq).2] with t ht z hzq
      rw [onLine, show l (C (z, t)) = 0 from ht z hzq]
      rfl
  obtain ⟨a, ha⟩ := eventually_atBot.1 h1
  obtain ⟨b, hb⟩ := eventually_atTop.1 h2
  have hm := le_max_right 2 (max (-a) b)
  exact ⟨max 2 (max (-a) b), by linarith [le_max_left 2 (max (-a) b)],
    fun q hq z hzq t ht => ha t (by linarith [le_max_left (-a) b]) q hq z hzq,
    fun q hq z hzq t ht => hb t (by linarith [le_max_right (-a) b]) q hq z hzq⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] in
/-- The integral along a line that is changed between the times zero and one. -/
theorem integral_onLine_changed (hC : IsFlowCollar E H C) (hC' : IsFlowCollar E H' C')
    (hl : Manifold.IsSmoothForm (𝓡 3) l) {T : ℝ} (hT : 1 < T) {z z' : X}
    (h0 : ∀ t ≤ 0, C' (z, t) = C (z, t)) (h1 : ∀ t ≥ 1, C' (z, t) = C (z', t))
    (hbot : ∀ t ≤ -T, onLine H C l z t = 0) (htop : ∀ t ≥ T, onLine H C l z' t = 0) :
    ∫ t, onLine H' C' l z t = (∫ t in -T..0, onLine H C l z t) +
      (∫ t in 0..1, onLine H' C' l z t) + ∫ t in 1..T, onLine H C l z' t := by
  have hlow : ∀ t < 0, onLine H' C' l z t = onLine H C l z t := fun t ht =>
    hC.onLine_eq hC' ((eventually_lt_nhds ht).mono fun s hs => h0 s hs.le)
  have hhigh : ∀ t > 1, onLine H' C' l z t = onLine H C l z' t := fun t ht =>
    hC.onLine_eq hC' ((eventually_gt_nhds ht).mono fun s hs => h1 s hs.le)
  have hc : Continuous (onLine H' C' l z) :=
    (hC'.continuous_onLine hl).comp (continuous_const.prodMk continuous_id)
  have hi : ∀ a b, IntervalIntegrable (onLine H' C' l z) volume a b := hc.intervalIntegrable
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -T) (b := T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-T) 1) (hi 1 T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-T) 0) (hi 0 1)]
  · congr 1
    · congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht hm
      rw [uIoc_of_le (by linarith)] at hm
      exact hlow t (lt_of_le_of_ne hm.2 ht)
    · refine intervalIntegral.integral_congr_ae (.of_forall fun t hm => ?_)
      rw [uIoc_of_le hT.le] at hm
      exact hhigh t hm.1
  · intro t ht
    refine ⟨lt_of_not_ge fun h => ht ?_, le_of_not_gt fun h => ht ?_⟩
    · rw [hlow t (by linarith), hbot t h]
    · rw [hhigh t (by linarith), htop t h.le]

/-- **The least system of orbits stays the least one** under small changes of the flow. -/
theorem exists_forall_changed [CompactSpace X] (hC : IsFlowCollar E H C)
    (hH : H.HasBranchesToExtrema) (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hz : ∀ q, q ∈ H.zeros 1 ∨ q ∈ H.zeros 2 → ∀ᶠ x in 𝓝 q, l x = 0) {σ u : M.carrier → M.carrier}
    (hu : IsOrbitSystem H σ u) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ τ y, IsOrbitSystem H τ y → (∀ q ∈ H.zeros 1, ∃ t, H.flow t (y q) = u q) ∨
      (∑ q ∈ H.zeros 1, orbitIntegral H l (u q)) + δ ≤ ∑ q ∈ H.zeros 1, orbitIntegral H l (y q))
    {W : Set X} (hW : IsOpen W) (huW : ∀ q ∈ H.zeros 1, ∀ z t, C (z, t) = u q → z ∈ W)
    (hWu : ∀ q ∈ H.zeros 1, ∀ q' ∈ H.zeros 2, ∀ z ∈ W, z ∈ comingFrom C q → z ∈ goingTo C q' →
      ∃ t, C (z, t) = u q) :
    ∃ U ∈ 𝓝ˢ (diagonal X), ∃ ρ > 0, ∀ (H' : LinearZeroFlow M) (C' : X × ℝ → M.carrier) (φ : X → X),
      H'.zeros = H.zeros → IsFlowCollar E H' C' → (∀ z, ∀ t ≤ 0, C' (z, t) = C (z, t)) →
      (∀ z, ∀ t ≥ 1, C' (z, t) = C (φ z, t)) → (∀ z, (z, φ z) ∈ U) →
      (∀ z ∈ W, ∀ t, C' (z, t) = C (z, t)) →
      (∀ z, |(∫ t in 0..1, onLine H' C' l z t) - ∫ t in 0..1, onLine H C l z t| ≤ ρ) →
      ∀ τ y, IsOrbitSystem H' τ y → (∀ q ∈ H.zeros 1, ∃ t, H'.flow t (y q) = u q) ∨
        (∑ q ∈ H.zeros 1, orbitIntegral H' l (u q)) <
          ∑ q ∈ H.zeros 1, orbitIntegral H' l (y q) := by
  obtain ⟨T, hT, hbot, htop⟩ := hC.exists_time_onLine_eq_zero hH hz
  have hg := hC.continuous_onLine hl
  set F : X → ℝ := fun z => ∫ t in -T..0, onLine H C l z t
  set J : X → ℝ := fun z => ∫ t in 0..1, onLine H C l z t
  set K : X → ℝ := fun z => ∫ t in 1..T, onLine H C l z t
  have hint : ∀ a b : ℝ, Continuous fun z => ∫ t in a..b, onLine H C l z t := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg a b
  set f : X → ℝ := fun z => F z + J z + K z
  have hf : Continuous f := ((hint _ _).add (hint _ _)).add (hint _ _)
  have hcross : ∀ q ∈ H.zeros 1, ∀ q' ∈ H.zeros 2, ∀ z ∈ comingFrom C q ∩ goingTo C q', ∀ s,
      orbitIntegral H l (C (z, s)) = f z := fun q hq q' hq' z hz s => by
    rw [hC.orbitIntegral_eq, hC.integral_onLine_changed hC hl hT (fun _ _ => rfl) (fun _ _ => rfl)
      (hbot q hq z hz.1) (htop q' hq' z hz.2)]
  set η : ℝ := δ / (3 * ((H.zeros 1).card + 1)) with hη'
  have hη : 0 < η := by positivity
  -- the points near crossings
  let O : M.carrier → M.carrier → Set X := fun q q' =>
    ⋃ z₀ ∈ comingFrom C q ∩ goingTo C q', {z | |f z - f z₀| < η ∧ (z₀ ∈ W → z ∈ W)}
  have hO : ∀ q q', IsOpen (O q q') := fun q q' => isOpen_biUnion fun z₀ _ => by
    refine (isOpen_lt (hf.sub continuous_const).abs continuous_const).inter ?_
    change IsOpen {z | z₀ ∈ W → z ∈ W}
    by_cases h : z₀ ∈ W <;> simp [h, hW]
  have hOs : ∀ q q', comingFrom C q ∩ goingTo C q' ⊆ O q q' := fun q q' z hz =>
    mem_biUnion hz ⟨by simpa using hη, id⟩
  let U : Set (X × X) := {p | |K p.2 - K p.1| < η} ∩ ⋂ q ∈ H.zeros 1, ⋂ q' ∈ H.zeros 2,
    ((comingFrom C q \ O q q') ×ˢ goingTo C q')ᶜ
  have hU : IsOpen U := by
    refine (isOpen_lt (((hint _ _).comp continuous_snd).sub
      ((hint _ _).comp continuous_fst)).abs continuous_const).inter ?_
    refine isOpen_biInter_finset fun q hq => isOpen_biInter_finset fun q' hq' => ?_
    exact (((((hC.isClosed_and_eventually hH univ_mem).1 hq).1).sdiff (hO q q')).prod
      ((hC.isClosed_and_eventually hH univ_mem).2 hq').1).isOpen_compl
  have hUd : diagonal X ⊆ U := by
    rintro ⟨z, w⟩ (rfl : z = w)
    refine ⟨by simpa using hη, mem_iInter₂.2 fun q hq => mem_iInter₂.2 fun q' hq' h => ?_⟩
    exact h.1.2 (hOs q q' ⟨h.1.1, h.2⟩)
  refine ⟨U, hU.mem_nhdsSet.2 hUd, η, hη, fun H' C' φ hzer hC' h0 h1 hφ hWC hJJ τ y hy => ?_⟩
  -- the feet of the orbits and the crossings near them
  have hfoot : ∀ q ∈ H.zeros 1, ∃ z s z₀, C' (z, s) = y q ∧ z ∈ comingFrom C q ∧
      z ∈ goingTo C' (τ q) ∧ φ z ∈ goingTo C (τ q) ∧ z₀ ∈ comingFrom C q ∩ goingTo C (τ q) ∧
      |f z - f z₀| < η ∧ (z₀ ∈ W → z ∈ W) := fun q hq => by
    have hq' : q ∈ H'.zeros 1 := hzer ▸ hq
    have hτ : τ q ∈ H'.zeros 2 := hy.bijOn.mapsTo hq'
    have hbq := hy.tendsto_atBot q hq'
    have htq := hy.tendsto_atTop q hq'
    obtain ⟨⟨z, s⟩, hzs⟩ := hC'.mem_range_of_tendsto hq' le_rfl hτ le_rfl hbq htq
    rw [← hzs] at hbq htq
    have hz1 : z ∈ comingFrom C q := (hC'.tendsto_atBot_iff.1 hbq).congr'
      ((eventually_le_atBot 0).mono fun t ht => h0 z t ht)
    have hz2 : φ z ∈ goingTo C (τ q) := (hC'.tendsto_atTop_iff.1 htq).congr'
      ((eventually_ge_atTop 1).mono fun t ht => h1 z t ht)
    have hzO : z ∈ O q (τ q) := by
      by_contra h
      exact mem_iInter₂.1 (mem_iInter₂.1 (hφ z).2 q hq) (τ q) (hzer ▸ hτ) ⟨⟨hz1, h⟩, hz2⟩
    obtain ⟨z₀, hz₀, h3, h4⟩ := mem_iUnion₂.1 hzO
    exact ⟨z, s, z₀, hzs, hz1, hC'.tendsto_atTop_iff.1 htq, hz2, hz₀, h3, h4⟩
  obtain hem | ⟨q₀, hq₀⟩ := (H.zeros 1).eq_empty_or_nonempty
  · exact .inl (by simp [hem])
  have : Nonempty X := ⟨(hfoot q₀ hq₀).choose⟩
  choose! z s z₀ hzs hz1 hz2 hz3 hz₀ hfz hzW using hfoot
  have hy₀ : IsOrbitSystem H τ fun q => C (z₀ q, 0) :=
    ⟨hzer ▸ hy.bijOn, fun q hq => hC.tendsto_atBot_iff.2 (hz₀ q hq).1,
      fun q hq => hC.tendsto_atTop_iff.2 (hz₀ q hq).2⟩
  refine (hgap τ _ hy₀).imp (fun h q hq => ?_) fun h => ?_
  · obtain ⟨t, ht⟩ := h q hq
    rw [hC.flow_collar] at ht
    have hw := hzW q hq (huW q hq _ _ ht)
    have hz4 : z q ∈ goingTo C (τ q) := (hz2 q hq).congr (hWC _ hw)
    obtain ⟨r, hr⟩ := hWu q hq (τ q) (hy₀.bijOn.mapsTo hq) _ hw (hz1 q hq) hz4
    exact ⟨r - s q, by rw [← hzs q hq, hC'.flow_collar, sub_add_cancel, hWC _ hw, hr]⟩
  · have hsame : ∀ q ∈ H.zeros 1, orbitIntegral H' l (u q) = orbitIntegral H l (u q) :=
      fun q hq => by
        obtain ⟨⟨w, r⟩, hwr⟩ := hC.mem_range_of_tendsto hq le_rfl (hu.bijOn.mapsTo hq) le_rfl
          (hu.tendsto_atBot q hq) (hu.tendsto_atTop q hq)
        have hw := huW q hq w r hwr
        rw [← hwr, hC.orbitIntegral_eq, ← hWC w hw r, hC'.orbitIntegral_eq]
        exact integral_congr_ae (.of_forall fun t =>
          hC.onLine_eq hC' (.of_forall fun t => hWC w hw t))
    have hbound : ∀ q ∈ H.zeros 1,
        orbitIntegral H l (C (z₀ q, 0)) - 3 * η ≤ orbitIntegral H' l (y q) := fun q hq => by
      rw [hcross q hq (τ q) (hy₀.bijOn.mapsTo hq) _ (hz₀ q hq), ← hzs q hq, hC'.orbitIntegral_eq,
        hC.integral_onLine_changed hC' hl hT (h0 _) (h1 _) (hbot q hq _ (hz1 q hq))
          (htop _ (hy₀.bijOn.mapsTo hq) _ (hz3 q hq))]
      have e1 := abs_lt.1 (hfz q hq)
      have e2 := abs_le.1 (hJJ (z q))
      have e3 := abs_lt.1 (show |K (φ (z q)) - K (z q)| < η from (hφ (z q)).1)
      have e4 : f (z q) = F (z q) + J (z q) + K (z q) := rfl
      change _ ≤ F (z q) + _ + K (φ (z q))
      change -η ≤ _ - J (z q) ∧ _ at e2
      linarith [e1.1, e2.1, e3.1]
    rw [Finset.sum_congr rfl hsame]
    have hsum := Finset.sum_le_sum hbound
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hδ' : ((H.zeros 1).card : ℝ) * (3 * η) < δ := by
      rw [hη', show ((H.zeros 1).card : ℝ) * (3 * (δ / (3 * ((H.zeros 1).card + 1)))) =
        δ * ((H.zeros 1).card / ((H.zeros 1).card + 1)) by field_simp]
      exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (lt_add_one _))
    linarith

end IsFlowCollar

end FurtherProofs.TautFoliation

end

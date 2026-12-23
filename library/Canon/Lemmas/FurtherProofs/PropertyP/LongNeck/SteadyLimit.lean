/-
Gauge transformations between connections with limits on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GaugeSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteadyEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGauge

/-!
# Limits of gauge transformations on a product end

On a product end let two connections tend to transforms of the same connection of the slices, which
has no parallel functions.  Then a gauge transformation which carries the first connection to the
second one is close to one which does not depend on the time, and this carries the first limit to
the second one.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_norm_sub_le_half`
* `FurtherProofs.PropertyP.IsProductEnd.exists_gaugeGroup_eq`: late on the end the transformation
  is made independent of the time.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y} {x : Fin 3 → N → ℍ[ℝ]}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] in
/-- The failure of `v` to carry one transform of `x` to another one. -/
private theorem defect_mul_mul_inv {w w' v : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup J pairTwist)
    (hw' : w' ∈ gaugeGroup J pairTwist) (hv : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ v) (i : Fin 3) (y : N) :
    defect f x x (w * (v * fun y => (w' y)⁻¹)) i y = w y *
      (defect f (gaugeTransform f w x) (gaugeTransform f w' x) v i y * (w' y)⁻¹) := by
  have h1 := (inv_mem_gaugeGroup hw').1 y
  have h2 : defect f x x (fun y => w y * (v y * (w' y)⁻¹)) i y = _ :=
    defect_mul (B := gaugeTransform f w x) (hw.1.mdifferentiableAt (by simp))
      ((contMDiffAt_mul (hv y) h1).mdifferentiableAt (by simp)) i
  refine h2.trans ?_
  rw [defect_gaugeTransform (ne_zero_of_mem_gaugeGroup hw y), zero_mul, zero_add,
    defect_mul (B := gaugeTransform f w' x) (hv.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp)), defect_gaugeTransform_inv
      (hw'.1.mdifferentiableAt (by simp)) (ne_zero_of_mem_gaugeGroup hw' y), mul_zero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [MulAction (Fin 2 → ℤˣ) M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {a a' X X' : Fin 4 → M → ℍ[ℝ]} {v : M → ℍ[ℝ]}

/-- **Gauge transformations between connections with limits** are close to one which does not depend
on the time, and this carries the first limit to the second one. -/
theorem IsProductEnd.exists_norm_sub_le_half (h : IsProductEnd (Fin 2 → ℤˣ) f e τ R j)
    (hτ : Continuous τ) (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist f pairTwist) (hx : IsConnection J pairTwist x)
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) →
      IsTwisted pairTwist h → (∀ i y, covDeriv f x h i y = 0) → h = 0)
    {w w' : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup J pairTwist) (hw' : w' ∈ gaugeGroup J pairTwist)
    (ha : IsConnection I pairTwist a) (ha' : IsConnection I pairTwist a')
    (hX : IsConnection I pairTwist X) (hX' : IsConnection I pairTwist X')
    (hXx : ∀ t, 1 ≤ t → IsConstantAt R j X (gaugeTransform f w x) t)
    (hXx' : ∀ t, 1 ≤ t → IsConstantAt R j X' (gaugeTransform f w' x) t)
    (haX : MemLp ({y | 0 < τ y}.indicator (toForm (a - X))) 2 (frameVolume e))
    (haX' : MemLp ({y | 0 < τ y}.indicator (toForm (a' - X'))) 2 (frameVolume e)) {m m' : ℝ}
    (hm : ∀ z, 0 < τ z → ‖toForm (a - X) z‖ ≤ m) (hm' : ∀ z, 0 < τ z → ‖toForm (a' - X') z‖ ≤ m')
    (hv : v ∈ gaugeGroup I pairTwist) (hva : gaugeTransform e v a = a') :
    ∃ u ∈ gaugeGroup J pairTwist,
      gaugeTransform f u (gaugeTransform f w x) = gaugeTransform f w' x ∧
        ∃ T, ∀ t ≥ T, ∀ y, ‖v (j (t, y)) - u y‖ ≤ 1 / 2 := by
  have hwx := fun {w : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup J pairTwist) => hx.gaugeTransform ht hf hw
  obtain ⟨K, hK⟩ := h.exists_norm_frameDeriv_slice_le hf (fun i => (hwx hw i).1.continuous)
    (fun i => (hwx hw' i).1.continuous) hXx hXx' hm hm' hv hva
  set u₀ : N → ℍ[ℝ] := (fun y => (w y)⁻¹) * w' with hu₀
  have hu₀' : u₀ ∈ gaugeGroup J pairTwist := mul_mem (inv_mem_gaugeGroup hw) hw'
  obtain ⟨K', hK'⟩ : ∃ K', ∀ i y, ‖frameDeriv f i u₀ y‖ ≤ K' := by
    choose C hC using fun i => isCompact_univ.exists_bound_of_continuousOn (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn hf i) hu₀'.1).continuous.continuousOn
    exact ⟨∑ i, |C i|, fun i y => ((hC i y (mem_univ y)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩
  obtain ⟨δ, hδ, hδg⟩ := exists_norm_le_of_eLpNorm_le hf (K + K') one_half_pos
  obtain ⟨ε, hε, hεs⟩ := exists_sign_eLpNorm_sub_le hf ht hx h0 (half_pos hδ)
  obtain ⟨δ', r, hδ', hr, hrv⟩ := h.exists_eLpNorm_sub_le hτ hf he ht hx h0 hw hw' ha ha' hX hX' hXx
    hXx' haX haX' (half_pos hδ)
  obtain ⟨t₀, ht₀, hFt⟩ := h.exists_slice_eLpNorm_le hτ.measurable hf he (haX.norm.add haX'.norm) r
    hε
  have hvt : ∀ t, r ≤ t → (fun y => v (j (t, y))) ∈ gaugeGroup J pairTwist := fun t ht =>
    h.slice_mem_gaugeGroup hv (one_pos.trans_le (hr.trans ht))
  -- the part of `v` which does not depend on the time
  set V : N → ℍ[ℝ] := w * ((fun y => v (j (t₀, y))) * fun y => (w' y)⁻¹) with hV
  have hVg : V ∈ gaugeGroup J pairTwist :=
    mul_mem hw (mul_mem (hvt t₀ ht₀) (inv_mem_gaugeGroup hw'))
  obtain ⟨s, hs, hs0, hs1, hsV⟩ := hεs V hVg fun i => by
    refine le_trans (eLpNorm_mono fun y => ?_) hFt
    have h1 : 0 < t₀ := one_pos.trans_le (hr.trans ht₀)
    have h2 : j (t₀, y) ∈ {y | 0 < τ y} := h1.trans_eq (h.height (t₀, y) h1).symm
    have h3 := (h.norm_defect_le (a := a) (a' := a') hf h1 (hXx t₀ (hr.trans ht₀))
      (hXx' t₀ (hr.trans ht₀)) (y := y) (hv.1.mdifferentiableAt (by simp)) (hv.2.1 _)).2 i
    rw [errorSize, hva, sub_self, show toForm (0 : Fin 4 → M → ℍ[ℝ]) (j (t₀, y)) = 0 from rfl,
      norm_zero, zero_add] at h3
    rw [hV, defect_mul_mul_inv hw hw' (hvt t₀ ht₀).1, norm_mul, norm_mul, norm_inv, hw.2.1,
      hw'.2.1, inv_one, one_mul, mul_one]
    refine (h3.trans_eq ?_).trans (le_abs_self _)
    simp [indicator_of_mem h2]
  set γ : N → ℤˣ := fun y => if 0 < (s y).re then 1 else -1 with hγ
  have hsγ : ∀ y, s y = (((γ y : ℤ) : ℝ) : ℍ[ℝ]) := fun y => by
    rcases hs1 y with h | h <;> simp [hγ, h, one_pos.not_gt]
  set u : N → ℍ[ℝ] := s * u₀ with hu
  have hus : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ u := fun y => contMDiffAt_mul (hs y) (hu₀'.1 y)
  have hs1' : ∀ y, ‖s y‖ = 1 := fun y => by rcases hs1 y with h | h <;> simp [h]
  have hVs : ∀ y, ‖v (j (t₀, y)) - u y‖ = ‖(V - s) y‖ := fun y => by
    have h1 : (V - s) y = w y * (v (j (t₀, y)) - u y) * (w' y)⁻¹ := by
      have h2 : u y = (w y)⁻¹ * (s y * w' y) := by
        rcases hs1 y with h | h <;> simp [hu, hu₀, h]
      rw [h2, mul_sub, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hw y), sub_mul,
        mul_inv_cancel_right₀ (ne_zero_of_mem_gaugeGroup hw' y)]
      simp [hV, mul_assoc]
    rw [h1, norm_mul, norm_mul, norm_inv, hw.2.1, hw'.2.1, inv_one, one_mul, mul_one]
  have hvu : ∀ t ≥ r, ∀ y, ‖v (j (t, y)) - u y‖ ≤ 1 / 2 := fun t ht => by
    refine hδg (fun y => v (j (t, y)) - u y) ((hvt t ht).1.sub hus) (fun i y => ?_) ?_
    · have h1 := congrArg (fun L : E' →L[ℝ] ℍ[ℝ] => L (f i y)) (mfderiv_sub
        ((hvt t ht).1.mdifferentiable (by simp) y) (hus.mdifferentiable (by simp) y))
      refine (congrArg norm h1).trans_le ((norm_sub_le _ _).trans (add_le_add
        (hK t (hr.trans ht) i y) (le_trans (le_of_eq ?_) (hK' i y))))
      have h2 : frameDeriv f i u y = s y * frameDeriv f i u₀ y := by
        refine (frameDeriv_fun_mul f i (hs.mdifferentiable (by simp) y)
          (hu₀'.1.mdifferentiable (by simp) y)).trans ?_
        rw [hs0]
        simp
      refine (congrArg norm h2).trans ?_
      rw [norm_mul, hs1', one_mul]
    · have h1 := hrv (max t t₀ + 1) (by linarith [le_max_left t t₀]) v
        (fun z _ => ⟨hv.1 z, hv.2.1 z, fun g => hv.2.2 g z⟩) (by
          rw [hva, sub_self]
          exact eLpNorm_zero.trans_le zero_le) t₀ ⟨ht₀, by linarith [le_max_right t t₀]⟩ t
        ⟨ht, by linarith [le_max_left t t₀]⟩
      have h2 := (eLpNorm_congr_norm_ae (μ := frameVolume f) (p := 2)
        (ae_of_all _ hVs)).trans_le hsV
      have h3 : (fun y => v (j (t, y)) - u y) =
          (fun y => v (j (t, y)) - v (j (t₀, y))) + fun y => v (j (t₀, y)) - u y := by
        funext y
        simp
      rw [h3, ← add_halves δ, ENNReal.coe_add]
      exact (eLpNorm_add_le ((hvt t ht).1.sub (hvt t₀ ht₀).1).continuous.aestronglyMeasurable
        ((hvt t₀ ht₀).1.sub hus).continuous.aestronglyMeasurable
        one_le_two).trans (add_le_add h1 h2)
  have hγ' : γ ∈ signFunctions N := by
    refine ⟨?_, fun g y => ?_⟩
    · refine (IsLocallyConstant.iff_eventually_eq _).2 (fun y => ?_) |>.continuous
      have h1 : s y ≠ -s y := by rcases hs1 y with h | h <;> norm_num [h, Quaternion.ext_iff]
      filter_upwards [hs.continuous.continuousAt.eventually_ne h1] with z hz
      have h2 : s z = s y := by
        rcases hs1 z with h | h <;> rcases hs1 y with h' | h' <;> rw [h, h'] at hz ⊢ <;> simp at hz
      simp only [hγ, h2]
    · have h1 : ∀ y, (0 < (s y).re ↔ 0 < (V y).re) := fun y => by
        have h2 := (hVs y).symm.trans_le (hvu t₀ ht₀ y)
        obtain ⟨h3, h4⟩ := abs_le.1 ((abs_re_le_norm _).trans h2)
        rcases hs1 y with h | h <;> simp [h, one_pos.not_gt] at h3 h4 ⊢ <;> linarith
      simp only [hγ, h1, (isTwisted_of_mem_gaugeGroup ht hVg).re_smul ht.ne_zero g y]
  have hu' : u = fun y => ((γ y : ℤ) : ℝ) • u₀ y := funext fun y => by
    rw [← Quaternion.coe_mul_eq_smul, ← hsγ]
    rfl
  refine ⟨u, hu' ▸ sign_smul_mem_gaugeGroup hγ' hu₀', ?_, r, hvu⟩
  rw [hu', gaugeTransform_sign_smul hγ'.1, ← gaugeTransform_mul (hw.1.mdifferentiable (by simp))
    (hu₀'.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup hw)]
  congr 1
  funext y
  simp [hu₀, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hw y)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E']
  [IsManifold J ∞ N] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] in
/-- **A gauge transformation which is close to one without time** late on the end is close to one
which does not depend on the time there. -/
theorem IsProductEnd.exists_gaugeGroup_eq (h : IsProductEnd (Fin 2 → ℤˣ) f e τ R j)
    (hτ : Continuous τ) (ht : IsTwist e pairTwist) (ht' : IsTwist f pairTwist)
    (hv : v ∈ gaugeGroup I pairTwist) {u : N → ℍ[ℝ]} (hu : u ∈ gaugeGroup J pairTwist) {T : ℝ}
    (hT : ∀ t ≥ T, ∀ y, ‖v (j (t, y)) - u y‖ ≤ 1 / 2) :
    ∃ v' ∈ gaugeGroup I pairTwist, (∀ z, ‖v' z - v z‖ ≤ 1) ∧
      ∃ T', ∀ t ≥ T', ∀ y, v' (j (t, y)) = u y := by
  set a := max T 0 with ha
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ)
    (isClosed_Iic (a := a)) (isClosed_Ici (a := a + 1)) (Iic_disjoint_Ici.2 (by linarith))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  have hvt := isTwisted_of_mem_gaugeGroup ht hv
  obtain ⟨F, hFt, hF0, hF⟩ := h.isProductPart.exists_isTwisted (q := pairTwist)
    (w := fun p => χ p.1 • (u p.2 - v (j p))) (fun p hp => (χ.contMDiff.comp
      contMDiff_fst).contMDiffAt.smul ((hu.1.comp contMDiff_snd).contMDiffAt.sub
        ((hv.1 _).comp p (h.contMDiffAt hp)))) fun t hts g y => by
      simp only [h.smul g t y hts, hvt g, isTwisted_of_mem_gaugeGroup ht' hu g y]
      simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  have hFs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ F := fun z => by
    rcases lt_or_ge 0 (τ z) with hz | hz
    · obtain ⟨y, hy⟩ := h.exists_eq hz
      exact hy ▸ (hF (τ z, y) hz).2
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hτ.continuousAt.eventually (hχ0 _ (hz.trans (le_max_right _ _)))] with z' hz'
      by_cases hz1 : 0 < τ z'
      · obtain ⟨y, hy⟩ := h.exists_eq hz1
        rw [← hy, (hF (τ z', y) hz1).1, hz', zero_smul]
      · exact hF0 z' hz1
  have hFn : ∀ z, ‖F z‖ ≤ 1 / 2 := fun z => by
    by_cases hz : 0 < τ z
    · obtain ⟨y, hy⟩ := h.exists_eq hz
      rw [← hy, (hF (τ z, y) hz).1, norm_smul, norm_sub_rev]
      rcases le_or_gt T (τ z) with h1 | h1
      · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hT _ h1 y)
        rw [Real.norm_of_nonneg (hχ _).1]
        exact (hχ _).2
      · rw [(hχ0 _ (h1.le.trans (le_max_left _ _))).self_of_nhds, norm_zero, zero_mul]
        norm_num
    · rw [hF0 z hz, norm_zero]
      norm_num
  have hva : ∀ z, |1 - ‖v z + F z‖| ≤ ‖F z‖ := fun z => by
    have h1 := abs_norm_sub_norm_le (v z) (v z + F z)
    rwa [hv.2.1, sub_add_cancel_left, norm_neg] at h1
  have hva0 : ∀ z, v z + F z ≠ 0 := fun z hz => by
    have h1 := (hva z).trans (hFn z)
    rw [hz, norm_zero] at h1
    norm_num at h1
  refine ⟨_, normalise_mem_gaugeGroup ht (hv.1.add hFs) hva0 fun g z => ?_, fun z => ?_, a + 1,
    fun t hat y => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, hvt g, hFt g, mul_add, add_mul]
  · have h1 : ‖‖v z + F z‖⁻¹ • (v z + F z) - (v z + F z)‖ = |1 - ‖v z + F z‖| := by
      have h2 : ‖v z + F z‖⁻¹ • (v z + F z) - (v z + F z) =
          (‖v z + F z‖⁻¹ - 1) • (v z + F z) := by rw [sub_smul, one_smul]
      rw [h2, norm_smul, Real.norm_eq_abs, ← abs_norm (v z + F z), ← abs_mul, abs_norm, sub_mul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hva0 z)), one_mul]
    have h2 := norm_sub_le_norm_sub_add_norm_sub (‖v z + F z‖⁻¹ • (v z + F z)) (v z + F z) (v z)
    rw [h1, add_sub_cancel_left] at h2
    exact h2.trans (by linarith [hva z, hFn z])
  · have ht0 : 0 < t := by linarith [le_max_right T 0]
    have h1 : (v + F) (j (t, y)) = u y := by
      rw [Pi.add_apply, (hF (t, y) ht0).1, (hχ1 t hat).self_of_nhds, one_smul, add_sub_cancel]
    simp only [h1, hu.2.1, inv_one, one_smul]

end FurtherProofs.PropertyP

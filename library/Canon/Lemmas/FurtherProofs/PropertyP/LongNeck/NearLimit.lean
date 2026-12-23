/-
Connections near each other have the same limit on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlowNeckEnds

/-!
# Limits of connections near each other

If the difference of two connections is square integrable on a product end, then it is small on
certain late slices.  So the connections have the same limit there.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isGaugeEquivalent_of_isNear`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {s : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- An integrable function is small at certain late times. -/
private theorem exists_gt_norm_lt {F : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0)) {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℝ} (ha : 0 ≤ a) : ∃ t > a, ‖F t‖ < ρ := by
  by_contra! h
  refine (hF.measure_norm_ge_lt_top hρ).not_ge ?_
  rw [← Real.volume_Ioi (a := a), ← Measure.restrict_eq_self volume (Ioi_subset_Ioi ha)]
  exact measure_mono h

/-- **Connections near each other** have the same limit on a product end. -/
theorem IsProductEnd.isGaugeEquivalent_of_isNear (h : IsProductEnd G f e s R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hs : Measurable s) {A B : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hB : IsConnection I q B) (hAB : IsNear e A B) {X Y : Fin 3 → N → ℍ[ℝ]}
    (hX : IsConnection J q X) (hY : IsConnection J q Y) (hAX : IsAsymptotic q hf R j A X)
    (hBY : IsAsymptotic q hf R j B Y) : IsGaugeEquivalent f q X Y := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨ρ, hρ, hρ0⟩ := (((eventually_isGaugeEquivalent_of_near hf ht' hX hY).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨a, ha0, ha⟩ := hAX ρ hρ0
  obtain ⟨b, hb0, hb⟩ := hBY ρ hρ0
  have h1 := (h.setIntegral_eq hf he measurableSet_Ioi subset_rfl hs
    (hAB.memLp_two.integrable_norm_pow two_ne_zero).integrableOn).1.integral_prod_left
  obtain ⟨t, hta, htρ⟩ := exists_gt_norm_lt h1 hρ0 (a := max a b) (ha0.le.trans (le_max_left _ _))
  have ht0 : 0 < t := ha0.trans ((le_max_left _ _).trans_lt hta)
  obtain ⟨v, hv, hvX⟩ := (ha t ((le_max_left _ _).trans hta.le)).exists_gauge
  obtain ⟨w, hw, hwY⟩ := (hb t ((le_max_right _ _).trans hta.le)).exists_gauge
  have h2 := fun {A} (hA : IsConnection I q A) =>
    (h.isConnectionPath he ht ht' hA (φ := fun _ => t) contDiff_const fun _ => ht0).isConnection 0
  have hc : Continuous fun y => ‖toForm (A - B) (j (t, y))‖ ^ 2 :=
    (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ((hA.sub hB) i).1.continuous)).comp
      (j.continuousOn.comp_continuous (.prodMk_right t) fun y =>
        h.mem_source (p := (t, y)) ht0)).norm.pow 2
  refine hρ _ _ v w (h2 hA) (h2 hB) hv hw hvX hwY
    (le_trans (integral_mono_of_nonneg (.of_forall fun y => by positivity)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun y => ?_))
      ((le_abs_self _).trans htρ.le))
  dsimp only
  rw [← h.isProductPart.norm_toForm_productForm, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_succ (n := 3)]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_congr rfl fun i _ => ?_).le
  simp [productForm, toForm, smul_sub, Finset.sum_sub_distrib]

end FurtherProofs.PropertyP

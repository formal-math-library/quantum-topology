/-
Connections which are changed on a compact set lose an integral charge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Cut

/-!
# The loss of charge

Two connections which differ by a gauge transformation off a compact set have charges which differ
by an integer, whatever their limits on the ends are.  If energy is cut off on this set and the
self-dual curvature is small there, then the integer is positive.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_int_integral_chargeDensity_sub`: the
  difference of the charges.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsCut.exists_int_energy_le`: the energy which is
  cut off.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Filter MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {u : M → ℍ[ℝ]} {Z : Set M}

/-- **Connections which differ by a gauge transformation off a compact set** have charges which
differ by an integer. -/
theorem exists_int_integral_chargeDensity_sub (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hZ : IsCompact Z)
    (hu : ∀ x ∉ Z, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ B x = F.gaugeTransform u A x) :
    Integrable (fun x => F.chargeDensity A x - F.chargeDensity B x) T.volume ∧
      ∃ k : ℤ, ∫ x, (F.chargeDensity A x - F.chargeDensity B x) ∂T.volume =
        2 * Real.pi ^ 2 * k := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hZK⟩ := exists_compact_superset hZ
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I
    hZ.isClosed hZK
  have hv : F.IsSmooth fun x => (1 - f x) • u x := MetricBundle.isSmooth_iff.2 fun x => by
    by_cases hx : x ∈ Z
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hf1 x hx] with y hy
      rw [hy, sub_self, zero_smul, Pi.zero_apply]
    · exact (hu x hx).1.1.smul (contMDiff_const.sub f.contMDiff x)
  have hvK {x} (hx : x ∉ K) : (1 - f x) • u x = u x := by rw [hf0 x hx, sub_zero, one_smul]
  have hZ' {x} (hx : x ∉ K) : x ∉ Z := fun h => hx (interior_subset (hZK h))
  obtain ⟨w, L, hw, hL, hwL, hr, hfin⟩ := F.exists_isRegularAt hE hv hK fun x hx =>
    norm_ne_zero_iff.1 (by rw [hvK hx, (hu x (hZ' hx)).1.2]; exact one_ne_zero)
  have hS := hL.union hK
  have hwu {x} (hx : x ∉ L ∪ K) : w x = u x :=
    (hwL x fun h => hx (.inl h)).1.trans (hvK fun h => hx (.inr h))
  obtain ⟨C, hC, hCL, hiC, hsum⟩ := exists_isConnection_charge_sub hE hA hw hr hfin hS
    fun x hx => by rw [hwu hx, (hu x (hZ' fun h => hx (.inr h))).1.2]
  obtain ⟨hi, h0⟩ := integral_chargeDensity_sub_eq_zero hC hB (HasCompactSupport.intro hS
    fun x hx => by
      rw [hCL x hx, (hu x (hZ' fun h => hx (.inr h))).2, sub_eq_zero]
      refine gaugeTransform_congr ?_
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hwu hy, (hu y (hZ' fun h => hy (.inr h))).1.2, inv_one, one_smul])
  have h1 (x) : F.chargeDensity A x - F.chargeDensity B x =
      -((F.chargeDensity C x - F.chargeDensity A x) +
        (F.chargeDensity B x - F.chargeDensity C x)) := by ring
  simp only [h1]
  refine ⟨(hiC.add hi).neg, -∑ p ∈ hfin.toFinset,
    (SignType.sign (PropertyP.quaternionBasis.det fun l => F.deriv l w p) : ℤ), ?_⟩
  rw [integral_neg, integral_add hiC hi, hsum, h0]
  push_cast
  ring

/-- **The energy which is cut off** on a compact set, up to the self-dual curvature, is an integral
charge. -/
theorem IsCut.exists_int_energy_le {D : (M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → M → ℝ≥0∞}
    {V : Type*} [NormedAddCommGroup V] {Φ : (M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → M → V}
    {η : ℝ≥0∞} (h : F.IsCut D Φ A B Z η) (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hZ : IsCompact Z) : ∃ k : ℤ,
      ∫ x, (F.chargeDensity A x - F.chargeDensity B x) ∂T.volume = 2 * Real.pi ^ 2 * k ∧
      ∫ x in Z, F.energyDensity A x ∂T.volume ≤
        ∫ x in Z, ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 ∂T.volume + 4 * Real.pi ^ 2 * k +
          2 * ∫ x in Z, F.energyDensity B x ∂T.volume := by
  obtain ⟨u, hu⟩ := h.exists_gauge
  obtain ⟨hi, k, hk⟩ := exists_int_integral_chargeDensity_sub hE hA h.isConnection hZ hu
  refine ⟨k, hk, ?_⟩
  have hc {C : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hC : F.IsConnection C) :
      IntegrableOn (F.chargeDensity C) Z T.volume :=
    (continuous_chargeDensity hC).continuousOn.integrableOn_compact hZ
  have he {C : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hC : F.IsConnection C) :
      IntegrableOn (F.energyDensity C) Z T.volume :=
    (continuous_energyDensity hC).continuousOn.integrableOn_compact hZ
  have hB := h.isConnection
  have h1 : ∫ x in Z, F.chargeDensity A x ∂T.volume = 2 * Real.pi ^ 2 * k +
      ∫ x in Z, F.chargeDensity B x ∂T.volume := by
    rw [← sub_eq_iff_eq_add, ← integral_sub (hc hA) (hc hB), ← hk]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    obtain ⟨v, hv, h1⟩ := h.exists_curvature_eq hA hx
    simp only [chargeDensity, h1, PropertyP.inner_conj hv, sub_self]
  have h2 : ∫ x in Z, F.chargeDensity B x ∂T.volume ≤ ∫ x in Z, F.energyDensity B x ∂T.volume :=
    setIntegral_mono (hc hB) (he hB) fun x => (le_abs_self _).trans (F.abs_chargeDensity_le B x)
  have h3 : ∫ x in Z, F.energyDensity A x ∂T.volume =
      ∫ x in Z, ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 ∂T.volume +
        2 * ∫ x in Z, F.chargeDensity A x ∂T.volume := by
    have h4 : IntegrableOn (fun x => ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2) Z T.volume := by
      refine (Integrable.sub (he hA) ((hc hA).const_mul 2)).congr (ae_of_all _ fun x => ?_)
      rw [Pi.sub_apply, F.energyDensity_eq, add_sub_cancel_right]
    rw [← integral_const_mul, ← integral_add h4 ((hc hA).const_mul 2)]
    exact integral_congr_ae (ae_of_all _ fun x => F.energyDensity_eq A x)
  linarith

end FurtherProofs.InstantonKnot.QuaternionBundle

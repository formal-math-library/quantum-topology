/-
Solutions on a piece of a cylinder which are near a connection of the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceMean

/-!
# Solutions near a connection of the slice

On a piece of the cylinder over a closed three-orbifold let a solution be near a connection which
does not depend on the time.  Then it has little energy away from the ends of this piece, however
long the piece is.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_integral_sliceEnergy_le`: the bound of the energy.
-/

open scoped Quaternion
open Set MeasureTheory
open FurtherProofs.InstantonKnot (norm_tailForm_le pathForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : ℝ × N → FormSpace} {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- In some slice the energy is at most its integral over an interval of length one. -/
private theorem QuaternionBundle.IsConnection.exists_sliceEnergy_le
    (hA : F.cylinder.IsConnection A) (a : ℝ) :
    ∃ s ∈ Icc a (a + 1), F.sliceEnergy A s ≤ ∫ t in a..(a + 1), F.sliceEnergy A t := by
  obtain ⟨s, hs, h⟩ := exists_le_setAverage (μ := volume) (s := Icc a (a + 1)) (by simp) (by simp)
    hA.continuous_sliceEnergy.integrableOn_Icc
  refine ⟨s, hs, h.trans_eq ?_⟩
  rw [setAverage_eq, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  simp

variable [T2Space N]

/-- **Solutions near a connection which does not depend on the time** have little energy. -/
theorem SliceTerm.exists_integral_sliceEnergy_le (S : SliceTerm F) (hB : F.IsConnection B) :
    ∃ K : ℝ, ∀ ⦃A : ℝ × N → FormSpace⦄ ⦃a b δ C : ℝ⦄, 0 < δ → δ ≤ 1 → a + 2 ≤ b →
      S.IsSolutionOn (Icc a b) A →
      (∀ t ∈ Icc a b, ∀ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ≤ δ) →
      ∫ t in a..(a + 1), F.sliceEnergy A t ≤ C → ∫ t in (b - 1)..b, F.sliceEnergy A t ≤ C →
        ∫ t in (a + 1)..(b - 1), F.sliceEnergy A t ≤ K * (1 + C) * δ := by
  have hB' := hB.path.isConnection_pathForm
  obtain ⟨K, hK0, hK⟩ := hB.exists_energyDensity_pathForm_le
  set V := T.volume.real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨2 * (V * (3 * (K + 2 * S.bound + 1)) + 3 * V + S.bound * V) + 6,
    fun A a b δ C hδ hδ1 hab hA hAB ha hb => ?_⟩
  have hC : 0 ≤ C := (intervalIntegral.integral_nonneg (by linarith)
    fun t _ => F.sliceEnergy_nonneg A t).trans ha
  set Φ : ℝ → ℝ := fun t => ∫ y, F.cylinder.transgression (pathForm fun _ => B) A (t, y) 0 ∂T.volume
  -- the flux through the slices with little energy
  have hΦ (t : ℝ) (ht : t ∈ Icc a b) (h : F.sliceEnergy A t ≤ C) :
      |Φ t| ≤ (V * (3 * (K + 2 * S.bound + 1)) + 3 * V + 3 * C) * δ := by
    have h1 := S.abs_integral_transgression_le hA.isConnection hB (inv_pos.2 hδ)
      (fun y => (hK (t, y)).2) (hAB t ht) (hA.selfDualCurvature_add t ht)
    have h2 : ∫ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 ∂T.volume ≤ V * δ ^ 2 := by
      refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := δ ^ 2)
        (.of_forall fun y => ?_)).trans_eq (mul_comm _ _))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hAB t ht y) 2
    have h3 : δ⁻¹ * ∫ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 ∂T.volume ≤ V * δ := by
      refine (mul_le_mul_of_nonneg_left h2 (inv_pos.2 hδ).le).trans_eq ?_
      field_simp
    have h4 : (∫ y, ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 ∂T.volume) / δ⁻¹ ≤
        C * δ := by
      rw [div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right h hδ.le
    have h5 : δ ^ 3 ≤ δ := by
      nlinarith [pow_le_one₀ hδ.le hδ1 (n := 2)]
    refine h1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h5 hV]
  -- the function of the slice term
  have hf (t : ℝ) (ht : t ∈ Icc a b) :
      |S.function (timeSlice A t) - S.function B| ≤ S.bound * δ * V := by
    have h1 := hA.isConnection.isConnectionPath_timeSlice.isConnection t
    have h2 := SliceTerm.abs_function_sub_le (S := S) hB (h1.sub hB) (d := δ) fun y => ?_
    · rwa [add_sub_cancel] at h2
    · exact (norm_tailForm_le (A (t, y) - pathForm (fun _ => B) (t, y))).trans (hAB t ht y)
  obtain ⟨s, hs, hsE⟩ := hA.isConnection.exists_sliceEnergy_le a
  obtain ⟨t, ht, htE⟩ := hA.isConnection.exists_sliceEnergy_le (b - 1)
  rw [sub_add_cancel] at ht htE
  have hs' : s ∈ Icc a b := ⟨hs.1, by linarith [hs.2]⟩
  have ht' : t ∈ Icc a b := ⟨by linarith [ht.1], ht.2⟩
  have hst : s ≤ t := by linarith [hs.2, ht.1]
  have hcont := hA.isConnection.continuous_sliceEnergy
  -- the energy between two such slices
  have h1 (t : ℝ) := hasDerivAt_integral_slice
    (QuaternionBundle.isSmooth_transgression hB' hA.isConnection) t
  simp only [QuaternionBundle.divergence_transgression hB' hA.isConnection, (hK _).1, sub_zero]
    at h1
  have h2 : Continuous fun t => ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t y => F.cylinder.chargeDensity A (t, y))
      (QuaternionBundle.continuous_chargeDensity hA.isConnection) isCompact_univ
  have h3 := S.integral_sum_sq_add hA.isConnection hst fun r hr =>
    hA.selfDualCurvature_add r ⟨hs'.1.trans hr.1, hr.2.trans ht'.2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (h2.intervalIntegrable s t)] at h3
  have h4 : ∫ r in (a + 1)..(b - 1), F.sliceEnergy A r ≤ ∫ r in s..t, F.sliceEnergy A r :=
    intervalIntegral.integral_mono_interval hs.2 (by linarith) ht.1
      (.of_forall fun r => F.sliceEnergy_nonneg A r) (hcont.intervalIntegrable _ _)
  have h5 := abs_le.1 (hΦ s hs' (hsE.trans ha))
  have h6 := abs_le.1 (hΦ t ht' (htE.trans hb))
  have h7 := abs_le.1 (hf s hs')
  have h8 := abs_le.1 (hf t ht')
  change (∫ r in s..t, F.sliceEnergy A r) + _ = Φ t - Φ s at h3
  have h9 : 0 ≤ (V * (3 * (K + 2 * S.bound + 1)) + 3 * V + S.bound * V) * C * δ := by positivity
  nlinarith [h5.1, h6.2, h7.2, h8.1]

end FurtherProofs.Orbifold

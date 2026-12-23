/-
Sobolev classes and the derivatives of perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Approximation

/-!
# The derivative of a perturbation and Sobolev classes

The derivative of a perturbation of the equation of anti-self-duality is a linear map of one-forms,
which is not local.  At a smooth connection it keeps the Sobolev classes.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.exists_eLpNorm_orderSize_deriv_le`: the bounds on
  compact sets.
* `FurtherProofs.InstantonKnot.Perturbation.memLoc_valueDeriv`: the classes.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The covariant derivatives of a smooth section are bounded on compact sets. -/
private theorem exists_orderSize_le {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {f : M → V} (hf : F.IsSmooth f) {K : Set M} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x ∈ K, F.orderSize m f x ≤ C := by
  induction m generalizing V with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous_norm.continuousOn
    refine ⟨C.toNNReal, fun x hx => ?_⟩
    rw [MetricBundle.orderSize_zero, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih hf
    obtain ⟨D, hD⟩ := ih (MetricBundle.isSmooth_gradient hf)
    exact ⟨C + D, fun x hx => (add_le_add ((F.enorm_le_orderSize m f x).trans (hC x hx))
      (hD x hx)).trans_eq (ENNReal.coe_add C D).symm⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace} {K : Set M}

namespace Perturbation

/-- **The derivative is bounded** on compact sets in the norms of the covariant derivatives. -/
theorem exists_eLpNorm_orderSize_deriv_le (P : Perturbation F) (hA : F.IsConnection A)
    (hK : IsCompact K) (m : ℕ) : ∃ D : ℝ≥0, ∀ a, F.IsConnection a →
      eLpNorm (F.values.orderSize m (P.deriv A a)) 2 (T.volume.restrict K) ≤
        D * eLpNorm (F.forms.orderSize m a) 2 T.volume := by
  obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
  obtain ⟨L, hL, hLK⟩ := P.exists_isCompact hK
  obtain ⟨D, hD⟩ := exists_orderSize_le hA.1 hL m
  set R : ℝ≥0 := max 1 (P.majorant.bound * D)
  have hR : 1 ≤ R := le_max_left _ _
  -- the averages of the derivatives of the connection
  set g : M → ℝ≥0∞ := L.indicator (F.forms.orderSize m A)
  have hg : Measurable g := (MetricBundle.measurable_orderSize m hA.1).indicator hL.measurableSet
  have h1 : eLpNorm g ⊤ T.volume ≤ D := by
    rw [eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ L
    · simpa [g, hx] using hD x hx
    · simp [g, hx]
  have h2 := (P.majorant.eLpNorm_le hg le_top).trans (mul_le_mul_right h1 _)
  rw [eLpNorm_exponent_top] at h2
  refine ⟨(C + 1) * R ^ m * (P.majorant.bound + 1), fun a ha => ?_⟩
  have hma := MetricBundle.measurable_orderSize m ha.1
  have h3 : ∀ᵐ x ∂T.volume.restrict K, F.values.orderSize m (P.deriv A a) x ≤
      ((C + 1) * R ^ m : ℝ≥0) * P.majorant.toFun (F.forms.orderSize m a) x := by
    filter_upwards [ae_restrict_of_ae (enorm_ae_le_eLpNormEssSup (P.majorant.toFun g) T.volume),
      ae_restrict_mem hK.measurableSet] with x hx hxK
    have h4 : P.majorant.toFun (F.forms.orderSize m A) x ≤ P.majorant.bound * D := by
      rw [hLK _ g (eqOn_indicator.symm) hxK]
      exact (enorm_eq_self _).ge.trans (hx.trans h2)
    obtain h0 | h0 := eq_or_ne (P.majorant.toFun (F.forms.orderSize m a) x) ⊤
    · rw [h0, ENNReal.mul_top]
      · exact le_top
      · have := pow_pos (zero_lt_one.trans_le hR) m
        positivity
    obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, (B : ℝ≥0∞) = P.majorant.toFun (F.forms.orderSize m a) x :=
      ⟨_, ENNReal.coe_toNNReal h0⟩
    refine (hC A a x R B hA ha hR (fun i hi him => ?_) fun i him => ?_).trans ?_
    · refine (P.majorant.mono (fun y => F.forms.orderSize_le_orderSize him) x).trans (h4.trans ?_)
      rw [← ENNReal.coe_mul, ← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.2 ((le_max_right 1 _).trans (le_self_pow₀ hR (by omega)))
    · refine (P.majorant.mono (fun y => F.forms.orderSize_le_orderSize him) x).trans ?_
      rw [← hB]
      exact le_mul_of_one_le_right zero_le (one_le_pow₀ (ENNReal.one_le_coe_iff.2 hR))
    · rw [← hB]
      norm_cast
      rw [mul_right_comm]
      gcongr
      exact le_self_add
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (g := P.majorant.toFun (F.forms.orderSize m a))
    (h3.mono fun x hx => by rwa [enorm_eq_self, enorm_eq_self]) 2).trans ?_
  rw [ENNReal.coe_mul ((C + 1) * R ^ m), mul_assoc]
  refine mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((P.majorant.eLpNorm_le hma one_le_two).trans ?_)) _
  exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _

variable [BoundarylessManifold I M] [SigmaCompactSpace M] {P : Perturbation F} {C : ℝ≥0}
  (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C)

/-- On a compact set the derivative only depends on the form on a larger one. -/
private theorem exists_eLpNorm_valueDeriv_le (hK : IsCompact K) : ∃ L, IsCompact L ∧
    ∀ f : Lp (ImaginaryForm 4) 2 T.volume, eLpNorm (P.valueDeriv hA hC f) 2 (T.volume.restrict K) ≤
      P.majorant.bound * eLpNorm f 2 (T.volume.restrict L) := by
  obtain ⟨L, hL, hLK⟩ := P.exists_isCompact hK
  have hn (S : Set M) (f : Lp (ImaginaryForm 4) 2 T.volume) : eLpNorm f 2 (T.volume.restrict S) =
      ‖LpToLpRestrictCLM M (ImaginaryForm 4) ℝ T.volume 2 S f‖ₑ := by
    rw [Lp.enorm_def]
    exact (eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ S f)).symm
  have hc : IsClosed {f : Lp (ImaginaryForm 4) 2 T.volume |
      eLpNorm (P.valueDeriv hA hC f) 2 (T.volume.restrict K) ≤
        P.majorant.bound * eLpNorm f 2 (T.volume.restrict L)} := by
    simp only [hn]
    exact isClosed_le (by fun_prop) ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (by fun_prop))
  refine ⟨L, hL, fun f => F.imaginaryForms.denseRange_jetValue.induction_on f hc fun J => ?_⟩
  refine MetricBundle.jets_induction (hc.preimage F.imaginaryForms.jetValue.continuous)
    (fun J u _ hJ => ?_) J
  have ha := QuaternionBundle.isConnection_toForm hJ.isSmooth
  set g : M → ℝ≥0∞ := L.indicator fun y => ‖toForm (u y)‖ₑ
  have hg : Measurable g := ha.1.stronglyMeasurable.enorm.indicator hL.measurableSet
  have h1 : ∀ᵐ x ∂T.volume.restrict K, ‖P.valueDeriv hA hC (F.imaginaryForms.jetValue J) x‖ₑ ≤
      ‖P.majorant.toFun g x‖ₑ := by
    filter_upwards [ae_restrict_of_ae (P.toForm_valueDeriv hA hC hJ),
      ae_restrict_mem hK.measurableSet] with x hx hxK
    rw [← toForm.enorm_map, hx, enorm_eq_self, ← hLK _ g eqOn_indicator.symm hxK]
    exact P.enorm_deriv_le x hA ha
  refine (eLpNorm_mono_enorm_ae h1).trans ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((P.majorant.eLpNorm_le hg one_le_two).trans_eq ?_))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet]
  refine congrArg _ (eLpNorm_congr_enorm_ae (ae_restrict_of_ae ?_))
  filter_upwards [hJ.fst_ae_eq] with x hx
  rw [enorm_eq_self, toForm.enorm_map]
  exact congrArg enorm hx.symm

/-- **The derivative keeps the Sobolev classes** at a smooth connection. -/
theorem memLoc_valueDeriv {f : Lp (ImaginaryForm 4) 2 T.volume} {m : ℕ}
    (hf : F.imaginaryForms.MemLoc m f) : F.imaginaryValues.MemLoc m (P.valueDeriv hA hC f) := by
  have hp := MetricBundle.isParallel_projection (F.isInvariant_imaginary.tensor T.values)
  refine MetricBundle.memLoc_of_forall_exists_seq fun K hK => ?_
  obtain ⟨L, hL, hLK⟩ := exists_eLpNorm_valueDeriv_le (P := P) hA hC hK
  obtain ⟨S, w, B, hS, hw, hwS, hB, hlim⟩ := hf.exists_seq hL
  have hwc (n : ℕ) : HasCompactSupport (w n) := hS.of_isClosed_subset (isClosed_tsupport _) (hwS n)
  choose J hJ using fun n => (hw n).exists_isJet (hwc n)
  obtain ⟨D, hD⟩ := P.exists_eLpNorm_orderSize_deriv_le hA hK m
  have ha (n : ℕ) := QuaternionBundle.isConnection_toForm (hw n)
  refine ⟨fun n x => imaginaryPart (P.deriv A (fun y => toForm (w n y)) x), D * B,
    fun n => hp.isSmooth (P.isSmooth_deriv hA (ha n)), fun n => ?_, ?_⟩
  · refine (eLpNorm_mono_enorm fun x => ?_).trans ((hD _ (ha n)).trans ?_)
    · exact hp.orderSize_le norm_imaginaryPart_le m (P.isSmooth_deriv hA (ha n)) x
    · rw [ENNReal.coe_mul]
      refine mul_le_mul_right ((eLpNorm_mono_enorm fun x => ?_).trans (hB n)) _
      exact QuaternionBundle.isParallel_toForm.orderSize_le (fun v => (toForm.norm_map v).le) m
        (hw n) x
  · have h1 (n : ℕ) : P.valueDeriv hA hC (F.imaginaryForms.jetValue (J n)) =ᵐ[T.volume]
        fun x => imaginaryPart (P.deriv A (fun y => toForm (w n y)) x) := by
      filter_upwards [P.toForm_valueDeriv hA hC (hJ n)] with x hx
      rw [← hx, imaginaryPart_toForm]
    refine ⟨fun n => ((Lp.memLp _).ae_eq (h1 n)).restrict K, (Lp.memLp _).restrict K, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => P.majorant.bound * eLpNorm (w n - ⇑f) 2 (T.volume.restrict L))
      (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top))
      (fun _ => zero_le) fun n => ?_
    refine le_of_eq_of_le (eLpNorm_congr_ae (ae_restrict_of_ae ?_))
      ((hLK (F.imaginaryForms.jetValue (J n) - f)).trans_eq (congrArg _ (eLpNorm_congr_ae
        (ae_restrict_of_ae ?_))))
    · rw [map_sub]
      filter_upwards [h1 n, Lp.coeFn_sub (P.valueDeriv hA hC (F.imaginaryForms.jetValue (J n)))
        (P.valueDeriv hA hC f)] with x h2 h3
      rw [h3, Pi.sub_apply, Pi.sub_apply, h2]
    · filter_upwards [(hJ n).fst_ae_eq, Lp.coeFn_sub (F.imaginaryForms.jetValue (J n)) f]
        with x h2 h3
      rw [h3, Pi.sub_apply, Pi.sub_apply]
      exact congrArg (· - f x) h2

end Perturbation

end FurtherProofs.InstantonKnot

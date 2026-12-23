/-
The values of a slice term at connections which are close to the limits with a weight.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Slice terms near their zeros

Let a perturbation be a term of the slices far out which vanishes there at a connection `A₀`.  If
the difference of `A` and `A₀` is square integrable with the weight `exp (δ τ)`, then so is the
value of the perturbation at `A`.

## Main result

* `FurtherProofs.PropertyP.Perturbation.IsLocalOver.memLp_exp_smul`
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ} {P : Perturbation (I := I) e q}
  {A A₀ : Fin 4 → M → ℍ[ℝ]}

/-- The values of a perturbation at two connections. -/
theorem Perturbation.formSize_toFun_sub_le (P : Perturbation (I := I) e q)
    (hA₀ : IsConnection I q A₀) (hA : IsConnection I q A) (x : M) :
    formSize (P.toFun A - P.toFun A₀) x ≤ (1 + P.majorant.toFun (formSize (A - A₀)) x) *
      P.majorant.toFun (formSize (A - A₀)) x := by
  have h1 := P.formSize_sub_le x hA₀ (hA.sub hA₀)
  have h2 := P.formSize_deriv_le x hA₀ (hA.sub hA₀)
  rw [add_sub_cancel] at h1
  have h3 := (formSize_add_le (P.toFun A - P.toFun A₀ - P.deriv A₀ (A - A₀))
    (P.deriv A₀ (A - A₀)) x).trans (add_le_add h1 h2)
  rw [sub_add_cancel] at h3
  exact h3.trans_eq (by ring)

/-- **The values of a slice term near one of its zeros** are square integrable with a weight. -/
theorem Perturbation.IsLocalOver.memLp_exp_smul {r : ℝ} (hP : P.IsLocalOver fun x => max r (τ x))
    (he : IsLocalFrameOn I E ∞ e univ) (hτ : IsExhaustion e τ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hA₀ : IsConnection I q A₀) (hA : IsConnection I q A)
    (h0 : ∃ T, ∀ i x, T < τ x → P.toFun A₀ i x = 0) {K : ℝ≥0}
    (hK : ∀ x, ‖toForm (A - A₀) x‖ ≤ K)
    (h2 : MemLp (fun x => Real.exp (δ * τ x) • toForm (A - A₀) x) 2 (frameVolume e)) :
    MemLp (fun x => Real.exp (δ * τ x) • selfDualForm (P.toFun A) x) 2 (frameVolume e) := by
  obtain ⟨T, hT⟩ := h0
  set s := max r T
  have hc : Continuous fun x => Real.exp (δ * τ x) := by
    have := hτ.contMDiff.continuous
    fun_prop
  set a := A - A₀
  have ha : IsConnection I q a := hA.sub hA₀
  have hac : Measurable (formSize a) :=
    Finset.measurable_fun_sum _ fun i _ => (ha i).1.continuous.enorm.measurable
  set w : M → FormSpace := fun x => Real.exp (δ * τ x) • toForm a x
  have hwa : ∀ x, formSize (components w) x = ENNReal.ofReal (Real.exp (δ * τ x)) * formSize a x :=
    fun x => by
      rw [formSize, formSize, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show ‖Real.exp (δ * τ x) • a i x‖ₑ = _
      rw [enorm_smul, Real.enorm_of_nonneg (Real.exp_pos _).le]
  have hwm : Measurable (formSize (components w)) := by
    rw [funext hwa]
    exact hc.measurable.ennreal_ofReal.mul hac
  set B : ℝ≥0 := P.majorant.bound * (4 * K)
  have hB : ∀ᵐ x ∂frameVolume e, P.majorant.toFun (formSize a) x ≤ B := by
    have h3 : eLpNorm (P.majorant.toFun (formSize a)) ∞ (frameVolume e) ≤ B := by
      refine (P.majorant.eLpNorm_le hac le_top).trans ?_
      rw [ENNReal.coe_mul]
      refine mul_le_mul_right (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => ?_)) _
      refine (formSize_components_le (toForm a) x).trans ?_
      rw [ENNReal.coe_mul]
      refine mul_le_mul_right ?_ _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_of_le_toReal (hK x)
    filter_upwards [ae_le_eLpNormEssSup (μ := frameVolume e)
      (f := P.majorant.toFun (formSize a))] with x h4
    exact h4.trans h3
  have hfar : ∀ x, s < τ x → P.majorant.toFun (formSize (components w)) x =
      ENNReal.ofReal (Real.exp (δ * τ x)) * P.majorant.toFun (formSize a) x := fun x hx => by
    have h3 : r < τ x := (le_max_left _ _).trans_lt hx
    rw [hP _ (fun y => (Real.exp (δ * τ x)).toNNReal * formSize a y) x fun y hy => ?_,
      P.majorant.smul _ hac]
    · rfl
    · rw [hwa, (max_eq_iff.1 (hy.trans (max_eq_right h3.le))).elim (fun h => absurd h.1 h3.ne)
        And.left]
      rfl
  set Λ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (δ * s)) * P.bound
  set g₁ : M → ℝ≥0∞ := {x | τ x ≤ s}.indicator fun _ => Λ
  set g₂ : M → ℝ≥0∞ := P.majorant.toFun (formSize (components w))
  have hS : MeasurableSet {x | τ x ≤ s} :=
    (isClosed_le hτ.contMDiff.continuous continuous_const).measurableSet
  have := isLocallyFiniteMeasure_frameVolume he
  have hg₁ : eLpNorm g₁ 2 (frameVolume e) < ⊤ := by
    rw [eLpNorm_indicator_const hS two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (hτ.isCompact_le s).measure_lt_top.ne)
  have hg₂ : eLpNorm g₂ 2 (frameVolume e) < ⊤ := by
    exact (P.majorant.eLpNorm_le hwm one_le_two).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((eLpNorm_formSize_le w 2 _).trans_lt (ENNReal.mul_lt_top (by norm_num) h2.2)))
  refine ⟨(hc.smul (continuous_selfDualForm fun i =>
    (P.contMDiff i hA).continuous)).aestronglyMeasurable,
    (eLpNorm_mono_enorm_ae (g := g₁ + (1 + B) • g₂) ?_).trans_lt ?_⟩
  · filter_upwards [hB] with x hx
    rw [enorm_smul, Real.enorm_of_nonneg (Real.exp_pos _).le, enorm_eq_self]
    rcases le_or_gt (τ x) s with hxs | hxs
    · exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxs
        hδ))) ((enorm_selfDualForm_le _ x).trans (P.formSize_le x hA))).trans
          (le_add_right (indicator_of_mem (s := {x | τ x ≤ s}) hxs fun _ => Λ).ge)
    · refine le_trans ?_ le_add_self
      rw [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, hfar x hxs, mul_left_comm]
      refine mul_le_mul_right ((enorm_selfDualForm_le _ x).trans ?_) _
      have h3 : formSize (P.toFun A) x = formSize (P.toFun A - P.toFun A₀) x :=
        Finset.sum_congr rfl fun i _ => by
          rw [Pi.sub_apply, Pi.sub_apply, hT i x ((le_max_right _ _).trans_lt hxs), sub_zero]
      refine h3.trans_le ((P.formSize_toFun_sub_le hA₀ hA x).trans (mul_le_mul_left ?_ _))
      rw [ENNReal.coe_add, ENNReal.coe_one]
      exact add_le_add_right hx 1
  · refine (eLpNorm_add_le (measurable_const.indicator hS).aestronglyMeasurable
      ((P.majorant.measurable hwm).const_smul _).aestronglyMeasurable one_le_two).trans_lt
        (ENNReal.add_lt_top.2 ⟨hg₁, ?_⟩)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := 1 + B) (g := g₂)
      (ae_of_all _ fun x => ?_) 2).trans_lt ?_
    · rw [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, enorm_eq_self, enorm_eq_self]
    · rw [ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hg₂

end FurtherProofs.PropertyP

/-
The perturbed equation of anti-self-duality for connections which are changed on a small set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cut

/-!
# The error of the equation after a change

A connection is changed on a closed set, outside of which the new connection is a gauge transform of
the old one.  The term of a perturbation at other points changes, too, but only by averages of the
derivative of a function which is zero near the set and one far from it.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.eLpNorm_perturbed_le`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (FormSpace selfDualForm)

/-- The product of a form with a unit quaternion from the left or from the right. -/
theorem enorm_toLp_mul {n : ℕ} {v : ℍ[ℝ]} (hv : ‖v‖ = 1) (w : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖WithLp.toLp 2 fun i => v * w i‖ₑ = ‖w‖ₑ ∧ ‖WithLp.toLp 2 fun i => w i * v‖ₑ = ‖w‖ₑ := by
  simp only [← ofReal_norm, PiLp.norm_eq_of_L2, norm_mul, hv, one_mul, mul_one, and_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A A' : M → FormSpace} {V : M → ℍ[ℝ]} {Y : M → ℝ} {D S : Set M} {c : ℝ}

namespace QuaternionBundle

/-- The gauge, cut off by `Y`, carries the old connection to the new one up to the derivative of
`Y`. -/
theorem enorm_defect_le
    (hV : ∀ y ∉ D, (F.IsSmoothAt V y ∧ ‖V y‖ = 1) ∧ A' y = F.gaugeTransform V A y)
    (hY : ContMDiff I 𝓘(ℝ) ∞ Y) (hYD : ∀ y ∈ D, Y =ᶠ[𝓝 y] 0)
    (hYS : ∀ y i, |frameDeriv T.frame i Y y| ≤ S.indicator (fun _ => c) y) (y : M) :
    ‖(WithLp.toLp 2 fun i => F.deriv i (fun z => Y z • V z) y + A y i * (Y y • V y) -
      Y y • V y * A' y i : FormSpace)‖ₑ ≤ 2 * ‖S.indicator (fun _ => c) y‖ₑ := by
  by_cases hy : y ∈ D
  · have h1 : y ∉ tsupport fun z => Y z • V z := notMem_tsupport_iff_eventuallyEq.2
      ((hYD y hy).mono fun z hz => by simp only [hz, Pi.zero_apply, zero_smul])
    have h2 : Y y = 0 := (hYD y hy).eq_of_nhds
    have h3 : (WithLp.toLp 2 fun i => F.deriv i (fun z => Y z • V z) y + A y i * (Y y • V y) -
        Y y • V y * A' y i : FormSpace) = 0 := PiLp.ext fun i => by
      simp [MetricBundle.deriv_eq_zero_of_notMem_tsupport i h1, h2]
    rw [h3, enorm_zero]
    exact zero_le
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hV y hy
    have h4 : V y ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
    have h5 : (WithLp.toLp 2 fun i => F.deriv i (fun z => Y z • V z) y + A y i * (Y y • V y) -
        Y y • V y * A' y i : FormSpace) = T.tensorDeriv ℍ[ℝ] Y y (V y) := PiLp.ext fun i => by
      show F.deriv i (fun z => Y z • V z) y + A y i * (Y y • V y) - Y y • V y * A' y i = _
      have h6 : V y * A' y i = A y i * V y + F.deriv i V y := by
        rw [h3, gaugeTransform_apply, mul_add, ← mul_assoc, ← mul_assoc,
          ← mul_assoc, mul_inv_cancel₀ h4, one_mul, one_mul]
      rw [MetricBundle.deriv_smul (hY.mdifferentiable (by simp) y) h1.isDiffAt,
        T.tensorDeriv_apply, mul_smul_comm, smul_mul_assoc, h6, smul_add]
      abel
    have h6 : 0 ≤ S.indicator (fun _ => c) y := (abs_nonneg _).trans (hYS y 0)
    have h7 := (T.tensorDeriv ℍ[ℝ] Y y).le_of_opNorm_le
      (T.norm_tensorDeriv_le (V := ℍ[ℝ]) h6 (hYS y)) (V y)
    have h8 : √((4 : ℕ) : ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by simp) (by simp)).2 (by norm_num)
    rw [h5, ← ofReal_norm, Real.enorm_of_nonneg h6]
    refine (ENNReal.ofReal_le_ofReal h7).trans_eq ?_
    rw [h2, mul_one, h8, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

/-- **The perturbed equation for a connection which is changed** on the set `D`. -/
theorem enorm_perturbed_le (P : Perturbation F) (hA : F.IsConnection A) (hA' : F.IsConnection A')
    (hD : IsClosed D)
    (hV : ∀ y ∉ D, (F.IsSmoothAt V y ∧ ‖V y‖ = 1) ∧ A' y = F.gaugeTransform V A y)
    (hY : ContMDiff I 𝓘(ℝ) ∞ Y) (hYD : ∀ y ∈ D, Y =ᶠ[𝓝 y] 0)
    (hYS : ∀ y i, |frameDeriv T.frame i Y y| ≤ S.indicator (fun _ => c) y)
    (hY1 : ∀ y ∉ S, Y y = 1) (hc : 1 ≤ c) (y : M) :
    ‖(selfDualForm (F.selfDualCurvature A') + P.toFun A') y‖ₑ ≤
      ‖Dᶜ.indicator (selfDualForm (F.selfDualCurvature A) + P.toFun A) y‖ₑ +
        (‖D.indicator (selfDualForm (F.selfDualCurvature A')) y‖ₑ +
          2 * P.bound * ‖S.indicator (fun _ => c) y‖ₑ +
          P.majorant.toFun (fun z => 2 * ‖S.indicator (fun _ => c) z‖ₑ) y) := by
  have hS (h : y ∈ S) : (2 * P.bound : ℝ≥0∞) ≤ 2 * P.bound * ‖S.indicator (fun _ => c) y‖ₑ := by
    rw [indicator_of_mem h]
    refine le_mul_of_one_le_right zero_le ?_
    rw [Real.enorm_of_nonneg (by linarith)]
    exact ENNReal.one_le_ofReal.2 hc
  by_cases hy : y ∈ D
  · have h1 : y ∈ S := by
      by_contra h
      exact one_ne_zero ((hY1 y h).symm.trans (hYD y hy).eq_of_nhds)
    rw [indicator_of_notMem (not_not.2 hy), indicator_of_mem hy, enorm_zero, zero_add]
    refine le_add_right ((enorm_add_le _ _).trans (add_le_add le_rfl ((P.enorm_le y hA').trans ?_)))
    exact (le_mul_of_one_le_left zero_le one_le_two).trans (hS h1)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hV y hy
    have h4 : V y ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
    rw [indicator_of_notMem hy, indicator_of_mem (show y ∈ Dᶜ from hy), enorm_zero, zero_add]
    set w : FormSpace := WithLp.toLp 2 fun i => V y * P.toFun A' y i - P.toFun A y i * V y
    have h5 : (WithLp.toLp 2 fun i =>
        V y * (selfDualForm (F.selfDualCurvature A') + P.toFun A') y i : FormSpace) =
          (WithLp.toLp 2 fun i =>
            (selfDualForm (F.selfDualCurvature A) + P.toFun A) y i * V y) + w := by
      refine PiLp.ext fun i => ?_
      show V y * (selfDualForm (F.selfDualCurvature A') y i + P.toFun A' y i) =
        (selfDualForm (F.selfDualCurvature A) y i + P.toFun A y i) * V y +
          (V y * P.toFun A' y i - P.toFun A y i * V y)
      have h6 : V y * selfDualForm (F.selfDualCurvature A') y i =
          selfDualForm (F.selfDualCurvature A) y i * V y := by
        refine Fin.cases (by simp [selfDualForm]) (fun i => ?_) i
        show V y * F.selfDualCurvature A' i y = F.selfDualCurvature A i y * V y
        have h7 : F.selfDualCurvature A' i y = F.selfDualCurvature (F.gaugeTransform V A) i y := by
          simp only [selfDualCurvature, curvature_congr (eventually_of_mem
            (hD.isOpen_compl.mem_nhds hy) fun z hz => (hV z hz).2)]
        rw [h7, selfDualCurvature_gaugeTransform (hA.1.isDiffAt y) h1 h4, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ h4, one_mul]
      rw [mul_add, h6, add_mul]
      abel
    rw [← (enorm_toLp_mul h2 _).1, h5]
    refine (enorm_add_le _ _).trans (add_le_add (enorm_toLp_mul h2 _).2.le ?_)
    by_cases hyS : y ∈ S
    · have h6 : w = (WithLp.toLp 2 fun i => V y * P.toFun A' y i) -
          WithLp.toLp 2 fun i => P.toFun A y i * V y := rfl
      refine le_add_right (le_trans ?_ (hS hyS))
      rw [h6, two_mul]
      exact enorm_sub_le.trans (add_le_add ((enorm_toLp_mul h2 _).1.trans_le (P.enorm_le y hA'))
        ((enorm_toLp_mul h2 _).2.trans_le (P.enorm_le y hA)))
    · refine le_add_left ?_
      have h6 : F.IsSmooth fun z => Y z • V z := MetricBundle.isSmooth_iff.2 fun z => by
        by_cases hz : z ∈ D
        · exact (MetricBundle.isSmooth_zero.isSmoothAt z).congr_of_eventuallyEq
            ((hYD z hz).mono fun z' hz' => by simp only [hz', Pi.zero_apply, zero_smul])
        · exact (hV z hz).1.1.smul (hY z)
      have h7 := P.enorm_mul_sub_le y hA hA' h6
      simp only [hY1 y hyS, one_smul] at h7
      exact h7.trans (P.majorant.mono (enorm_defect_le hV hY hYD hYS) y)

/-- **The error of the perturbed equation** after the change. -/
theorem eLpNorm_perturbed_le (P : Perturbation F) (hA : F.IsConnection A)
    (hA' : F.IsConnection A') (hD : IsClosed D)
    (hV : ∀ y ∉ D, (F.IsSmoothAt V y ∧ ‖V y‖ = 1) ∧ A' y = F.gaugeTransform V A y)
    (hY : ContMDiff I 𝓘(ℝ) ∞ Y) (hYD : ∀ y ∈ D, Y =ᶠ[𝓝 y] 0)
    (hYS : ∀ y i, |frameDeriv T.frame i Y y| ≤ S.indicator (fun _ => c) y)
    (hY1 : ∀ y ∉ S, Y y = 1) (hc : 1 ≤ c) (hS : MeasurableSet S) {p δ ε : ℝ≥0∞} (hp : 1 ≤ p)
    (hδ : eLpNorm (D.indicator (selfDualForm (F.selfDualCurvature A'))) p T.volume ≤ δ)
    (hε : eLpNorm (S.indicator fun _ => c) p T.volume ≤ ε) (U : Set M) :
    eLpNorm (selfDualForm (F.selfDualCurvature A') + P.toFun A') p (T.volume.restrict U) ≤
      eLpNorm (selfDualForm (F.selfDualCurvature A) + P.toFun A) p (T.volume.restrict (U \ D)) +
        (δ + 2 * (P.bound + P.majorant.bound) * ε) := by
  have h1 : StronglyMeasurable (selfDualForm (F.selfDualCurvature A) + P.toFun A) :=
    (isSmooth_selfDualCurvature hA.1).stronglyMeasurable.add (P.isSmooth hA).stronglyMeasurable
  have h2 : AEStronglyMeasurable (fun y => ‖D.indicator (selfDualForm (F.selfDualCurvature A')) y‖ₑ)
      T.volume := ((isSmooth_selfDualCurvature hA'.1).stronglyMeasurable.indicator
        hD.measurableSet).enorm.aestronglyMeasurable
  have h3 : Measurable fun y => ‖S.indicator (fun _ => c) y‖ₑ :=
    (measurable_const.indicator hS).enorm
  have h4 := P.majorant.measurable (h3.const_mul 2)
  refine (PropertyP.eLpNorm_restrict_le_add hp hD.measurableSet h1.aestronglyMeasurable
    ((h2.add (h3.const_mul _).aestronglyMeasurable).add h4.aestronglyMeasurable)
    (fun y => enorm_perturbed_le P hA hA' hD hV hY hYD hYS hY1 hc y) U).trans (add_le_add le_rfl ?_)
  have h5 (a : ℝ≥0) : eLpNorm (fun y => a * ‖S.indicator (fun _ => c) y‖ₑ) p T.volume ≤ a * ε :=
    (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := fun y => S.indicator (fun _ => c) y)
      (ae_of_all _ fun _ => le_rfl) p).trans (mul_le_mul_right hε _)
  calc _ ≤ δ + (2 * P.bound : ℝ≥0) * ε + P.majorant.bound * ((2 : ℝ≥0) * ε) := by
        refine (eLpNorm_add_le (h2.add (h3.const_mul _).aestronglyMeasurable)
          h4.aestronglyMeasurable hp).trans (add_le_add ((eLpNorm_add_le h2
            (h3.const_mul _).aestronglyMeasurable hp).trans (add_le_add ?_ ?_)) ?_)
        · rwa [eLpNorm_enorm]
        · exact_mod_cast h5 (2 * P.bound)
        · exact (P.majorant.eLpNorm_le (h3.const_mul 2) hp).trans (mul_le_mul_right (h5 2) _)
    _ = _ := by
        push_cast
        ring

end QuaternionBundle

end FurtherProofs.InstantonKnot

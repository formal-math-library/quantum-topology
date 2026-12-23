/-
Unique continuation for the linear part of the evolution equation of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration

/-!
# Unique continuation for the linear evolution equation

The linear part of the gradient of the Chern-Simons-Dirac functional is a symmetric operator of
first order. So a path of pairs that nearly solves the linear evolution equation and vanishes at one
time is zero.

## Main result

* `FurtherProofs.MonopoleKnot.eq_zero_of_fieldNorm_timeDeriv_le`: unique continuation.
-/

open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Unique continuation** for paths of pairs that nearly solve the linear evolution equation. -/
theorem eq_zero_of_fieldNorm_timeDeriv_le {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
    (h : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, fieldNorm e 0
      (timeDeriv 1 w s + fieldDerivative (gradient he u fun _ => 0) ![w s] 0) ^ 2 ≤
        C * fieldNorm e 0 (w s) ^ 2) {t₀ : ℝ} (h0 : w t₀ = 0) : w = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have h0s : IsSmoothMap fun _ : MonopoleFloer.Field Y => (0 : MonopoleFloer.Field Y) :=
    fun n z _ => isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩
  have hgs := isSmoothMap_gradient (contMDiff_direction he u hu hu0) h0s
  have h00 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hw' : IsSmoothFamily (timeDeriv 1 w) := MonopoleFloer.isSmoothFamily_timeDeriv hw 1
  set A : MonopoleFloer.Field Y → MonopoleFloer.Field Y := fun h =>
    fieldDerivative (gradient he u fun _ => 0) ![h] 0 with hA
  set D : ℝ → MonopoleFloer.Field Y := fun t => A (w t) with hDdef
  have hD : IsSmoothFamily D := by
    convert isSmoothFamily_slicewiseDerivative hgs hw (isSmoothFamily_const (P := ℝ) h00) using 1
    funext t
    simp only [slicewiseDerivative, hDdef, hA]
    congr 1
    funext i
    simp
  have hsym : ∀ {a b : MonopoleFloer.Field Y}, IsSmoothField a → IsSmoothField b →
      fieldInner e (A a) b = fieldInner e (A b) a := fun ha hb =>
    (isGradientOf_chernSimonsDirac he u hu hu0).fieldInner_fieldDerivative he hgs h00 ha hb
  have hcomm : ∀ x x' : MonopoleFloer.Field Y, fieldInner e x x' = fieldInner e x' x :=
    fun x x' => by simp only [fieldInner, real_inner_comm, mul_comm]
  -- in a space of square integrable functions
  set ι : (Fin 3 → ℝ) × ℍ[ℝ] → WithLp 2 (ℍ[ℝ] × EuclideanSpace ℝ (Fin 3)) := fun v =>
    WithLp.toLp 2 (v.2, WithLp.toLp 2 ((1 / 2 : ℝ) • v.1)) with hι
  have hιc : Continuous ι := by fun_prop
  have hL : ∀ {v : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily v → ∀ t,
      MemLp (fun y => ι ((v t).1 y, (v t).2 y)) 2 (frameVolume e) := fun hv t =>
    (hιc.comp ((isSmoothField_slice hv t).1.continuous.prodMk
      (isSmoothField_slice hv t).2.continuous)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hin : ∀ {v v' : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (hv' : IsSmoothFamily v')
      (t : ℝ), ⟪(hL hv t).toLp, (hL hv' t).toLp⟫ = fieldInner e (v t) (v' t) := fun hv hv' t => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL hv t).coeFn_toLp, (hL hv' t).coeFn_toLp] with y h2 h3
    rw [h2, h3]
    simp only [hι, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have hsq : ∀ {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (t : ℝ),
      ‖(hL hv t).toLp‖ ^ 2 = fieldInner e (v t) (v t) := fun hv t => by
    rw [← real_inner_self_eq_norm_sq, hin hv hv]
  refine funext fun t => ?_
  have key := InstantonKnot.eq_zero_of_norm_add_le (u := fun t => (hL hw t).toLp)
    (u' := fun t => (hL hw' t).toLp) (w := fun t => (hL hD t).toLp) ordConnected_univ
    (fun t _ => ?_) (fun t _ => ?_) (fun t _ => ?_) (mem_univ t₀) ?_ (mem_univ t)
  · have h1 := hsq hw t
    rw [key, norm_zero, zero_pow two_ne_zero] at h1
    exact eq_zero_of_fieldInner_self he (isSmoothField_slice hw t) h1.symm
  · simp only [hsq hw, hin hw hw']
    refine (hasDerivAt_fieldInner_path he hw hw t).congr_deriv ?_
    rw [hcomm, two_mul]
  · simp only [hin hw hD, hin hw' hD]
    have hc {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) :
        IsSmoothFamily fun _ : ℝ => v t := isSmoothFamily_const (isSmoothField_slice hv t)
    have h1 : IsSmoothFamily fun s => w s - w t := ⟨hw.1.sub (hc hw).1, hw.2.sub (hc hw).2⟩
    have h2 : IsSmoothFamily fun s => D s + D t := ⟨hD.1.add (hc hD).1, hD.2.add (hc hD).2⟩
    have h3 (s : ℝ) : fieldInner e (w s) (D s) =
        fieldInner e (w t) (D t) + fieldInner e (w s - w t) (D s + D t) := by
      have hws := isSmoothField_slice hw s
      have hwt := isSmoothField_slice hw t
      have hDs := isSmoothField_slice hD s
      have hDt := isSmoothField_slice hD t
      have h4 := hsym hws hwt
      rw [fieldInner_sub_left he hws hwt (isSmoothField_slice h2 s), hcomm (w s) (D s + D t),
        hcomm (w t) (D s + D t), fieldInner_add_left he hDs hDt hws,
        fieldInner_add_left he hDs hDt hwt, hcomm (w s), hcomm (w t)]
      linarith
    have h4 : timeDeriv 1 (fun s => w s - w t) t = timeDeriv 1 w t := by
      simp only [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_sub_const _) (funext fun y => deriv_sub_const _)
    refine (((hasDerivAt_fieldInner_path he h1 h2 t).const_add (fieldInner e (w t)
      (D t))).congr_of_eventuallyEq (Eventually.of_forall h3)).congr_deriv ?_
    have hDt := isSmoothField_slice hD t
    rw [h4, sub_self, hcomm (timeDeriv 1 w t),
      fieldInner_add_left he hDt hDt (isSmoothField_slice hw' t), hcomm (timeDeriv 1 w t)]
    simp [fieldInner]
    ring
  · obtain ⟨C, hC⟩ := h t
    refine ⟨√(4 * |C|), hC.mono fun r hr => ?_⟩
    have hR : IsSmoothFamily (timeDeriv 1 w + D) := ⟨hw'.1.add hD.1, hw'.2.add hD.2⟩
    have h1 : (hL hw' r).toLp + (hL hD r).toLp = (hL hR r).toLp := by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ (ae_of_all _ fun y => ?_)
      simp only [hι, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add]
      rfl
    rw [h1]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hsq hR, hsq hw]
    have h2 := fieldInner_le_half_add he (isSmoothField_slice hR r) (isSmoothField_slice hR r)
    rw [add_self_div_two] at h2
    have h3 := fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hw r)
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (fieldNorm e 0 (w r)))
    have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
    exact h2.trans (hr.trans (by linarith))
  · rw [← norm_eq_zero, ← sq_eq_zero_iff, hsq hw, h0]
    simp [fieldInner]

end FurtherProofs.MonopoleKnot

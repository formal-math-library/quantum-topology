/-
Solutions with compact support of the linearised equation, up to a small error.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionsIndex
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator.CompactPaths
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator.SquareWeights
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Solutions with compact support

Where the operator `D = d/dt - T + K(t)` has solutions which are bounded in square mean, for small
weights, each smooth path of pairs with compact support is `D u` up to an error as small as we
please, for a path `u` with compact support.  The norm of class `L²_1` of `u` is bounded.  For the
solution is a decaying section, and it may be cut off slowly.

## Main result

* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_compactSolution`: **the solutions.**
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed Real
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- Slow cut-off functions. -/
theorem exists_slow_cutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ (∀ t, |χ t| ≤ 1) ∧ (∀ t, |t| ≤ R → χ t = 1) ∧ ∀ t, |deriv χ t| ≤ δ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨C, hC⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set L := max (|R| + 1) (C / δ)
  have hL : 0 < L := lt_max_of_lt_left (by positivity)
  have hd (t : ℝ) : HasDerivAt (fun s => f (L⁻¹ * s)) (L⁻¹ * deriv f (L⁻¹ * t)) t := by
    have h1 := ((hf.differentiable (by simp)) (L⁻¹ * t)).hasDerivAt
    have h2 : HasDerivAt (fun s => L⁻¹ * s) L⁻¹ t := by simpa using (hasDerivAt_id t).const_mul L⁻¹
    exact (h1.comp t h2).congr_deriv (mul_comm _ _)
  refine ⟨fun t => f (L⁻¹ * t), hf.comp (contDiff_const.mul contDiff_id), ?_, fun t => ?_,
    fun t ht => ?_, fun t => ?_⟩
  · exact f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ L⁻¹ (inv_ne_zero hL.ne'))
  · exact abs_le.2 ⟨by linarith [f.nonneg (x := L⁻¹ * t)], f.le_one⟩
  · refine f.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, norm_of_nonneg hL.le, Real.norm_eq_abs]
    exact (inv_mul_le_one₀ hL).2 (ht.trans ((le_abs_self R).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))))
  · rw [(hd t).deriv, abs_mul, abs_inv, abs_of_pos hL, inv_mul_le_iff₀ hL]
    exact (hC _).trans ((div_le_iff₀ hδ).1 (le_max_right _ _))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o} [CompactSpace M] [T2Space M] [ConnectedSpace M] {A₀ : Form M}
  (hA : IsConnection A₀) {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μp μm κ C : ℝ}
  {D : PairPath M → PairPath M}
  (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
    toPair (K t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t)))

include hD in
/-- A path with compact support has a decaying solution which is bounded in square mean. -/
private theorem exists_solution (hK : IsZeroOrderPath hA K B) (hκ : 0 < κ)
    (hBp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
    (hBm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bp μp)
    (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bm μm)
    {φ : ℝ → ℝ} {N : ℝ}
    (hsq : ∀ f : ℝ →ᵇ Completion (PairFields e), HasCompactSupport f →
      ∃ x : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B f x ∧
        Integrable (fun t => exp (φ t) ^ 2 * ‖x t‖ ^ 2) ∧
        ∫ t, exp (φ t) ^ 2 * ‖x t‖ ^ 2 ≤ N * ∫ t, exp (φ t) ^ 2 * ‖f t‖ ^ 2)
    {w : PairPath M} (hw : IsBddPairPath e w) (hs : HasCompactSupport w) :
    ∃ (u : PairPath M) (hu : IsBddPairPath e u), D u = w ∧
      Integrable (fun t => exp (φ t) ^ 2 * ‖hu.fieldPath t‖ ^ 2) ∧
      mass φ hu.fieldPath ≤ N * mass φ hw.fieldPath := by
  have hws : w ∈ sectionsSubmodule e := (Set.ext_iff.1 coe_sectionsSubmodule w).2
    (mem_sections_of_hasCompactSupport ⟨⟨hw.smooth_fst, hw.smooth_snd⟩, hw.re_eq_zero⟩ hs)
  have hw0 (t : ℝ) (ht : w t = 0) : hw.fieldPath t = 0 := toPair_injective (by
    rw [hw.toPair_fieldPath, ht, map_zero])
  have h1 (t : ℝ) : boundedFields hA ⟨w, hws⟩ t =
      (hw.fieldPath t : Completion (PairFields e)) := rfl
  obtain ⟨x, hxw, hxi, hxm⟩ := hsq (boundedFields hA ⟨w, hws⟩) (hs.mono fun t ht h0 => ht (by
    rw [h1, hw0 t h0, Completion.coe_zero]))
  obtain ⟨u, hux, hDu⟩ := hK.exists_section_of_isWeak hA hD hκ hBp hBm hp hm ⟨w, hws⟩ x hxw
  have hu := isBddPairPath_of_mem (mem_sections u)
  have h2 (t : ℝ) : ‖x t‖ = ‖hu.fieldPath t‖ := by
    rw [← hux]
    exact Completion.norm_coe _
  simp only [h2] at hxi hxm
  simp only [h1, Completion.norm_coe] at hxm
  exact ⟨u, hu, hDu, hxi, hxm⟩

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] [T2Space M] in
/-- A path times a function of the time with compact support. -/
theorem isBddPairPath_smul {u : PairPath M} (hu : IsBddPairPath e u) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) : IsBddPairPath e fun t => χ t • u t :=
  isBddPairPath_of_mem (mem_sections_of_hasCompactSupport
    ⟨isSmoothPairPath_smul ⟨hu.smooth_fst, hu.smooth_snd⟩ hχ, fun t x =>
      ⟨by simp [(hu.re_eq_zero t x).1], fun a => by simp [(hu.re_eq_zero t x).2 a]⟩⟩
    (hs.smul_right (f' := u)))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
include hD in
/-- A solution which is cut off. -/
private theorem exists_cut {v w : PairPath M} (hv : IsBddPairPath e v) (hw : IsBddPairPath e w)
    (hDv : D v = w) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hχw : ∀ t, w t = 0 ∨ χ t = 1) :
    ∃ (hu : IsBddPairPath e fun t => χ t • v t) (hr : IsBddPairPath e fun t => deriv χ t • v t),
      (∀ t, hu.fieldPath t = χ t • hv.fieldPath t) ∧
      (∀ t, hr.fieldPath t = deriv χ t • hv.fieldPath t) ∧
      ∀ t, hu.timeDeriv.fieldPath t + K t (hu.fieldPath t) -
        extendedHessianEnd hA (hu.fieldPath t) = hw.fieldPath t + hr.fieldPath t := by
  have hu := isBddPairPath_smul hv hχ hs
  have hr := isBddPairPath_smul hv (contDiff_infty_iff_deriv.1 hχ).2 hs.deriv
  have hup (t : ℝ) : hu.fieldPath t = χ t • hv.fieldPath t := toPair_injective (by
    rw [map_smul, hu.toPair_fieldPath, hv.toPair_fieldPath])
  have hrp (t : ℝ) : hr.fieldPath t = deriv χ t • hv.fieldPath t := toPair_injective (by
    rw [map_smul, hr.toPair_fieldPath, hv.toPair_fieldPath])
  have hval (t : ℝ) : hv.timeDeriv.fieldPath t + K t (hv.fieldPath t) -
      extendedHessianEnd hA (hv.fieldPath t) = hw.fieldPath t := toPair_injective (by
    rw [add_sub_assoc, map_add, hv.timeDeriv.toPair_fieldPath, hw.toPair_fieldPath, ← hDv]
    exact (hD ⟨v, ⟨hv.smooth_fst, hv.smooth_snd⟩, hv.re_eq_zero⟩ t).symm)
  have hud (t : ℝ) : hu.timeDeriv.fieldPath t = χ t • hv.timeDeriv.fieldPath t + hr.fieldPath t :=
    toPair_injective (by
      rw [hu.timeDeriv.toPair_fieldPath, map_add, map_smul, hv.timeDeriv.toPair_fieldPath,
        hr.toPair_fieldPath, timeDeriv_smul_time ⟨hv.smooth_fst, hv.smooth_snd⟩ hχ]
      exact add_comm _ _)
  have hχw' (t : ℝ) : χ t • hw.fieldPath t = hw.fieldPath t := by
    rcases hχw t with ht | ht
    · rw [show hw.fieldPath t = 0 from toPair_injective (by rw [hw.toPair_fieldPath, ht, map_zero]),
        smul_zero]
    · rw [ht, one_smul]
  refine ⟨hu, hr, hup, hrp, fun t => ?_⟩
  rw [hud, hup, map_smul, map_smul, ← hχw', ← hval, smul_sub, smul_add]
  abel

include hD in
/-- **Solutions with compact support** up to a small error. -/
theorem IsZeroOrderPath.exists_compactSolution (hK : IsZeroOrderPath hA K B) (hκ : 0 < κ)
    (hBp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
    (hBm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bp μp)
    (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bm μm) {φ d : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : Continuous d) {m : ℝ} (hdm : ∀ t, |d t| ≤ m) {N : ℝ}
    (hN : 0 ≤ N) (hsq : ∀ f : ℝ →ᵇ Completion (PairFields e), HasCompactSupport f →
      ∃ x : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B f x ∧
        Integrable (fun t => exp (φ t) ^ 2 * ‖x t‖ ^ 2) ∧
        ∫ t, exp (φ t) ^ 2 * ‖x t‖ ^ 2 ≤ N * ∫ t, exp (φ t) ^ 2 * ‖f t‖ ^ 2) :
    ∃ L, 0 ≤ L ∧ ∀ {w : PairPath M} (hw : IsBddPairPath e w), HasCompactSupport w → ∀ η > 0,
      ∃ (u r : PairPath M) (hu : IsBddPairPath e u) (hr : IsBddPairPath e r), HasCompactSupport u ∧
        HasCompactSupport r ∧ D u = w + r ∧ mass φ hr.fieldPath ≤ η * mass φ hw.fieldPath ∧
        ∫ t, exp (φ t) ^ 2 * (‖hu.fieldPath t‖ ^ 2 + (‖hu.timeDeriv.fieldPath t‖ ^ 2 +
          ‖extendedHessianEnd hA (hu.fieldPath t)‖ ^ 2)) ≤ L * mass φ hw.fieldPath := by
  refine ⟨12 + 12 * N + (8 * m ^ 2 + 6 * ‖B‖ ^ 2 + 1) * N, by positivity,
    fun {w} hw hs η hη => ?_⟩
  obtain ⟨v, hv, hDv, hvi, hvm⟩ := exists_solution hA hD hK hκ hBp hBm hp hm hsq hw hs
  obtain ⟨R, hR⟩ := hasCompactSupport_iff_abs.1 hs
  have hδ : 0 < min 1 (η / (N + 1)) := lt_min one_pos (by positivity)
  set δ := min 1 (η / (N + 1))
  obtain ⟨χ, hχ, hχs, hχ1, hχR, hχd⟩ := exists_slow_cutoff R hδ
  obtain ⟨hu, hr, hup, hrp, heq⟩ := exists_cut hA hD hv hw hDv hχ hχs fun t =>
    (lt_or_ge R |t|).imp (hR t) (hχR t)
  have hus : HasCompactSupport fun t => χ t • v t := hχs.smul_right (f' := v)
  have hrs : HasCompactSupport fun t => deriv χ t • v t := hχs.deriv.smul_right (f' := v)
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hwi := hw.integrable_norm_sq hA hs hφc
  have hri := hr.integrable_norm_sq hA hrs hφc
  have hδ1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le (min_le_left _ _)
  have hδN : δ ^ 2 * N ≤ η := by
    have h1 : δ * (N + 1) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [min_le_left 1 (η / (N + 1)), mul_nonneg hδ.le hN]
  have hw0 := mass_nonneg φ hw.fieldPath
  have hrm := (mass_smul_le hvi hχd).trans (mul_le_mul_of_nonneg_left hvm (sq_nonneg δ))
  have hum := mass_smul_le hvi hχ1
  rw [one_pow, one_mul] at hum
  simp only [← hrp] at hrm
  simp only [← hup] at hum
  refine ⟨_, _, hu, hr, hus, hrs, funext fun t => ?_, hrm.trans ?_,
    (hK.integral_norm_sq_add_le hA hu hus hφ hd hdm).trans ?_⟩
  · rw [Pi.add_apply, ← hw.toPair_fieldPath, ← hr.toPair_fieldPath, ← map_add, ← heq, add_sub_assoc,
      map_add, hu.timeDeriv.toPair_fieldPath]
    exact hD ⟨_, ⟨hu.smooth_fst, hu.smooth_snd⟩, hu.re_eq_zero⟩ t
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδN hw0
  · simp only [heq]
    have h1 := mass_add_le hwi hri
    have h2 := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hN hw0)
    have h3 := mul_le_mul_of_nonneg_left (hum.trans hvm)
      (by positivity : 0 ≤ 8 * m ^ 2 + 6 * ‖B‖ ^ 2 + 1)
    linarith

end FarTopology.InstantonClosed.Cylinder

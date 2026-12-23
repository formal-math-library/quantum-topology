/-
Bounds for pairs of a section and a one-form on a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StripBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedBound.Core

/-!
# Pairs on a closed three-manifold as forms on the cylinder

A section `f` and a one-form `a` on a closed three-manifold are a one-form on the cylinder which
does not depend on the time.  The operator `(d*, d⁺)` on it is `(f, a) ↦ (div a, curl a - grad f)`.
So bounds for forms on the cylinder are bounds for pairs.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.sum_valueSymbol_consForm`: the operators agree.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_le_of_hessianSymbol`: the supremum of a
  pair is bounded by its norm in `L²` and by its image under the operator.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Symbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

end Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace MetricBundle

section Static

variable {T : MetricFrame I N n} {F : MetricBundle T V}
  {w : N → WithLp 2 (V × PiLp 2 fun _ : Fin n => V)}

/-- A pair over the slice as a form on the cylinder. -/
theorem isSmooth_consForm (hw : (F.prod F.forms).IsSmooth w) :
    F.cylinder.forms.IsSmooth fun p => consForm n V (w p.2) :=
  F.isParallel_consForm.isSmooth hw.comp_snd

/-- It does not depend on the time. -/
theorem deriv_consForm_zero (hw : (F.prod F.forms).IsSmooth w) (p : ℝ × N) :
    F.cylinder.forms.deriv 0 (fun p => consForm n V (w p.2)) p = 0 := by
  refine (F.isParallel_consForm.deriv (hw.comp_snd.isDiffAt p) 0).trans ?_
  rw [cylinder_deriv_zero (hw.comp_snd.isDiffAt p)]
  exact (congrArg _ (deriv_const p.1 (w p.2))).trans (map_zero _)

/-- Its derivatives in the directions of the slices. -/
theorem deriv_consForm_succ (hw : (F.prod F.forms).IsSmooth w) (p : ℝ × N) (i : Fin n) :
    F.cylinder.forms.deriv i.succ (fun p => consForm n V (w p.2)) p =
      consForm n V ((F.prod F.forms).deriv i w p.2) := by
  refine (F.isParallel_consForm.deriv (hw.comp_snd.isDiffAt p) i.succ).trans ?_
  rw [cylinder_deriv_succ (hw.comp_snd.isDiffAt p)]
  rfl

end Static

/-- **The operator `(d*, d⁺)`** on forms which do not depend on the time. -/
theorem sum_valueSymbol_consForm {T : MetricFrame I N 3} {F : MetricBundle T V}
    {w : N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)} (hw : (F.prod F.forms).IsSmooth w)
    (p : ℝ × N) :
    ∑ k, valueSymbol V k (F.cylinder.forms.deriv k (fun p => consForm 3 V (w p.2)) p) =
      consForm 3 V (∑ i, hessianSymbol V i ((F.prod F.forms).deriv i w p.2)) := by
  rw [Fin.sum_univ_succ, deriv_consForm_zero hw, map_zero, zero_add, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [deriv_consForm_succ hw, valueSymbol_succ]

omit [BoundarylessManifold I N] in
/-- The operator with the symbol of the extended Hessian. -/
theorem sum_hessianSymbol_deriv {T : MetricFrame I N 3} {F : MetricBundle T V} {f : N → V}
    {a : N → PiLp 2 fun _ : Fin 3 => V} {x : N} (hf : F.IsDiffAt f x) (ha : F.forms.IsDiffAt a x) :
    ∑ i, hessianSymbol V i ((F.prod F.forms).deriv i (fun y => WithLp.toLp 2 (f y, a y)) x) =
      WithLp.toLp 2 (F.divergence a x, F.curl a x - F.gradient f x) := by
  have h : (F.prod F.forms).IsDiffAt (fun y => WithLp.toLp 2 (f y, a y)) x :=
    isDiffAt_prod.2 ⟨hf, ha⟩
  exact WithLp.ofLp_injective 2 (Prod.ext (sum_hessianMap_fst h) (PiLp.ext (sum_hessianMap_snd h)))

/-- The curvature is antisymmetric. -/
theorem curvatureMap_swap {T : MetricFrame I N n} (F : MetricBundle T V) (i j : Fin n) (x : N) :
    F.curvatureMap i j x = -F.curvatureMap j i x := by
  refine ContinuousLinearMap.ext fun p => ?_
  set u : N → V := fun y => (F.turn (T.index x) y).symm (F.turn (T.index x) x p)
  have hu : F.IsSmoothAt u x :=
    (contMDiffAt_const (c := F.turn (T.index x) x p)).congr_of_eventuallyEq
      (.of_forall fun y => (F.turn (T.index x) y).apply_symm_apply _)
  have hp : u x = p := (F.turn (T.index x) x).symm_apply_apply p
  rw [neg_apply, ← hp, ← extDeriv_gradient hu, ← extDeriv_gradient hu, extDeriv, extDeriv, neg_sub]

theorem curvatureMap_self {T : MetricFrame I N n} (F : MetricBundle T V) (i : Fin n) (x : N) :
    F.curvatureMap i i x = 0 := by
  have h := F.curvatureMap_swap i i x
  refine (smul_eq_zero.1 (?_ : (2 : ℝ) • F.curvatureMap i i x = 0)).resolve_left two_ne_zero
  rw [two_smul, ← eq_neg_iff_add_eq_zero, ← h]

/-- The curvature of the cylinder is that of the slice. -/
theorem norm_curvatureMap_cylinder_le {T : MetricFrame I N n} {F : MetricBundle T V} {K : ℝ}
    {p : ℝ × N} (hK0 : 0 ≤ K) (hK : ∀ i j, ‖F.curvatureMap i j p.2‖ ≤ K) (i j : Fin (n + 1)) :
    ‖F.cylinder.curvatureMap i j p‖ ≤ K := by
  have h0 (j : Fin (n + 1)) : F.cylinder.curvatureMap 0 j p = 0 :=
    Fin.cases (F.cylinder.curvatureMap_self 0 p) (fun j => F.curvatureMap_cylinder_zero j) j
  refine Fin.cases ?_ (fun i => ?_) i
  · rwa [h0, norm_zero]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rwa [F.cylinder.curvatureMap_swap, h0, neg_zero, norm_zero]
    · rw [F.curvatureMap_cylinder_succ]
      exact hK i j

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N]

omit [BoundarylessManifold I N] in
/-- **Pairs on a closed three-manifold** are bounded by their norms in `L²` and by their images
under the operator `(f, a) ↦ (div a, curl a - grad f)`. -/
theorem exists_norm_le_of_hessianSymbol [I.Boundaryless] (T : MetricFrame I N 3) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : MetricBundle T V) (w : N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V))
      (r K m : ℝ), (F.prod F.forms).IsSmooth w → 0 < r → r ≤ 1 →
      (∀ i j x, ‖F.curvatureMap i j x‖ ≤ K) → (∀ x, ‖w x‖ ≤ m ∧
        ‖∑ i, hessianSymbol V i ((F.prod F.forms).deriv i w x)‖ ≤ m) → ∀ x, ‖w x‖ ≤
          C * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ * √(∫ x, ‖w x‖ ^ 2 ∂T.volume)) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  obtain ⟨C, hC, h0⟩ := exists_norm_le_strip T V
  refine ⟨√2 * C, by positivity, fun F w r K m hw hr hr1 hK hm x => ?_⟩
  have h1 := h0 F.cylinder (fun p => consForm 3 V (w p.2)) 0 r K m (isSmooth_consForm hw) hr hr1
    (fun p _ => ⟨norm_curvatureMap_cylinder_le ((norm_nonneg _).trans (hK 0 0 p.2))
      fun i j => hK i j p.2, ?_, ?_⟩) x
  · simp only [LinearIsometryEquiv.norm_map] at h1
    set J := ∫ x, ‖w x‖ ^ 2 ∂T.volume
    have hJ : 0 ≤ J := integral_nonneg fun x => by positivity
    have h5 : ∫ p in Ioo (0 - r) (0 + r) ×ˢ univ, ‖w p.2‖ ^ 2 ∂T.cylinder.volume = 2 * r * J := by
      rw [T.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ,
        integral_fun_snd fun x => ‖w x‖ ^ 2]
      simp [J, hr.le, ← two_mul]
    have h6 : √(2 * r * J) ≤ √2 * √J := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hJ)
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0 x)
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x).1
    have h10 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
    rw [h5] at h1
    calc ‖w x‖ ≤ C * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ * (√2 * √J)) := h1.trans (by gcongr)
      _ ≤ C * (√2 * ((r + r ^ 2 * K) * m) + (r ^ 2)⁻¹ * (√2 * √J)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (le_mul_of_one_le_left (by positivity) h10) le_rfl) hC.le
      _ = _ := by ring
  · rw [LinearIsometryEquiv.norm_map]
    exact (hm p.2).1
  · rw [sum_valueSymbol_consForm hw, LinearIsometryEquiv.norm_map]
    exact (hm p.2).2

end MetricBundle

end FurtherProofs.InstantonKnot

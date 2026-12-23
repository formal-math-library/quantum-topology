/-
Operators of order zero on the paths of sections of a metric bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.MovingTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Dirac
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Orders
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath

/-!
# Operators of order zero along paths of sections

A path of operators on the sections of a metric bundle over a closed orbifold carries a section to a
section over the cylinder.  If the covariant derivatives of the latter on the cylinder are bounded
in square mean over the slices by those of the former, the path is a term of order zero of the
equation on paths for each operator of Dirac type.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.hasDerivAt_embed_path`: smooth sections over
  the cylinder are smooth paths in every order.
* `FurtherProofs.Orbifold.MetricBundle.exists_isOrderZero`: terms of order zero.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction
open Set Manifold MeasureTheory Module Filter Topology UniformSpace
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (IsOrderZero isOrderZero_of_hasDerivAt opNorm_le_of_denseRange)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

namespace MetricBundle

section Iterate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [I.Boundaryless] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

/-- Derivatives of a sum in the direction of the line. -/
private theorem iterate_deriv_add (j : ℕ) {f g : ℝ × N → V} (hf : F.cylinder.IsSmooth f)
    (hg : F.cylinder.IsSmooth g) : (F.cylinder.deriv 0)^[j] (fun p => f p + g p) =
      fun p => (F.cylinder.deriv 0)^[j] f p + (F.cylinder.deriv 0)^[j] g p := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← ih hf.cylinder_deriv_zero hg.cylinder_deriv_zero]
    exact congrArg _ (funext fun p => deriv_add (hf.isDiffAt p) (hg.isDiffAt p))

/-- Derivatives of a multiple in the direction of the line. -/
private theorem iterate_deriv_smul (j : ℕ) {f : ℝ × N → V} (hf : F.cylinder.IsSmooth f) (c : ℝ) :
    (F.cylinder.deriv 0)^[j] (fun p => c • f p) = fun p => c • (F.cylinder.deriv 0)^[j] f p := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih hf.cylinder_deriv_zero]
    exact congrArg _ (funext fun p => deriv_const_smul (hf.isDiffAt p) c)

/-- Derivatives in the direction of the line are smooth. -/
private theorem isSmooth_iterate_deriv (j : ℕ) {f : ℝ × N → V} (hf : F.cylinder.IsSmooth f) :
    F.cylinder.IsSmooth ((F.cylinder.deriv 0)^[j] f) := by
  induction j generalizing f with
  | zero => exact hf
  | succ j ih => exact ih hf.cylinder_deriv_zero

/-- Covariant derivatives of the derivatives in the direction of the line. -/
private theorem orderSize_iterate_deriv_le (m j : ℕ) {f : ℝ × N → V}
    (hf : F.cylinder.IsSmooth f) (p : ℝ × N) :
    F.cylinder.orderSize m ((F.cylinder.deriv 0)^[j] f) p ≤ F.cylinder.orderSize (m + j) f p := by
  induction j generalizing f with
  | zero => exact le_rfl
  | succ j ih => exact (ih hf.cylinder_deriv_zero).trans (F.orderSize_deriv_zero_le (m + j) hf p)

end Iterate

end MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] {n : ℕ}
  {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {D : End ℝ (SmoothSection F)}

namespace MetricBundle

section Derivative

variable (hD : SolvableOperator D)
  (hs : ∀ {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u),
    F.cylinder.IsSmooth fun p => D (hu.path p.1) p.2)
include hs

/-- **Smooth sections over the cylinder** are differentiable paths in every order. -/
theorem IsSmooth.hasDerivAt_embed_path {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u) (m : ℕ)
    (t : ℝ) : HasDerivAt (fun s => hD.embed m (hu.path s))
      (hD.embed m (hu.cylinder_deriv_zero.path t)) t := by
  have h1 (m : ℕ) : F.cylinder.IsSmooth fun p => (hD.shiftEquiv ^ m) (hu.path p.1) p.2 := by
    induction m with
    | zero => exact hu
    | succ m ih =>
      rw [pow_succ']
      exact (hs ih).sub (ih.const_smul hD.shiftConst)
  have h2 := (h1 m).hasDerivAt_path t
  have h3 : (h1 m).path = fun s => (hD.shiftEquiv ^ m) (hu.path s) := rfl
  have h4 : (h1 m).cylinder_deriv_zero.path t =
      (hD.shiftEquiv ^ m) (hu.cylinder_deriv_zero.path t) := ext_inner_right ℝ fun v => by
    have h5 := (h2.inner ℝ (hasDerivAt_const t v))
    have h6 := ((hu.hasDerivAt_path t).inner ℝ (hasDerivAt_const t ((hD.shiftEquiv ^ m) v)))
    simp only [inner_zero_right, zero_add] at h5 h6
    rw [hD.inner_shiftEquiv_pow]
    refine h5.unique (h6.congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact hD.inner_shiftEquiv_pow m (hu.path s) v
  rw [h4, h3] at h2
  exact (Completion.toComplL (𝕜 := ℝ) (E := SmoothSection F)).hasFDerivAt.comp_hasDerivAt t h2

end Derivative

variable [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {a : T.chartIndex → Fin (finrank ℝ E) → E → V →L[ℝ] V} {b : T.chartIndex → E → V →L[ℝ] V}
  (h : F.readings.IsDirac (finBasis ℝ E) D a b)

/-- Families of maps of sections with uniform bounds. -/
theorem exists_norm_embed_le {τ : Type*} {K : τ → End ℝ (SmoothSection F)} {k l : ℕ} {C : ℝ≥0}
    (hK : ∀ t u, eLpNorm (F.orderSize l (K t u)) 2 T.volume ≤
      C * eLpNorm (F.orderSize k u) 2 T.volume) :
    ∃ C, ∀ t u, ‖h.solvableOperator.embed l (K t u)‖ ≤ C * ‖h.solvableOperator.embed k u‖ := by
  obtain ⟨R, hR⟩ := isBddSobolev_read_iff.1 (h.isBddSobolev_unitBall k)
  obtain ⟨C', hC'⟩ := h.exists_norm_pow_le_of_read (m := l)
    (p := fun q : τ × {u // ‖(h.solvableOperator.shiftEquiv ^ k) u‖ ≤ 1} => K q.1 q.2.1)
    (isBddSobolev_read_iff.2 ⟨C * R, fun q => (hK q.1 q.2.1).trans
      ((mul_le_mul_right (hR q.2) _).trans_eq (ENNReal.coe_mul C R).symm)⟩)
  refine ⟨C', fun t u => ?_⟩
  rw [SolvableOperator.norm_embed, SolvableOperator.norm_embed]
  obtain ⟨r, hr⟩ : ∃ r, ‖(h.solvableOperator.shiftEquiv ^ k) u‖ = r := ⟨_, rfl⟩
  rw [hr]
  obtain rfl | hr0 := (hr ▸ norm_nonneg _ : 0 ≤ r).eq_or_lt
  · have h0 : u = 0 := (h.solvableOperator.shiftEquiv ^ k).injective
      ((norm_eq_zero.1 hr).trans (map_zero _).symm)
    rw [h0, map_zero, map_zero, norm_zero, mul_zero]
  · have h1 : ‖(h.solvableOperator.shiftEquiv ^ k) (r⁻¹ • u)‖ ≤ 1 := by
      rw [map_smul, norm_smul, hr, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
    have h2 : ‖(h.solvableOperator.shiftEquiv ^ l) (K t (r⁻¹ • u))‖ ≤ C' := hC' (t, ⟨_, h1⟩)
    rw [map_smul, map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
      inv_mul_le_iff₀ hr0] at h2
    exact h2.trans_eq (mul_comm _ _)

/-- **Terms of order zero** on the paths of sections. -/
theorem exists_isOrderZero
    (hs : ∀ {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u),
      F.cylinder.IsSmooth fun p => D (hu.path p.1) p.2)
    {K : ℝ → End ℝ (SmoothSection F)} (hK : ∀ u, F.cylinder.IsSmooth fun p => K p.1 u p.2)
    (hb : ∀ m, ∃ C : ℝ≥0, ∀ t u,
      eLpNorm (fun x => F.cylinder.orderSize m (fun p => K p.1 u p.2) (t, x)) 2 T.volume ≤
        C * eLpNorm (F.orderSize m u) 2 T.volume)
    (hc : ∃ C : ℝ, ∀ s t u, ‖K s u - K t u‖ ≤ C * |s - t| * ‖u‖) :
    ∃ B : ℝ →ᵇ (Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)),
      IsOrderZero h.solvableOperator K B := by
  set hD := h.solvableOperator
  -- the derivatives in time
  let Q : ℕ → ℝ → End ℝ (SmoothSection F) := fun j t =>
    { toFun := fun u => (isSmooth_iterate_deriv j (hK u)).path t
      map_add' := fun u v => DFunLike.ext _ _ fun x => by
        have e : (fun p : ℝ × N => K p.1 (u + v) p.2) = fun p => K p.1 u p.2 + K p.1 v p.2 :=
          funext fun p => by rw [map_add]; rfl
        exact (congrFun (congrArg _ e) (t, x)).trans
          (congrFun (iterate_deriv_add j (hK u) (hK v)) (t, x))
      map_smul' := fun c u => DFunLike.ext _ _ fun x => by
        have e : (fun p : ℝ × N => K p.1 (c • u) p.2) = fun p => c • K p.1 u p.2 :=
          funext fun p => by rw [map_smul]; rfl
        exact (congrFun (congrArg _ e) (t, x)).trans
          (congrFun (iterate_deriv_smul j (hK u) c) (t, x)) }
  have hQ0 : Q 0 = K := funext fun t => LinearMap.ext fun u => rfl
  have hQ : ∀ m j, ∃ C, ∀ t u, ‖hD.embed m (Q j t u)‖ ≤ C * ‖hD.embed (m + j) u‖ := fun m j => by
    obtain ⟨C, hC⟩ := hb (m + j)
    refine exists_norm_embed_le h (C := C) fun t u => le_trans (eLpNorm_mono_enorm fun x => ?_)
      (hC t u)
    exact (F.orderSize_slice_le m (isSmooth_iterate_deriv j (hK u)) t x).trans
      (orderSize_iterate_deriv_le m j (hK u) (t, x))
  -- the extension to the completion
  have h0 (t : ℝ) : hD.IsScaleBounded 0 0 (K t) := (hQ 0 0).imp fun C hC u => by
    simpa only [SolvableOperator.norm_embed, hQ0] using hC t u
  have hB (t : ℝ) (u : SmoothSection F) :
      SolvableOperator.scaleMap (h0 t) (u : Completion (SmoothSection F)) = K t u :=
    SolvableOperator.scaleMap_embed (h0 t) u
  have hde : DenseRange (hD.embed 0) := hD.denseRange_embed 0
  obtain ⟨C, hC⟩ := hc
  have hlip (s t : ℝ) : ‖SolvableOperator.scaleMap (h0 s) - SolvableOperator.scaleMap (h0 t)‖ ≤
      |C| * |s - t| := opNorm_le_of_denseRange hde (by positivity) fun u => by
    rw [hD.embed_zero, _root_.sub_apply, hB, hB, ← Completion.coe_sub, Completion.norm_coe,
      Completion.norm_coe]
    exact (hC s t u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (abs_nonneg _)) (norm_nonneg _))
  obtain ⟨R, hR⟩ := hQ 0 0
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => SolvableOperator.scaleMap (h0 t))
    (continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun s => hlip s t) ?_)) |R| fun t =>
        opNorm_le_of_denseRange hde (abs_nonneg R) fun u => ?_, ?_⟩
  · have h1 : Continuous fun s : ℝ => |C| * |s - t| := by fun_prop
    simpa using h1.tendsto t
  · rw [SolvableOperator.scaleMap_embed]
    exact (hR t u).trans (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _))
  · refine isOrderZero_of_hasDerivAt (K := Q) (k := 0) hB (fun m j t u => ?_) fun m _ j => hQ m j
    have h1 := IsSmooth.hasDerivAt_embed_path hD hs (isSmooth_iterate_deriv j (hK u)) m t
    refine h1.congr_deriv (congrArg _ (DFunLike.ext _ _ fun x => ?_))
    exact (congrFun (Function.iterate_succ_apply' (F.cylinder.deriv 0) j _) (t, x)).symm

end MetricBundle

end FurtherProofs.Orbifold

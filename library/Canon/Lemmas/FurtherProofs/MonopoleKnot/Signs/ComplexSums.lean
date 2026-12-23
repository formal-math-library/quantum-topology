/-
Complex structures of a sum of two bundles over a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumTerms

/-!
# Complex structures of sums of bundles

Complex structures of the fibres of a sum of two bundles may act on both parts.  Then each part has
a complex structure, and terms of order zero on the sum are complex linear if both parts are.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexField.of_isParallel`: complex structures of a part.
* `FurtherProofs.InstantonKnot.IsComplexField.isLinearTerm_prodTerm`: complex linear terms.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

open MetricBundle (prodSlice prodTerm)

section Part

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {β : Fin n → V →L[ℝ] V} {β' : Fin n → V' →L[ℝ] V'}
  {Y : N → V →L[ℝ] V} {Y' : N → V' →L[ℝ] V'} {L : V' →ₗ[ℝ] V} {P : V →ₗ[ℝ] V'}

/-- **Complex structures of a part** of a bundle. -/
theorem IsComplexField.of_isParallel (hY : IsComplexField F β Y) (hL : IsParallel F' F L)
    (hP : IsParallel F F' P) (hPL : ∀ p, P (L p) = p) (hn : ∀ p, ‖L p‖ = ‖p‖)
    (h : ∀ x p, L (Y' x p) = Y x (L p)) (hβ : ∀ i p, L (β' i p) = β i (L p)) :
    IsComplexField F' β' Y' where
  isSmooth {u} hu := by
    refine (funext fun x => ?_ : (fun x => P (Y x (L (u x)))) = fun x => Y' x (u x)) ▸
      hP.isSmooth (hY.isSmooth (hL.isSmooth hu))
    rw [← h, hPL]
  apply_apply x p := (Function.LeftInverse.injective hPL) (by
    rw [h, h, hY.apply_apply, map_neg])
  norm_apply x p := by rw [← hn, h, hY.norm_apply, hn]
  symbol_apply i x p := (Function.LeftInverse.injective hPL) (by
    rw [h, hβ, hβ, h, hY.symbol_apply])

end Part

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {β : Fin n → V →L[ℝ] V} {β' : Fin n → V' →L[ℝ] V'}
  {β₀ : Fin n → WithLp 2 (V × V') →L[ℝ] WithLp 2 (V × V')} {Y : N → V →L[ℝ] V}
  {Y' : N → V' →L[ℝ] V'} {Y₀ : N → WithLp 2 (V × V') →L[ℝ] WithLp 2 (V × V')}
  {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {b' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}

theorem MetricBundle.prodSlice_coe (v : SmoothSection (F.prod F')) : prodSlice F F' v =
    (((isParallel_fstL (F := F) (F' := F')).mapSections v : Completion (SmoothSection F)),
      ((isParallel_sndL (F := F) (F' := F')).mapSections v : Completion (SmoothSection F'))) :=
  Prod.ext (ContinuousLinearMap.completion_apply_coe _ _)
    (ContinuousLinearMap.completion_apply_coe _ _)

theorem MetricBundle.prodSlice_prodTerm (x : Completion (SmoothSection (F.prod F'))) :
    prodSlice F F' (prodTerm F F' (b, b') x) =
      (b (prodSlice F F' x).1, b' (prodSlice F F' x).2) :=
  (prodSlice F F').apply_symm_apply _

/-- **Complex linear terms on a sum**: both parts are complex linear. -/
theorem IsComplexField.isLinearTerm_prodTerm {hY₀ : IsComplexField (F.prod F') β₀ Y₀}
    {hY : IsComplexField F β Y} {hY' : IsComplexField F' β' Y'}
    (hYY : ∀ x p, Y₀ x p = toLp 2 (Y x p.fst, Y' x p.snd))
    (hβ : ∀ i p, β₀ i p = toLp 2 (β i p.fst, β' i p.snd))
    {h₀ : IsParallelSymbol (F.prod F') (F.prod F') β₀} {h : IsParallelSymbol F F β}
    {h' : IsParallelSymbol F' F' β'} (hb : hY.IsLinearTerm h b) (hb' : hY'.IsLinearTerm h' b') :
    hY₀.IsLinearTerm h₀ (prodTerm F F' (b, b')) := fun v => by
  let p := (isParallel_fstL (F := F) (F' := F')).mapSections
  let q := (isParallel_sndL (F := F) (F' := F')).mapSections
  have e1 (v : SmoothSection (F.prod F')) : p (hY₀.sections v) = hY.sections (p v) :=
    DFunLike.ext _ _ fun x => congrArg WithLp.fst (hYY x (v x))
  have e2 (v : SmoothSection (F.prod F')) : q (hY₀.sections v) = hY'.sections (q v) :=
    DFunLike.ext _ _ fun x => congrArg WithLp.snd (hYY x (v x))
  have e3 (v : SmoothSection (F.prod F')) : p (h₀.operator v) = h.operator (p v) :=
    DFunLike.ext _ _ fun x => by
      refine (congrArg (fstL 2 ℝ V V') (h₀.operator_apply v x)).trans ?_
      rw [map_sum, h.operator_apply]
      exact Finset.sum_congr rfl fun i _ => (congrArg WithLp.fst (hβ i _)).trans
        (congrArg (β i) (isParallel_fstL.deriv (v.isSmooth.isDiffAt x) i).symm)
  have e4 (v : SmoothSection (F.prod F')) : q (h₀.operator v) = h'.operator (q v) :=
    DFunLike.ext _ _ fun x => by
      refine (congrArg (sndL 2 ℝ V V') (h₀.operator_apply v x)).trans ?_
      rw [map_sum, h'.operator_apply]
      exact Finset.sum_congr rfl fun i _ => (congrArg WithLp.snd (hβ i _)).trans
        (congrArg (β' i) (isParallel_sndL.deriv (v.isSmooth.isDiffAt x) i).symm)
  have e5 (x : Completion (SmoothSection (F.prod F'))) : prodSlice F F' (hY₀.term x) =
      (hY.term (prodSlice F F' x).1, hY'.term (prodSlice F F' x).2) := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v =>
      rw [hY₀.term_coe, MetricBundle.prodSlice_coe, MetricBundle.prodSlice_coe, hY.term_coe,
        hY'.term_coe]
      exact Prod.ext (congrArg Completion.coe' (e1 v)) (congrArg Completion.coe' (e2 v))
  refine (prodSlice F F').injective ?_
  rw [e5, map_add, map_add, MetricBundle.prodSlice_prodTerm, MetricBundle.prodSlice_prodTerm,
    MetricBundle.prodSlice_coe, MetricBundle.prodSlice_coe, MetricBundle.prodSlice_coe,
    MetricBundle.prodSlice_coe]
  refine Prod.ext ?_ ?_
  · have h1 := hb (p v)
    rw [← e1, ← e3, ← e3] at h1
    exact h1
  · have h1 := hb' (q v)
    rw [← e2, ← e4, ← e4] at h1
    exact h1

end FurtherProofs.InstantonKnot

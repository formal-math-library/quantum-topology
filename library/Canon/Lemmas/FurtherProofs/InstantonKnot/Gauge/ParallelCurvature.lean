/-
Parallel maps and the curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol

/-!
# Parallel maps commute with the curvature

A linear map of the fibres which commutes with the connections commutes with their curvature, and
the curvature vanishes on parallel sections.  So a parallel symbol determines the curvature on its
image.

## Main results

* `FurtherProofs.InstantonKnot.IsParallel.curvatureMap`,
  `FurtherProofs.InstantonKnot.IsParallel.gaugeCurvature`: parallel maps.
* `FurtherProofs.InstantonKnot.IsParallelPairing.curvatureMap`: products.
* `FurtherProofs.InstantonKnot.MetricBundle.gaugeCurvature_eq_zero`: parallel sections.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.gaugeCurvature`: parallel symbols.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n}
  {x : M} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- A smooth section with a given value. -/
private theorem exists_isSmoothAt (F : MetricBundle T V) (x : M) (p : V) :
    ∃ u, F.IsSmoothAt u x ∧ u x = p :=
  ⟨fun y => (F.turn (T.index x) y).symm (F.turn (T.index x) x p),
    (MetricBundle.isSmoothAt_iff (T.mem_source_index x)).2
      (contMDiffAt_const (c := F.turn (T.index x) x p) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => (F.turn (T.index x) _).apply_symm_apply _)),
    (F.turn (T.index x) x).symm_apply_apply p⟩

/-- **Parallel maps commute with the curvature.** -/
theorem IsParallel.curvatureMap {L : V →ₗ[ℝ] W} (hL : IsParallel F F' L) (i j : Fin n) (x : M)
    (p : V) : F'.curvatureMap i j x (L p) = L (F.curvatureMap i j x p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨u, h1, rfl⟩ := exists_isSmoothAt F x p
  have h2 := F'.extDeriv_gradient (hL.isSmoothAt h1) i j
  have h3 : F'.gradient (fun y => L (u y)) =ᶠ[𝓝 x] fun y => mapForm n L (F.gradient u y) := by
    filter_upwards [h1.eventually_isDiffAt] with y hy
    exact PiLp.ext fun i => hL.deriv hy i
  have h4 : F'.extDeriv (F'.gradient fun y => L (u y)) i j x =
      F'.extDeriv (fun y => mapForm n L (F.gradient u y)) i j x := by
    simp only [MetricBundle.extDeriv, MetricBundle.deriv_congr_of_eventuallyEq h3]
  rw [h4, hL.extDeriv h1.gradient.isDiffAt, F.extDeriv_gradient h1] at h2
  exact h2.symm

/-- **The curvature of products.** -/
theorem IsParallelPairing.curvatureMap {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {G : MetricBundle T U} {B : V →ₗ[ℝ] W →ₗ[ℝ] U}
    (hB : IsParallelPairing F F' G B) (i j : Fin n) (x : M) (p : V) (q : W) :
    G.curvatureMap i j x (B p q) =
      B (F.curvatureMap i j x p) q + B p (F'.curvatureMap i j x q) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨u, hu, rfl⟩ := exists_isSmoothAt F x p
  obtain ⟨v, hv, rfl⟩ := exists_isSmoothAt F' x q
  have h1 : G.gradient (fun y => B (u y) (v y)) =ᶠ[𝓝 x] fun y =>
      mapForm n (B.flip (v y)) (F.gradient u y) + mapForm n (B (u y)) (F'.gradient v y) := by
    filter_upwards [hu.eventually_isDiffAt, hv.eventually_isDiffAt] with y hy hy'
    exact PiLp.ext fun i => hB.deriv hy hy' i
  have h2 := hB.flip.extDeriv hv.isDiffAt hu.gradient.isDiffAt (i := i) (j := j)
  have h3 := hB.extDeriv hu.isDiffAt hv.gradient.isDiffAt (i := i) (j := j)
  have h4 (i : Fin n) := (MetricBundle.deriv_congr_of_eventuallyEq h1 i).trans
    (MetricBundle.deriv_add (hB.flip.forms.isDiffAt hv.isDiffAt hu.gradient.isDiffAt)
      (hB.forms.isDiffAt hu.isDiffAt hv.gradient.isDiffAt))
  rw [← G.extDeriv_gradient (hB.isSmoothAt hu hv), ← F.extDeriv_gradient hu,
    ← F'.extDeriv_gradient hv]
  simp only [MetricBundle.extDeriv, h4, PiLp.add_apply, MetricBundle.gradient_apply,
    LinearMap.flip_apply] at h2 h3 ⊢
  linear_combination (norm := module) h2 + h3

/-- **Parallel maps commute with the curvature in a gauge.** -/
theorem IsParallel.gaugeCurvature {L : V →ₗ[ℝ] W} (hL : IsParallel F F' L) (hk : x ∈ T.source k)
    (i j : Fin n) (p : V) : F'.gaugeCurvature k i j x (L p) = L (F.gaugeCurvature k i j x p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨q, rfl⟩ := (F.turn k x).surjective p
  rw [← hL.turn hk, ← F.sum_turn_curvatureMap hk, ← F'.sum_turn_curvatureMap hk]
  simp only [map_sum, map_smul, hL.curvatureMap, hL.turn hk]

/-- **The curvature vanishes on parallel sections.** -/
theorem MetricBundle.gaugeCurvature_eq_zero {u : M → V} (hu : F.IsSmooth u)
    (h0 : F.gradient u = 0) (hk : x ∈ T.source k) (i j : Fin n) :
    F.gaugeCurvature k i j x (F.turn k x (u x)) = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 (a b : Fin n) : F.curvatureMap a b x (u x) = 0 := by
    have h2 : F.forms.gradient 0 x = 0 :=
      gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])
    have h3 (i : Fin n) : F.forms.deriv i 0 x = 0 := congrArg (fun b => b i) h2
    rw [← F.extDeriv_gradient (hu.isSmoothAt x), h0, extDeriv, h3, h3]
    exact sub_self _
  rw [← F.sum_turn_curvatureMap hk]
  simp [h1]

/-- **The curvature on the image of a parallel symbol.** -/
theorem IsParallelSymbol.gaugeCurvature {γ : Fin n → V →L[ℝ] W} (h : IsParallelSymbol F F' γ)
    (hk : x ∈ T.source k) (i j l : Fin n) (p : V) : F'.gaugeCurvature k i j x (γ l p) =
      γ l (F.gaugeCurvature k i j x p) + ∑ m, T.riemann k i j x m l • γ m p := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := (isParallelSymbol_iff.1 h).gaugeCurvature hk i j
    (WithLp.toLp 2 (Pi.single l p) : PiLp 2 fun _ : Fin n => V)
  simp only [ContinuousLinearMap.coe_coe, symbolMap_apply,
    F.forms_gaugeCurvature_apply hk] at h1
  simpa [Pi.single_apply, apply_ite, Finset.sum_add_distrib] using h1

end FurtherProofs.InstantonKnot

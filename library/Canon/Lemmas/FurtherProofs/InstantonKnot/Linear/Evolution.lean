/-
The evolution operator of a path.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderSymbol

/-!
# The evolution operator of a path

The operator `d/dt + D + B(t)` on sections over a cylinder.

* `FurtherProofs.InstantonKnot.MetricBundle.evolution`: the operator.
* `FurtherProofs.InstantonKnot.MetricBundle.eq_sliceTerm`: its zeroth-order part.
* `FurtherProofs.InstantonKnot.IsParallel.compLpL_diracOperator`: parallel maps keep `D`.
-/

open scoped ContDiff
open scoped BoundedContinuousFunction
open MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- A parallel map carries operators with corresponding symbols to each other. -/
theorem IsParallel.compLpL_diracOperator {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {F : MetricBundle T V} {F' : MetricBundle T V'} {ρ : V →L[ℝ] V'} (hρ : IsParallel F F' ρ)
    {γ : Fin n → V →L[ℝ] W} {γ' : Fin n → V' →L[ℝ] W'} {σ : W →L[ℝ] W'}
    (h : ∀ i p, σ (γ i p) = γ' i (ρ p)) {Φ : F.jets →L[ℝ] F'.jets}
    (hΦ : ∀ (J : F.jets) (u : M → V), F.IsJet J.1 u → F'.IsJet (Φ J).1 fun x => ρ (u x))
    (J : F.jets) : σ.compLpL 2 T.volume (F.diracOperator γ 0 J) = F'.diracOperator γ' 0 (Φ J) := by
  refine MetricBundle.jets_induction (P := fun J => σ.compLpL 2 T.volume (F.diracOperator γ 0 J) =
    F'.diracOperator γ' 0 (Φ J)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun J u _ hJ => Lp.ext ?_) J
  filter_upwards [σ.coeFn_compLpL (F.diracOperator γ 0 J), hJ.coeFn_diracOperator γ,
    (hΦ J u hJ).coeFn_diracOperator γ'] with x h1 h2 h3
  rw [h1, h2, h3, map_sum]
  exact Finset.sum_congr rfl fun i _ => (h i _).trans
    (congrArg (γ' i) (hρ.deriv (hJ.isSmooth.isDiffAt x) i).symm)

end Bundle

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

namespace MetricBundle

variable (F β B) in
/-- The operator `d/dt + D + B(t)` over the cylinder for an operator `D` with the symbol `β`. -/
def evolution : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume :=
  F.cylinder.diracOperator (cylinderSymbol β) 0 + F.sliceTerm B ∘L F.cylinder.jetValue

/-- The operators `B(t)` on smooth sections. -/
theorem eq_sliceTerm {f g : Lp V 2 T.cylinder.volume} {u w : ℝ × N → V} (hu : F.cylinder.IsSmooth u)
    (hf : f =ᵐ[T.cylinder.volume] u) (hw : F.cylinder.IsSmooth w)
    (hg : g =ᵐ[T.cylinder.volume] w)
    (h : ∀ t, B t (hu.path t : Completion (SmoothSection F)) = hw.path t) :
    g = F.sliceTerm B f := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [hw.coeFn_sliceEquiv hg, coeFn_sliceEquiv_sliceTerm B f, hu.coeFn_sliceEquiv hf]
    with t h1 h2 h3
  rw [h1, h2, h3, h]

end MetricBundle

end Slice

end FurtherProofs.InstantonKnot

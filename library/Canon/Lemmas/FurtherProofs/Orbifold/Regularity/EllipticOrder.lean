/-
Operators of Dirac type over orbifolds gain one derivative.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SupBound

/-!
# Operators of Dirac type gain one derivative

An operator `D u = ∑ i, γ i (∇ i u)` of Dirac type bounds the covariant derivatives of a smooth
section `u` up to the order `m + 1` on a compact set by those of `u` and of `D u` up to the order
`m` on a larger one.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_orderSize_field_le`: derivatives of images under
  fields of linear maps which are smooth on the manifold.
* `FurtherProofs.Orbifold.IsParallelSymbol.exists_eLpNorm_orderSize_succ_le`: the gain.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {K K' : Set X}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- **Derivatives of images** under a smooth field of linear maps, on a compact set. -/
theorem MetricBundle.exists_orderSize_field_le {Y : X → V →L[ℝ] W}
    (hY : ∀ u, F.cover.IsSmooth u → F'.cover.IsSmooth fun y => Y (proj y) (u y)) (hK : IsCompact K)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      F'.orderSize m (fun y => Y y (u y)) x ≤ C * F.orderSize m u x := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  obtain ⟨C, hC⟩ := InstantonKnot.MetricBundle.exists_orderSize_field_le hY hL m
  refine ⟨C, fun u hu x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hKL hx
  have h : F'.IsSmooth fun y => Y y (u y) := hY _ hu
  rw [h.orderSize_proj, hu.orderSize_proj]
  exact hC _ hu y (interior_subset hy)

/-- **An operator of Dirac type gains one derivative.** -/
theorem IsParallelSymbol.exists_eLpNorm_orderSize_succ_le [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [BorelSpace X] {γ : Fin n → V →L[ℝ] W} (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hK : IsCompact K) (hKK : K ⊆ interior K') (m : ℕ) : ∃ C : ℝ≥0, ∀ u,
      F.IsSmooth u → eLpNorm (F.orderSize (m + 1) u) 2 (T.volume.restrict K) ≤
        C * (eLpNorm (F.orderSize m u) 2 (T.volume.restrict K') +
          eLpNorm (F'.orderSize m fun x => ∑ i, γ i (F.deriv i u x)) 2 (T.volume.restrict K')) := by
  obtain ⟨L, L', hL, hL', hLL, -, -, h1, C, hC1, hC⟩ := T.exists_compact_pair hK hKK
  obtain ⟨D, hD⟩ :=
    InstantonKnot.IsParallelSymbol.exists_eLpNorm_orderSize_succ_le h hγ hL hL' hLL m
  refine ⟨D * C, fun u hu => (hu.eLpNorm_orderSize_le h1).trans ((hD _ hu).trans ?_)⟩
  have h2 : (fun x => ∑ i, γ i (F.deriv i u x)) ∘ proj = fun y : Cover I X =>
      ∑ i, γ i (F.cover.deriv i (u ∘ proj) y) := by
    simp only [← hu.deriv_comp_proj]
    rfl
  have h3 : F'.IsSmooth fun x => ∑ i, γ i (F.deriv i u x) :=
    (congrArg F'.IsSmooth (funext fun x => InstantonKnot.symbolMap_apply _ _)).mp
      ((isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient hu))
  rw [ENNReal.coe_mul, mul_assoc, mul_add (C : ℝ≥0∞), ← h2]
  exact mul_le_mul' le_rfl (add_le_add (hu.eLpNorm_orderSize_comp_proj_le hC1 hC one_le_two)
    (h3.eLpNorm_orderSize_comp_proj_le hC1 hC one_le_two))

end FurtherProofs.Orbifold

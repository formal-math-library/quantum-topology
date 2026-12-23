/-
The spectral flow to a gauge transform over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.GaugeFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.ChernSimons
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.CoverFlow

/-!
# The spectral flow to a gauge transform

Let an orbifold of dimension three be the quotient of a closed manifold by involutions, with `n`
sheets.  Over the manifold the spectral flow of the extended Hessians from a connection to a gauge
transform of it is eight times the difference of the values of the Chern-Simons function.  This flow
is `n` times the flow over the orbifold, and twice this difference is `n` times the difference over
the orbifold.  So the flow over the orbifold is four times the difference of the values.

## Main result

* `FurtherProofs.Orbifold.IsSliceFlow.eq_four_mul`: the flow to a gauge transform.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot (inner_pairSymbol isDiracSymbol_pairSymbol pairSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- The spectral flow to a gauge transform over a closed manifold. -/
private theorem exists_isSliceFlow_gaugeTransform {N : Type} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
    {T : InstantonKnot.MetricFrame I N 3} {F : InstantonKnot.QuaternionBundle T}
    {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : N → ℍ[ℝ]} (hE : finrank ℝ E = 3)
    (ha : F.IsConnection a) (hb : F.IsConnection b) (hu : u ∈ F.gaugeGroup)
    (h : F.gaugeTransform u a = b) : ∃ l : ℤ, F.chernSimonsDifference a b = l ∧
      InstantonKnot.IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian ha.1) (F.hessian hb.1)
        (8 * l) := by
  subst h
  obtain ⟨l, hl, hl'⟩ := (0 : InstantonKnot.SliceTerm F).exists_hessianFlow_gaugeTransform hE ha hu
  have h0 {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) :
      (0 : InstantonKnot.SliceTerm F).hessian hb = F.hessian hb.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  have h1 := ((0 : InstantonKnot.SliceTerm F).exists_isExtension_hessian ha).choose_spec
  have h2 := ((0 : InstantonKnot.SliceTerm F).exists_isExtension_hessian hb).choose_spec
  have h3 : InstantonKnot.IsSliceFlow pairSymbol ((0 : InstantonKnot.SliceTerm F).hessian ha)
      ((0 : InstantonKnot.SliceTerm F).hessian hb) (8 * l) := ⟨_, _, h1, h2, hl'⟩
  rw [h0, h0] at h3
  exact ⟨l, hl, h3⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [OrbifoldSpace I X] [IsInvolutive I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]} {k : ℤ}

/-- **The spectral flow to a gauge transform** is four times the difference of the values of the
Chern-Simons function. -/
theorem IsSliceFlow.eq_four_mul (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup)
    (h : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1)
      (F.hessian (hA.gaugeTransform hu).1) k) :
    (k : ℝ) = 4 * F.chernSimonsDifference A (F.gaugeTransform u A) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · have h1 : F.hessian (hA.gaugeTransform hu).1 = F.hessian hA.1 :=
      LinearMap.ext fun v => DFunLike.ext _ _ isEmptyElim
    have h2 := QuaternionBundle.isSymmetric_hessian hA.1
    rw [h1] at h
    have h3 := h.unique (h.add F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
      inner_pairSymbol h2 h2 h2 h)
    obtain rfl : k = 0 := by lia
    simp [QuaternionBundle.chernSimonsDifference, integral_of_isEmpty]
  have hE : finrank ℝ E = 3 := (finrank_eq_card_basis ((T.cover.isLocalFrameOn _).toBasisAt
    (T.cover.mem_source_index (lift x)))).trans (Fintype.card_fin 3)
  obtain ⟨s, hs, hs', hk⟩ := h.exists_onCover hA hu
  obtain ⟨l, hl, hl'⟩ := exists_isSliceFlow_gaugeTransform hE
    (QuaternionBundle.isConnection_comp_proj_iff.2 hA)
    (QuaternionBundle.isConnection_comp_proj_iff.2 (hA.gaugeTransform hu))
    (QuaternionBundle.comp_proj_mem_gaugeGroup hu)
    (QuaternionBundle.gaugeTransform_comp_proj hu.1 A).symm
  have h1 : (s.card : ℤ) * k = 8 * l := hk.unique hl'
  have h2 := QuaternionBundle.chernSimonsDifference_onCover hA (hA.gaugeTransform hu) hs'
  rw [hl] at h2
  have h3 : (s.card : ℝ) * k = 8 * l := by exact_mod_cast h1
  have h4 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  refine mul_left_cancel₀ h4 ?_
  linear_combination h3 + 4 * h2

end FurtherProofs.Orbifold

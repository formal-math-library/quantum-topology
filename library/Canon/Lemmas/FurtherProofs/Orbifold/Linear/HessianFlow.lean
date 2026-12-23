/-
The index of the linearised equation and the spectral flow of the perturbed Hessians over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extension
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndFlow

/-!
# The index and the spectral flow of the Hessians over orbifolds

Let two connections on a four-orbifold with cylindrical ends be constant far out, and let their
slices be non-degenerate there.  The indices of the linearised equation at these connections differ
by the sum over the ends of the spectral flows of the perturbed Hessians between their slices.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.hessianFlow`: the spectral flow between two connections.

## Main result

* `FurtherProofs.Orbifold.IsEndSystem.index_sliceDeriv_sub_eq_sum`: the indices.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (hessianSymbol imaginaryPair_imaginarySymbol imaginarySymbol_zero
  isDiracSymbol_imaginarySymbol)

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N]

/-- The spectral flow of the operators with the symbol `γ` between two parts of order zero. -/
private def MetricBundle.termFlow {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (γ : Fin n → V →L[ℝ] V)
    (K K' : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume) : ℤ :=
  FarTopology.InstantonClosed.boundedFlow F.jetValue (F.diracOperator γ 0) K K'

variable [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The spectral flow of the perturbed Hessians between two connections. -/
def SliceTerm.hessianFlow (S : SliceTerm F) (hA : F.IsConnection A) (hB : F.IsConnection B) : ℤ :=
  F.imaginaryPairs.termFlow
    (fun i => (hessianSymbol ℍ[ℝ] i).restrict (InstantonKnot.QuaternionBundle.hessianSymbol_mem i))
    (S.exists_isExtension_hessian hA).choose (S.exists_isExtension_hessian hB).choose

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {A B : X → FormSpace} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {τ : X → ℝ}
  {Φ : κ → F.End J}
  {P Q : Perturbation F} {R : ℝ} {C D : ℝ≥0}
  {a b : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The indices at connections which are constant far out** and the spectral flows between their
slices. -/
theorem IsEndSystem.index_sliceDeriv_sub_eq_sum (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hR : 0 < R) (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R)
    (hQ : ∀ k, (Φ k).IsSliceTermAfter Q.toFun R) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K) (hB' : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (hD : F.imaginaryForms.IsEmbedded D)
    (ha : ∀ k, (Φ k).bundle.IsConnection (a k)) (hb : ∀ k, (Φ k).bundle.IsConnection (b k))
    (hAa : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (a k y))
    (hBb : ∀ k t y, R < (Φ k).toEnd.sign * t → B ((Φ k).toEnd.map (t, y)) = liftForm (b k y))
    (hka : ∀ k v, (Φ k).term.hessian (ha k) v = 0 → v = 0)
    (hkb : ∀ k v, (Φ k).term.hessian (hb k) v = 0 → v = 0) :
    ((Q.sliceDeriv hB hB' hD 0).toLinearMap.index - (P.sliceDeriv hA hA' hC 0).toLinearMap.index :
      ℝ) = ∑ k, (Φ k).toEnd.sign * (Φ k).term.hessianFlow (ha k) (hb k) := by
  have h1 := h.isEndOperator_sliceDeriv hR hP hA hC ha hA' hAa
  have h2 := h.isEndOperator_sliceDeriv hR hQ hB hD hb hB' hBb
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hA'
  obtain ⟨hm', e'⟩ := Q.exists_sliceDeriv_eq hB hD hB'
  rw [e] at h1 ⊢
  rw [e'] at h2 ⊢
  choose c hc hc' using fun k => SliceTerm.exists_isSliceOperator_hessian (ha k) (hka k)
  choose d hd hd' using fun k => SliceTerm.exists_isSliceOperator_hessian (hb k) (hkb k)
  obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT
    (lt_min (hc k) (hd k))).and self_mem_nhdsWithin).exists
  have h3 := QuaternionBundle.isParallelSymbol_imaginarySymbol.index_sub_index_eq_sum_boundedFlow
    isDiracSymbol_imaginarySymbol h (fun k => (Φ k).isSliceBundle_imaginaryForms)
      (fun k => (Φ k).isSliceBundle_imaginaryValues) (fun p => congrArg _ (imaginarySymbol_zero p))
      (fun k => (Φ k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol
      ((isLayered_fieldMulL hm τ).add (h.isLayered_valueDeriv hR hP hA hC))
      ((isLayered_fieldMulL hm' τ).add (h.isLayered_valueDeriv hR hQ hB hD)) h1 h2 hR
      (fun k => (hc' k).mono (le_of_lt hr0) ((hr k).2.le.trans (min_le_left _ _)))
      (fun k => (hd' k).mono (le_of_lt hr0) ((hr k).2.le.trans (min_le_right _ _))) hr0
      (fun k => ((Φ k).term.exists_isExtension_hessian (ha k)).choose_spec)
      (fun k => ((Φ k).term.exists_isExtension_hessian (hb k)).choose_spec)
  refine Eq.trans ?_ h3
  push_cast
  rfl

end FurtherProofs.Orbifold

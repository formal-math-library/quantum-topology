/-
Orientations of the critical points of a slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndGap

/-!
# Orientations of critical points

The operator on the cylinder that orients an irreducible non-degenerate critical point has no
imaginary eigenvalue at its late end.  So it has a framing.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isFraming_endOperator`: framings of the operator
  of a critical point.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {c : BlownUp Y}

/-- The operators that orient an irreducible non-degenerate critical point converge, the late limit
has no imaginary eigenvalue, and the early one is deformed. -/
theorem exists_isConvergingTerm_endOperator
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsTame he u q)
    (hc : IsNondegenerate he u q c) (hr : c.radius ≠ 0) :
    ∃ (hT : SolvableOperator (freeOperator hn)) (K₀ K₁ K₀' K₁' : End ℝ (FrameFields he SpinorPair))
      (K K' : ℝ → End ℝ (FrameFields he SpinorPair)), IsConvergingTerm hT K₀ K₁ K₀' K₁' K K' ∧
      (∀ τ x y, IsWeakEigenvector (-freeOperator hn + K₁') 0 τ x y → x = 0 ∧ y = 0) ∧
      (∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q
        (Real.smoothTransition (-t)) c (extendedSection.symm ⇑v)) =
          ⇑(K t v - freeOperator hn v)) ∧
      ∀ v : FrameFields he SpinorPair,
        extendedSection (deformedHessian he u q 1 c (extendedSection.symm ⇑v)) =
          ⇑(K₀ v - freeOperator hn v) ∧
        extendedSection (deformedHessian he u q 0 c (extendedSection.symm ⇑v)) =
          ⇑(K₁ v - freeOperator hn v) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨Q₀, Q₁, Q₀', Q₁', hb, hadj, hQ⟩ := exists_deformedHessian_eq hu hu0 hn hq hT hc.1 hr
  have hs1 (t : ℝ) (ht : t ≤ -1) : Real.smoothTransition (-t) = 1 :=
    Real.smoothTransition.one_of_one_le (le_neg.1 ht)
  have hs0 (t : ℝ) (ht : 0 ≤ t) : Real.smoothTransition (-t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  refine ⟨hT, _, _, _, _, _, _, (IsConvergingTerm.const (fun n => (hb n).1) (fun n => (hb n).2.2.1)
    fun v w => (hadj v w).1).add ((IsConvergingTerm.const (fun n => (hb n).2.1)
      (fun n => (hb n).2.2.2) fun v w => (hadj v w).2).smul
        (s := fun t => Real.smoothTransition (-t)) (s₀ := 1) (s₁ := 0)
        (isBddSmooth_of_eventually_const (Real.smoothTransition.contDiff.comp contDiff_neg)
          (fun t ht => hs1 t ht.le) fun t ht => hs0 t (zero_le_one.trans ht.le))
        (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)), fun τ x y h => ?_,
          fun t v => hQ _ v, fun v => ⟨hQ 1 v, hQ 0 v⟩⟩
  · filter_upwards [eventually_le_atBot (-1)] with t ht using (hs1 t ht).symm
  · filter_upwards [eventually_ge_atTop 0] with t ht using (hs0 t ht).symm
  · rw [zero_smul, add_zero] at h
    exact eq_zero_of_isWeakEigenvector hu hu0 hq hc hr (fun v => by simpa using hQ 0 v)
      (fun v w => (hadj v w).1) h

namespace SliceDatum

variable {D : SliceDatum}

/-- **The operator of an irreducible non-degenerate critical point has a framing.** -/
theorem exists_isFraming_endOperator {c : BlownUp D.Slice}
    (hc : IsNondegenerate D.isLocalFrameOn D.field D.perturbation c) (hr : c.radius ≠ 0) :
    ∃ b : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
      b.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c) (weightedPaths D.Slice)
        (weightedPaths D.Slice) (evalForms D.Slice) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨hT, K₀, K₁, K₀', K₁', K, K', h, hgap, hK, -⟩ := exists_isConvergingTerm_endOperator
    D.contMDiff_field D.field_ne_zero hn D.isTame hc hr
  exact exists_isFraming h hgap hK

end SliceDatum

end FurtherProofs.MonopoleKnot

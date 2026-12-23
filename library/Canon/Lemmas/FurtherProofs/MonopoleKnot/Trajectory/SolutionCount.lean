/-
The number of decaying solutions along a flow line without obstructions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.SectionFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Index
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Regular

/-!
# Solutions along a flow line without obstructions

Along a flow line between non-degenerate monopoles without obstructions the decaying solutions of
the extended linear equation have a finite basis.  Their number is the spectral flow of the extended
Hessians from one end to the other.

## Main result

* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_basis`: the theorem.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields boundedFlow diracL isFrameChange_one)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}

/-- **A basis of the decaying solutions** along a flow line without obstructions. -/
theorem IsFlowLine.exists_basis (hz : IsFlowLine e.isFrame u q x y z)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) (hq : IsTame e.isFrame u q)
    (hx : IsMonopole e.isFrame u q x) (hy : IsMonopole e.isFrame u q y)
    (hxN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun x))
    (hyN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun y))
    (h0 : ∀ k, IsObstruction e.isFrame u q z k → k = 0)
    {X X' : Lp SpinorPair 2 (frameVolume e.toFun) →L[ℝ] Lp SpinorPair 2 (frameVolume e.toFun)}
    (hX : IsZeroPart sliceSymbol X (sliceOperator hn hq.isSmoothMap hx.smooth))
    (hX' : IsZeroPart sliceSymbol X' (sliceOperator hn hq.isSmoothMap hy.smooth)) :
    ∃ (n : ℕ) (b : Fin n → ℝ → FrameFields e.isFrame SpinorPair),
      (∃ r > 0, ∀ i, b i ∈ InstantonKnot.weightedPaths hT (-r) r ∧
        InstantonKnot.SolvesPath (freeOperator hn) (fun t => pairTerm hn hq.isSmoothMap
          (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) 0 (b i)) ∧
      (∀ r > 0, ∀ v ∈ InstantonKnot.weightedPaths hT (-r) r,
        InstantonKnot.SolvesPath (freeOperator hn) (fun t => pairTerm hn hq.isSmoothMap
          (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) 0 v →
            ∃! a : Fin n → ℝ, v = ∑ i, a i • b i) ∧
      (n : ℤ) = boundedFlow (SeibergWitten.jetValue e.isFrame SpinorPair)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) X X' := by
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hK := isSmoothTerm_pairTerm hu hu0 hn hq hT
  have hxi := hx.injective_sub_pairTerm (hn := hn) hu hu0 hq hxN
  have hyi := hy.injective_sub_pairTerm (hn := hn) hu hu0 hq hyN
  obtain ⟨n, b, hb, hb', D, L, hDc, hDs, hDi, hDT, hL, hnL⟩ :=
    (hz.isExponentialPath hu hu0 hT hq hx hy hxN hyN).exists_basis hK hc hxi hyi
      fun r hr g hg hgs => by
        obtain ⟨h1, h2⟩ := isObstruction_of_solvesPath hu hu0 hq hz.smooth hz.flow hr hg hgs
        funext t
        have h3 := congrFun (h0 _ h2) (-t)
        simp only [neg_neg] at h3
        exact FrameFields.ext' (extendedSection.symm.injective
          ((Prod.ext (h1 t) h3).trans (map_zero extendedSection.symm).symm))
  refine ⟨n, b, hb, hb', hnL.trans ?_⟩
  obtain ⟨M, hM⟩ := exists_isGradientOf_gradient (he := e.isFrame) hu hu0 hq
  simp only [freeOperator_sub_pairTerm] at hDT hL
  rw [hX.boundedFlow_completion isCliffordSystem_sliceSymbol hX'
    (isSymmetric_sliceOperator _ _ _ hM) (isSymmetric_sliceOperator _ _ _ hM)
    ((hx.isNondegenerate_blowUp_iff hu hu0 hq).1 hxN).2
    ((hy.isNondegenerate_blowUp_iff hu hu0 hq).1 hyN).2 hDc hDs hDi hDT hL, neg_neg]

end FurtherProofs.MonopoleKnot

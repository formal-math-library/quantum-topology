import Canon.Bridge.Proofs.CGP.State.Johnson.PairBand
import Canon.Bridge.Proofs.Heegaard.Tunnel.SaddleParam
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.DAHA.GenusTwo.Curves
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Graphs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.DAHA.GenusTwo.HexagonLoops
import Canon.Lemmas.Surface.CrossOnce
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Have

/-!
# The incidences of the hexagon

## Main results

* `FurtherProofs.DInvariant.GenusTwoDAHA.IsStandardLoopSystem.hexagon_incidence`: neighbouring
  curves of the hexagon cross once and others are disjoint.
* `FurtherProofs.DInvariant.GenusTwoDAHA.isOrientationPreserving_squeeze`: squeezed positive bands
  are positive. -/

open scoped Manifold ContDiff

open Set Function

noncomputable section

namespace FurtherProofs.DInvariant.GenusTwoDAHA

open _root_.GenusTwoDAHA

/-- A band positive on a strip, squeezed into a thinner strip, is positive. -/
theorem isOrientationPreserving_squeeze {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Canon.ManifoldOrientation (𝓡 2) F)
    {b : ℝ × ℝ → F} {r w : ℝ} (hb : Canon.IsBandOn (EuclideanSpace ℝ (Fin 2)) b w) (hr : 0 < r)
    (hrw : r ≤ w) (hp : ∀ q ∈ Canon.strip w, Canon.PreservesOrientationAt
      Canon.Skein.Torus.planeManifoldOrientation o b q) :
    Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o
      fun q : ℝ × ℝ => b (q.1, Canon.squeezeLine r q.2) := fun q => by
  have hσ : ContDiff ℝ ∞ (Canon.squeezeLine r) := Canon.contDiff_squeezeLine r
  have hσ' : 0 < deriv (Canon.squeezeLine r) q.2 := by
    rw [show Canon.squeezeLine r = fun s => r * (2 / Real.pi) * Real.arctan s from rfl,
      ((Real.hasDerivAt_arctan q.2).const_mul (r * (2 / Real.pi))).deriv]
    have := Real.pi_pos
    positivity
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, Canon.squeezeLine r q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (Canon.squeezeLine r) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    hasFDerivAt_fst.prodMk
      ((hσ.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd)
  have hmem : ((q.1, Canon.squeezeLine r q.2) : ℝ × ℝ) ∈ Canon.strip w :=
    (Canon.abs_squeezeLine_lt hr q.2).trans_le hrw
  refine (hp _ hmem).comp (f := fun q : ℝ × ℝ => (q.1, Canon.squeezeLine r q.2)) ?_
    ((hb.contMDiffAt _ hmem).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  show Canon.PreservesOrientation
    (Canon.differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1, Canon.squeezeLine r q.2)) q).toLinearMap
    Canon.Skein.Torus.planeOrientation Canon.Skein.Torus.planeOrientation
  rw [Canon.preservesOrientation_self_iff_det_pos, Canon.differential, mfderiv_eq_fderiv,
    hd.fderiv, Canon.det_of_apply_fst (a := 1) (by simp)]
  simpa using hσ'

/-- The places of the hexagon are those of its loops. -/
private theorem hexIndex_hexLoop : ∀ i : ZMod 6, hexIndex (hexLoop i) = i := by decide

namespace IsStandardLoopSystem

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {Sg : Surface.ClosedOriented S 2} {C : Loop → Set S}

/-- The curves at neighbouring places of the hexagon cross once, and others are disjoint. -/
theorem hexagon_incidence (hC : IsStandardLoopSystem Sg C) (i j : ZMod 6) :
    (HexAdjacent i j → Surface.CrossOnce (C (hexLoop i)) (C (hexLoop j))) ∧
      (i ≠ j → ¬ HexAdjacent i j → Disjoint (C (hexLoop i)) (C (hexLoop j))) := by
  suffices key : ∀ l m : Loop,
      (HexAdjacent (hexIndex l) (hexIndex m) → Surface.CrossOnce (C l) (C m)) ∧
        (l ≠ m → ¬ HexAdjacent (hexIndex l) (hexIndex m) → Disjoint (C l) (C m)) by
    have h := key (hexLoop i) (hexLoop j)
    rw [hexIndex_hexLoop, hexIndex_hexLoop] at h
    exact ⟨h.1, fun hne => h.2 fun e => hne (by
      have := congrArg hexIndex e
      rwa [hexIndex_hexLoop, hexIndex_hexLoop] at this)⟩
  rintro (a | a) (b | b)
  · exact ⟨fun h => absurd h (hexAdjacent_hexIndex a b).1,
      fun hne _ => hC.disjointA fun e => hne (by rw [e])⟩
  · refine ⟨fun h => hC.crossOnce a b (((hexAdjacent_hexIndex a b).2.2.1.1 h).symm),
      fun _ h => ?_⟩
    obtain rfl : b = a := not_not.1 fun e => h ((hexAdjacent_hexIndex a b).2.2.1.2 e)
    exact hC.disjointAB _
  · refine ⟨fun h => (hC.crossOnce b a ((hexAdjacent_hexIndex a b).2.2.2.1 h)).symm,
      fun _ h => ?_⟩
    obtain rfl : b = a := not_not.1 fun e => h ((hexAdjacent_hexIndex a b).2.2.2.2 e)
    exact (hC.disjointAB _).symm
  · exact ⟨fun h => absurd h (hexAdjacent_hexIndex a b).2.1,
      fun hne _ => hC.disjointB fun e => hne (by rw [e])⟩

end IsStandardLoopSystem

end FurtherProofs.DInvariant.GenusTwoDAHA

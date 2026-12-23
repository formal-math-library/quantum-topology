/-
Trajectories near a path of monopoles are zeros of the equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation

/-!
# Trajectories as zeros

A trajectory which is gauge equivalent to a path `b` and a section of class `L²_2` is a zero of the
left side of the equations near `b`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsGaugedPath.add`: another section after a gauge
  transformation.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsEquationMap.apply_eq_zero`: trajectories are zeros.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- The derivatives of a difference. -/
theorem IsSecondJet.sub {J J' : F.secondJets} {v v' : M → V} (h : F.IsSecondJet J.1 v)
    (h' : F.IsSecondJet J'.1 v') : F.IsSecondJet (J - J').1 (v - v') := by
  have h1 : (J - J').1 = J.1 + (-1 : ℝ) • J'.1 := by
    rw [neg_one_smul, ← sub_eq_add_neg]
    rfl
  have h2 : v - v' = fun x => v x + (-1 : ℝ) • v' x := by
    funext x
    rw [neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [h1, h2]
  exact h.add (h'.smul (-1))

/-- A section of class `L²_1` whose values vanish. -/
theorem eq_zero_of_jetValue_ae_eq [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    {J : F.jets} {f : M → V} (h : F.jetValue J =ᵐ[T.volume] f) (hf : f = 0) : J = 0 := by
  refine F.injective_jetValue (Lp.ext ?_)
  rw [map_zero]
  subst hf
  exact h.trans (Lp.coeFn_zero _ _ _).symm

end InstantonKnot.MetricBundle

namespace MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {b z z' : ℝ → MonopoleFloer.Field D.Slice} {x y : MonopoleFloer.Field D.Slice}
  {u v v' w : ℝ × D.Slice → PairSpace} {J J' J'' : D.spinc.pairs.secondJets}

/-- If the pairs `v` and `v' + w` are gauge equivalent near `b`, the second is near the same path. -/
theorem IsGaugedPath.add (h : D.IsGaugedPath b z J v) (h' : D.IsGaugedPath b z' J' v')
    (hw : D.spinc.pairs.IsSecondJet J''.1 w)
    (heq : IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, b) + v' + (v - v'))
      (D.pathEquiv (0, b) + v' + w)) : D.IsGaugedPath b z (J' + J'') (v' + w) := by
  refine ⟨h'.isSecondJet.add hw, ?_⟩
  rw [add_assoc, add_sub_cancel, add_assoc] at heq
  exact (equivalence_isGaugeEquivalent D.metric.cylinder).trans h.isGaugeEquivalent heq

/-- Pairs in the slice are zeros of the gauge fixing. -/
theorem IsFixingMap.apply_eq_zero {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}
    (hB : D.IsFixingMap u B) (hJ : D.spinc.pairs.IsSecondJet J.1 w)
    (hw : SpincBundle.fixing D.metric.cylinder u w = 0) : B J = 0 :=
  MetricBundle.eq_zero_of_jetValue_ae_eq (hB _ _ hJ) hw

/-- **Trajectories are zeros** of the equations. -/
theorem IsEquationMap.apply_eq_zero {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
    (hF : D.IsEquationMap b p F) (hp : IsTame D.isLocalFrameOn D.field p)
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) (h : D.IsGaugedPath b z J v) : F J = 0 :=
  MetricBundle.eq_zero_of_jetValue_ae_eq (hF _ _ h.isSecondJet)
    (equation_eq_zero hp hz h.isGaugeEquivalent)

end MonopoleKnot.SliceDatum

end FurtherProofs

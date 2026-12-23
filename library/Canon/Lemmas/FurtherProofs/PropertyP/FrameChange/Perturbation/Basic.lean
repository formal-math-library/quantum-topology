/-
A perturbation of the equation of anti-self-duality in a second frame.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces.Core
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Perturbations in a second frame: basic lemmas

A perturbation for the frame `e` is one for every frame `f` such that the matrices of the two frames
in each other are bounded with all derivatives.  It may be multiplied by a bounded matrix of
functions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.PropertyP

/-- A majorant for an equivalent measure. -/
def Majorant.change {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (m : Majorant μ)
    {c c' : ℝ≥0} (hν : ν ≤ (c : ℝ≥0∞) • μ) (hμ : μ ≤ (c' : ℝ≥0∞) • ν) (hc : 1 ≤ c) (hc' : 1 ≤ c') :
    Majorant ν where
  toFun := m.toFun
  bound := c * (m.bound * c')
  mono := m.mono
  add_le := m.add_le
  smul := m.smul
  measurable := m.measurable
  eLpNorm_le hf hp := by
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    exact (eLpNorm_le_mul_of_le_smul hν hc hp _).trans (mul_le_mul_right ((m.eLpNorm_le hf hp).trans
      (mul_le_mul_right (eLpNorm_le_mul_of_le_smul hμ hc' hp _) _)) _)

end FurtherProofs.PropertyP

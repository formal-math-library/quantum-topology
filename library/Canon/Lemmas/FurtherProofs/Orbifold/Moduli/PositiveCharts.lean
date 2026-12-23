/-
Positive parametrisations of the solutions on four-orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.ExistsSmoothChart
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.RegularChart
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Ends

/-!
# Positive parametrisations of the solutions on orbifolds with ends

Each solution is gauge equivalent to one with bounded derivatives.  If the perturbation is smooth,
then the small solutions near it have a parametrisation, and so the solutions with given limits and
a given dimension have charts which fit to their orientation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsRegularUpTo.exists_isSmoothChart`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsRegularUpTo.exists_isPositiveChart`: the
  charts.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory Module Metric
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsZeroChart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {x : ∀ k, (N k).CriticalClass} {k : ℕ}

variable {W : F.Ends N ε}

/-- Each solution is gauge equivalent to one with a parametrisation of the small solutions near
it. -/
theorem exists_mk_eq_isZeroChart (hW : W.IsRegularUpTo P k)
    (hP : P.IsSmoothTerm) (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) :
    ∃ y : P.problem.SolutionSpace (W.ofDimension P.problem x k),
      (OrbitSpace.mk y : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk z ∧
        ∃ (C : ℝ≥0) (hC : F.imaginaryForms.IsEmbedded C), ∃ r > 0,
          ∃ j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets, IsZeroChart (fun J =>
            P.sliceMap y.isSolution.isField.1 y.isSolution.isField.2 hC J = 0) univ r j := by
  have := fun k => (hW.isMorse k).connectedSpace
  obtain ⟨g, hg, h1⟩ := W.exists_orderSize_le (fun k => (hW.isMorse k).isRegular)
    z.isSolution.isField.1 z.mem.1
    (Family.IsAdapted.exists_isSolutionAfter hW.isCylindrical.isAdapted z.isSolution.isField.1
      z.isSolution.equation_eq_zero)
  obtain ⟨K, hK⟩ := h1 1
  have hB : F.theory.IsField (F.gaugeTransform g z.field) :=
    ⟨z.isSolution.isField.1.gaugeTransform hg, K, fun y => enorm_le_coe.1
      ((F.forms.enorm_le_orderSize 1 _ y).trans (hK y))⟩
  let y : P.problem.SolutionSpace (W.ofDimension P.problem x k) :=
    ⟨((), F.gaugeTransform g z.field), Problem.IsInvariant.mem_solutions z.2 hB ⟨g, hg, rfl⟩⟩
  obtain ⟨D, hD⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hD
  obtain ⟨R, hR⟩ := W.isEndSystem.exists_isCurvatureBound
    fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨R', hR'⟩ := W.exists_isCurvatureBound_forms
  obtain ⟨h2, h3, h4⟩ := (hW.isRegularPoint le_rfl y).isFredholm_sliceDeriv hB.1 hB.2 hC
  exact ⟨y, OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2
    ⟨rfl, QuaternionBundle.IsGaugeEquivalent.symm ⟨g, hg, rfl⟩⟩), _, hC,
    hP.exists_isZeroChart W.isEndSystem.isSecondExhaustion hR hR' hD hB.1 hK hB.2 hC h2 h3 h4
      Filter.univ_mem⟩

variable (hW : W.IsRegularUpTo P k) (hP : P.IsSmoothTerm) (hE : finrank ℝ E = 4)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
include hW hP hE hM

/-- **Smooth parametrisations of the solutions** on an orbifold with ends. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isSmoothChart
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) :
    ∃ r > 0, ∃ γ : EuclideanSpace ℝ (Fin k) →
      P.problem.SolutionSpace (W.ofDimension P.problem x k),
        (OrbitSpace.mk (γ 0) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk z ∧
          Problem.IsSmoothChart (P := P.problem) (k := k) (ball 0 r) γ ∧
            LocallyLipschitzOn (ball 0 r) γ := by
  obtain ⟨y, hy, C, hC, r, hr, j, hj⟩ := exists_mk_eq_isZeroChart hW hP z
  obtain ⟨r', hr', hr'r, γ, rfl, hγ, h5⟩ := hW.exists_isSmoothChart_of_isZeroChart hE hM y hC hr hj
  exact ⟨r', hr', γ, hy, hγ, Perturbation.locallyLipschitzOn hC h5 fun s hs =>
    (hj.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hr'r hs))).of_le
      (by exact_mod_cast le_top)⟩

end FurtherProofs.Orbifold

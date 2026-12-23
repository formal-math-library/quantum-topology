/-
Positive parametrisations of the solutions on four-manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsPositiveChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryVolume

/-!
# Positive parametrisations of the solutions on manifolds with ends

Each solution is gauge equivalent to one with bounded derivatives.  If the perturbation is smooth,
then the small solutions near it have a parametrisation, and so the solutions with given limits and
a given dimension have charts which fit to their orientation.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isCurvatureBound_forms`: the curvature
  of the forms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_isSmoothChart`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_isPositiveChart`: the
  charts.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {x : ∀ k, (N k).CriticalClass} {k : ℕ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The curvature of the bundle of forms is bounded on manifolds with ends. -/
theorem QuaternionBundle.Ends.exists_isCurvatureBound_forms (W : F.Ends N ε) :
    ∃ R, F.imaginaryForms.forms.IsCurvatureBound R := by
  obtain ⟨R, hR⟩ := F.imaginaryForms.forms.exists_norm_curvatureMap_le
    (W.isEndSystem.isCompact_le 0)
  have hG (k : κ) : (N k).bundle.cylinder.imaginaryForms.forms.IsIdentification
      F.imaginaryForms.forms (W.toEnd k).toEnd.map :=
    ((W.toEnd k).isIdentification.forms.restrict _ _).forms
  have hF (k : κ) (c : ℝ) : (N k).bundle.cylinder.imaginaryForms.forms.IsIdentification
      (N k).bundle.cylinder.imaginaryForms.forms (translate (N k).Slice c) :=
    (((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _).forms
  choose C hC using fun k => (N k).bundle.cylinder.imaginaryForms.forms.exists_norm_curvatureMap_le
    (isCompact_singleton.prod isCompact_univ : IsCompact (({0} : Set ℝ) ×ˢ univ))
  obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
  refine ⟨|max R C₀|, MetricBundle.isCurvatureBound_of_curvatureMap (abs_nonneg _) fun x i j => ?_⟩
  refine le_trans ?_ (le_abs_self _)
  obtain hx | hx := le_or_gt (W.time x) 0
  · exact (hR x hx i j).trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    refine (congrArg norm (((hF k (-p.1)).curvatureMap_eq (mem_univ p) i j).symm.trans
      ((hG k).curvatureMap_eq hp i j))).ge.trans ?_
    exact (hC k _ ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩ i j).trans
      ((hC₀ ⟨k, rfl⟩).trans (le_max_right _ _))

variable {W : F.Ends N ε}

/-- Each solution is gauge equivalent to one with a parametrisation of the small solutions near
it. -/
theorem exists_mk_eq_isZeroChart [I.Boundaryless] (hW : W.IsRegularUpTo P k)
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

variable [I.Boundaryless] (hW : W.IsRegularUpTo P k) (hP : P.IsSmoothTerm) (hE : finrank ℝ E = 4)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
include hW hP hE hM

/-- **Smooth parametrisations of the solutions** on a manifold with ends. -/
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

/-- **Positive parametrisations of the solutions** on a manifold with ends. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isPositiveChart
    (o : (P.family Unit).Signs (W.withLimits x)) (hk : k ≠ 0)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) :
    ∃ r > 0, ∃ γ : EuclideanSpace ℝ (Fin k) →
      P.problem.SolutionSpace (W.ofDimension P.problem x k),
        (OrbitSpace.mk (γ 0) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk z ∧
          Problem.IsPositiveChart (P := P.problem) (k := k) o.sgn (ball 0 r) γ ∧
            LocallyLipschitzOn (ball 0 r) γ := by
  obtain ⟨y, hy, C, hC, r, hr, j, hj⟩ := exists_mk_eq_isZeroChart hW hP z
  obtain ⟨r', hr', j', hj', γ, rfl, hγ, h5⟩ :=
    hW.exists_isPositiveChart_of_isZeroChart hE hM o hk y hC hr hj
  exact ⟨r', hr', γ, hy, hγ, Perturbation.locallyLipschitzOn hC h5 fun s hs =>
    (hj'.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hs)).of_le (by exact_mod_cast le_top)⟩

end FurtherProofs.InstantonKnot

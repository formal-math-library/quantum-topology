/-
Slices through the solutions on a four-manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume

/-!
# Slices through solutions

On a four-manifold with ends the equation on forms of class `L²_1` near a solution is a slice of the
space of solutions.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.isSliceMap_sliceMap`: the equation with gauge fixing.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isSlice`: the slices.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A a : M → FormSpace}
  {C : ℝ≥0}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The equation with gauge fixing near a solution. -/
private theorem sliceEquation_eq (hA : P.problem.IsSolution ((), A)) (ha : F.IsConnection a)
    (x : M) : P.problem.sliceEquation ((), A) ((), a) x = F.deformation A a x +
      (1 / 2 : ℝ) • formBracket (a x) (a x) + (P.toFun (A + a) x - P.toFun A x) := by
  have h1 (B : M → FormSpace) : P.problem.equation ((), B) x =
      F.theory.equation 1 B x + P.toFun B x :=
    congrArg (F.theory.equation 1 B x + ·) (congrFun (congrFun (P.family_term ()) B) x)
  have h2 : F.theory.equation 1 A x = -P.toFun A x :=
    eq_neg_of_add_eq_zero_left ((h1 A).symm.trans (congrFun hA.equation_eq_zero x))
  have h3 := QuaternionBundle.equation_add_fixing (F := F) 1 (hA.isField.1.1.isSmoothAt x)
    (ha.1.isSmoothAt x)
  rw [QuaternionBundle.deformation_stretch isOpen_univ (fun _ _ => rfl) (mem_univ x) A
    (ha.1.isSmoothAt x), h2, MetricFrame.Stretch.components_of_eq_one _ a rfl] at h3
  show P.problem.equation ((), A + a) x + F.theory.fixing 1 A a x = _
  rw [h1, add_right_comm, h3]
  abel

omit [T2Space M] [SigmaCompactSpace M] in
/-- **The equation on forms of class `L²_1`** near a solution. -/
theorem Perturbation.isSliceMap_sliceMap (hA : P.problem.IsSolution ((), A))
    (hC : F.imaginaryForms.IsEmbedded C) :
    P.problem.IsSliceMap ((), A) fun v : Unit × F.imaginaryForms.jets =>
      (P.sliceMap hA.isField.1 hA.isField.2 hC v.2, ()) where
  continuous := Continuous.prodMk (Continuous.comp (continuous_iff_continuousAt.2 fun J =>
    (hasFDerivAt_sliceMap hA.isField.1 hA.isField.2 hC J).continuousAt) continuous_snd)
      continuous_const
  apply_eq _ J w hJ := by
    refine ⟨?_, rfl⟩
    filter_upwards [toForm_sliceMap (P := P) hA.isField.1 hA.isField.2 hC hJ] with x hx
    exact hx.trans (sliceEquation_eq hA (QuaternionBundle.isConnection_toForm hJ.isSmooth) x).symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {d : ℤ} {x : ∀ k, (N k).CriticalClass}

/-- **Slices near a solution.** -/
theorem QuaternionBundle.Ends.exists_isSlice (hN : ∀ k, (N k).term.IsRegular)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x d))
    (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ U, P.problem.IsSlice (F.sliceSpaces (P.family Unit).isSmoothFamily_metric
      (P.family Unit).isCompact_core fun l _ hx => (P.family Unit).metric_eq_one l hx)
        F.boundedGaugeGroup (fun y : P.problem.SolutionSpace (W.ofDimension P.problem x d) =>
          (y.parameter, y.field)) z
        (fun v => (P.sliceMap z.isSolution.isField.1 z.isSolution.isField.2 hC v.2, ())) U := by
  have hc : F.theory.IsCondition fun (_ : Unit) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_contDiff (contDiff_const (c := ()))
  have hz : P.problem.IsSolution (z.parameter, z.field) := z.isSolution
  have hΨ := P.isSliceMap_sliceMap hz hC
  obtain ⟨Ψ, hΨ2, hΨ'⟩ := (P.family Unit).exists_isSliceMap hc hz.isField (by
    rw [hz.equation_eq_zero]
    exact .zero) hC
  obtain rfl := hΨ.eq hΨ'
  obtain ⟨_, hG⟩ := W.exists_hasGap hM (fun k B _ f hf hf0 h0 =>
    (hN k).eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace f, hf0⟩ h0) z.isSolution.isField.1 z.mem.1
  exact Family.exists_isSlice hc W z hG
    (Family.eventually_mem_ofDimension hc W z.isSolution z.mem) hΨ' (hΨ2.of_le one_le_two)

end FurtherProofs.InstantonKnot

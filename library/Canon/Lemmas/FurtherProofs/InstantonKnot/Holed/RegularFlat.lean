/-
Flat connections with limits are the regular anti-self-dual connections of dimension zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.OddEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FlatRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.RegularSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactorUnion

/-!
# Flat connections are regular

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.curvature_eq_zero`: regular anti-self-dual
  connections of dimension zero are flat.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isRegular_of_curvature_eq_zero`: flat
  connections are regular anti-self-dual connections of dimension zero.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace QuaternionBundle.Ends

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace}

/-- The curvature of the surfaces is bounded if the slices are flat. -/
private theorem exists_abs_le (W : F.Ends N ε) (hN : ∀ k, (N k).frame.IsParallel) {κ' : M → ℝ}
    (hT : T.HasPlaneFactor κ') : ∃ C, ∀ y, |κ' y| ≤ C := by
  obtain ⟨C, hC⟩ := hT.exists_abs_le (W.isEndSystem.isCompact_le 0)
  refine ⟨max C 0, fun y => ?_⟩
  rcases le_or_gt (W.time y) 0 with h | h
  · exact (hC y h).trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h
    exact (congrArg abs ((hN k).cylinder.hasPlaneFactor.eq_of_isIdentification hT
      (W.toEnd k).isIdentification.toIsIdentification hp).symm).trans_le
        (abs_zero.trans_le (le_max_right C 0))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [Finite κ]

/-- Anti-self-dual connections with limits have finite energy. -/
private theorem integrable_energyDensity (hA : F.IsSolution 0 A)
    (hx : A ∈ W.withLimits x) (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) :
    Integrable (F.energyDensity A) T.volume := by
  have h1 (i : Fin 3) (y : M) : F.selfDualCurvature A i y = 0 :=
    (add_zero _).symm.trans (hA.selfDualCurvature_add i y)
  refine ⟨(continuous_energyDensity hA.1).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (F.energyDensity_nonneg A))]
  refine (lintegral_mono fun y => (F.energyDensity_le W.time A y).trans_eq
    (by simp [h1] : _ = 3 * F.endDensity W.time A y)).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_lt_top (by finiteness) (lintegral_endDensity_lt_top hA.1 hx h)

variable [SigmaCompactSpace M]

/-- The linearised problem without a perturbation. -/
private theorem linearization_apply (W : F.Ends N ε) (hA : F.theory.IsField A)
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (0 : Perturbation F).problem.IsLinearization ((), A) L)
    (v : Unit × F.imaginaryForms.jets) : L v = (F.deformationOperator hA.1 hA.2 v.2, ()) := by
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  refine (Perturbation.linearization_apply hL hA.1 hA.2 hC v).trans ?_
  rw [Perturbation.sliceDeriv_eq_deformationOperator (fun _ _ => rfl) hC hA.1 hA.2]

/-- **Regular anti-self-dual connections of dimension zero are flat.** -/
theorem curvature_eq_zero (hT : T.IsParallelVector 2) (hW : W.IsRegularUpTo 0 0)
    (hA : ((), A) ∈ (0 : Perturbation F).problem.solutions
      (W.ofDimension (0 : Perturbation F).problem x 0)) (i j : Fin 4) (y : M) :
    F.curvature A i j y = 0 := by
  obtain ⟨L, hL, hi⟩ := (hW.isRegularTo x).isRegular ⟨hA.1, hA.2.1⟩ hA.2.2 le_rfl
  have h1 : F.IsSolution 0 A := Family.isSolution_of_metric_eq_one
    (P := (0 : Perturbation F).family Unit) (fun _ => rfl) (Perturbation.family_term _ ()).symm hA.1
  obtain ⟨R, hR⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryForms
  have h2 := W.linearization_apply hA.1.isField hL
  exact hT.curvature_eq_zero W.isEndSystem.isExhaustion hR h1.1 hA.1.isField.2
    (fun i y => (add_zero _).symm.trans (h1.selfDualCurvature_add i y))
    (W.integrable_energyDensity h1 hA.2.1 fun k => hW.isCylindrical.isAdapted.exists_isSolutionAfter
      h1.1 hA.1.equation_eq_zero k) (fun v w hvw => congrArg Prod.snd (hi.injective
        ((h2 ((), v)).trans ((congrArg (·, ()) hvw).trans (h2 ((), w)).symm)))) i j y

/-- **Flat connections** are regular anti-self-dual connections of dimension zero. -/
theorem isRegular_of_curvature_eq_zero {κ' : M → ℝ} (hT : T.HasPlaneFactor κ')
    (hN : ∀ k, (N k).frame.IsParallel) (hW : ∀ d, W.IsRegularUpTo 0 d) (hA : F.theory.IsField A)
    (hx : A ∈ W.withLimits x) (h0 : ∀ i j y, F.curvature A i j y = 0) :
    (0 : Perturbation F).problem.IsSolution ((), A) ∧
      (0 : Perturbation F).problem.IsRegular ((), A) := by
  have h1 : (0 : Perturbation F).problem.IsSolution ((), A) := by
    refine ⟨hA, funext fun y => ?_, rfl⟩
    show F.theory.equation 1 A y + ((0 : Perturbation F).family Unit).term () A y = 0
    rw [equation_of_eq_one (fun _ => rfl) (hA.1.1.isSmoothAt y), Perturbation.family_term]
    exact PiLp.ext (Fin.cases (add_zero _) fun i => (add_zero _).trans (by
      simp [selfDualCurvature, PropertyP.selfDual, h0]))
  obtain ⟨A₀, R, hA₀, hn, h⟩ := id hx
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  have hm : MemLp ((0 : Perturbation F).problem.equation ((), A)) 2 T.volume :=
    h1.equation_eq_zero ▸ .zero
  obtain ⟨L, hL, hF, -⟩ := W.hasDimension_of_memLp (P := (0 : Perturbation F).family Unit)
    (hW 0).isCylindrical.isAdapted (fun k => ((hW 0).isMorse k).isRegular) hA₀ h
    (W.exists_norm_le hA₀ h) hC hA hn (fun _ => Matrix.PosDef.one)
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) hm
  have hs : Function.Surjective L := (hW _).isRegularTo x _ ⟨h1, hx⟩ L hL hF le_rfl
  obtain ⟨C, hC'⟩ := W.exists_abs_le hN hT
  have h2 := W.linearization_apply hA hL
  have h3 := hT.injective_deformationOperator hA.1 hA.2 W.isEndSystem.isExhaustion hC' h0 <| by
    intro v
    obtain ⟨w, hw⟩ := hs (v, ())
    exact ⟨w.2, congrArg Prod.fst ((h2 w).symm.trans hw)⟩
  refine ⟨h1, L, hL, .ofBijective L ?_ (LinearMap.range_eq_top.2 hs), rfl⟩
  exact LinearMap.ker_eq_bot.2 fun v w hvw =>
    Prod.ext rfl (h3 (congrArg Prod.fst ((h2 v).symm.trans (hvw.trans (h2 w)))))

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot

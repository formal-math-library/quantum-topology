/-
The derivative of the equation of monopole trajectories as a map of Banach spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative

/-!
# The derivative of the equations

The perturbed Seiberg-Witten equations on the cylinder are a map from sections of class `L²_2` to
sections of class `L²_1`.  Its derivative is the derivative of the equations at each point: the
linearised Seiberg-Witten equations and the derivative of the perturbation on the slices.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.jetValue_fderiv_of_hasDerivAt`: derivatives of maps
  between spaces of sections.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsEquationMap.jetValue_fderiv`: the derivative of the
  equations.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- The derivative of a map from the sections of class `L²_2` to those of class `L²_1` is the
derivative at each point. -/
theorem jetValue_fderiv_of_hasDerivAt {Ψ : F.secondJets → F'.jets} {f : (M → V) → M → W}
    (hf : ∀ (J : F.secondJets) v, F.IsSecondJet J.1 v → F'.jetValue (Ψ J) =ᵐ[T.volume] f v)
    {J K : F.secondJets} {v w : M → V} (hΨ : DifferentiableAt ℝ Ψ J) (hJ : F.IsSecondJet J.1 v)
    (hK : F.IsSecondJet K.1 w) {g : M → W}
    (hg : ∀ x, HasDerivAt (fun s : ℝ => f (fun y => v y + s • w y) x) (g x) 0) :
    F'.jetValue (fderiv ℝ Ψ J K) =ᵐ[T.volume] g :=
  ae_eq_of_hasDerivAt (F'.jetValue.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hΨ.hasFDerivAt.hasLineDerivAt K)) (.id ℝ W) (fun s => hf (J + s • K) _ (hJ.add (hK.smul s)))
      (ae_of_all _ hg)

end InstantonKnot.MetricBundle

namespace MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {b : ℝ → MonopoleFloer.Field D.Slice} {u v w : ℝ × D.Slice → PairSpace}
  {J K : D.spinc.pairs.secondJets} {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}

/-- The derivative of the perturbation on the slices along a smooth section, at each point. -/
theorem hasDerivAt_slices (hp : IsSmoothMap p) (hu : D.spinc.pairs.IsSmooth u)
    (hw : D.spinc.pairs.IsSmooth w) (x : ℝ × D.Slice) :
    HasDerivAt (fun s : ℝ => D.pathEquiv (0, fun t => p ((D.pathEquiv.symm (u + s • w)).2 t)) x)
      (D.pathEquiv (0, fun t => fieldDerivative p ![(D.pathEquiv.symm w).2 t]
        ((D.pathEquiv.symm u).2 t)) x) 0 := by
  have h1 (s : ℝ) : (fun t => p ((D.pathEquiv.symm (u + s • w)).2 t)) =
      fun t => p ((D.pathEquiv.symm u).2 t + s • (D.pathEquiv.symm w).2 t) :=
    funext fun t => congrArg p (D.neck.slice_add_smul u w s t)
  have h2 := hp.hasDerivAt_line
    (SpincBundle.Neck.isSmoothField_slice (N := D.neck) hu (mem_univ x.1))
      (SpincBundle.Neck.isSmoothField_slice (N := D.neck) hw (mem_univ x.1)) x.2
  simp only [h1]
  exact hasDerivAt_toPath _ _ _ h2.1 h2.2

/-- The derivative of the equations along a smooth section, at each point. -/
theorem hasDerivAt_equation_add_smul (hp : IsSmoothMap p) (hu : D.spinc.pairs.IsSmooth u)
    (hw : D.spinc.pairs.IsSmooth w) (x : ℝ × D.Slice) :
    HasDerivAt (fun s : ℝ => D.equation p (u + s • w) x)
      (D.spinc.linearisation u w x - SpincBundle.fixing D.metric.cylinder u w x +
        D.pathEquiv (0, fun t => fieldDerivative p ![(D.pathEquiv.symm w).2 t]
          ((D.pathEquiv.symm u).2 t)) x) 0 :=
  (SpincBundle.hasDerivAt_equation (hu.isDiffAt x) (hw.isDiffAt x)).add
    (hasDerivAt_slices hp hu hw x)

/-- **The derivative of the equations** as a map of Banach spaces. -/
theorem IsEquationMap.jetValue_fderiv (hF' : D.IsEquationMap b p F) (hp : IsSmoothMap p)
    (hb : D.spinc.pairs.IsSmooth (D.pathEquiv (0, b))) (hF : DifferentiableAt ℝ F J)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hK : D.spinc.pairs.IsSecondJet K.1 w) :
    D.spinc.targets.jetValue (fderiv ℝ F J K) =ᵐ[D.metric.cylinder.volume] fun x =>
      D.spinc.linearisation (D.pathEquiv (0, b) + v) w x -
        SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, b) + v) w x +
          D.pathEquiv (0, fun t => fieldDerivative p ![(D.pathEquiv.symm w).2 t]
            ((D.pathEquiv.symm (D.pathEquiv (0, b) + v)).2 t)) x := by
  refine MetricBundle.jetValue_fderiv_of_hasDerivAt hF' hF hJ hK fun x => ?_
  have h2 := D.hasDerivAt_equation_add_smul hp (hb.add hJ.fst.isSmooth) hK.fst.isSmooth x
  refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
  exact congrArg (fun u => D.equation p u x) (add_assoc _ _ _).symm

end MonopoleKnot.SliceDatum

end FurtherProofs

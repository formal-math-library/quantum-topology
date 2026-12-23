/-
Obstructions along trajectories as one-forms on a marked bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.AdjointEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory

/-!
# Obstructions on a marked bundle

An obstruction of the linearised equation along a trajectory of a marked bundle is a path of
one-forms which solves the adjoint equation.

## Main results

* `FurtherProofs.InstantonKnot.Official.mem_cylinderSections_timeSlice`: decaying forms.
* `FurtherProofs.InstantonKnot.Official.equation_of_isObstruction`: the equation.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Admissible (restrictPair timeDeriv)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {P : BifoldBundle A} {B : FrameOneForm A}
  {hB : P.IsConnection B} {w : Set M} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
  {C : ℝ → FrameOneForm A} {ψ : ℝ × M → FormSpace}

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Decaying forms over the cylinder** are decaying paths of one-forms. -/
theorem mem_cylinderSections_timeSlice
    (hψ : (quaternionBundle (I := I) g ho hA hB).cylinder.IsConnection ψ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ m, ∃ K : ℝ≥0, ∀ p,
      (quaternionBundle (I := I) g ho hA hB).cylinder.forms.orderSize m ψ p ≤
        K * ENNReal.ofReal (Real.exp (-δ * |p.1|))) :
    (fun t => ((0 : FrameZeroForm A), ofForm (I := I) g ho hA P (timeSlice ψ t))) ∈
      cylinderSections P := by
  have ha := hψ.isConnectionPath_timeSlice
  have h1 (m : ℕ) : ∃ K : ℝ≥0, ∀ p : ℝ × M,
      (quaternionBundle (I := I) g ho hA hB).forms.cylinder.orderSize m
        (fun p => timeSlice ψ p.1 p.2) p ≤ K * ENNReal.ofReal (Real.exp (-δ * |p.1|)) :=
    (h m).imp fun K hK p => ((quaternionBundle (I := I) g ho hA
      hB).toMetricBundle.isParallel_tailForm.orderSize_le norm_tailForm_le m hψ.1 p).trans (hK p)
  refine ⟨fun t => ⟨(pairForms P).zero_mem.1, isOneForm_ofForm g ho hA hB (ha.isConnection t).1⟩,
    fun i => ⟨contDiffOn_const, fun μ => ?_⟩, ?_⟩
  · exact (isWeightedOn_ofForm g ho hA hB ha (fun t => (Real.exp_pos (-δ * |t|)).le) h1 i μ).1
  · exact isExpSmall_ofForm g ho hA hB hδ ha (fun t => (Real.exp_pos (-δ * |t|)).le)
      (fun t _ => rfl) h1

/-- **The adjoint equation** on a marked bundle. -/
theorem equation_of_isObstruction (hS : IsTermOf g ho hA π L hB S) (hC : ∀ t, P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (hψ : S.line.IsObstruction (pathForm fun t => toForm (I := I) g ho hA (C t - B)) ψ)
    (h0 : ∀ p, ψ p 0 = 0) (t : ℝ) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    covAdjoint g (C t) (ofForm (I := I) g ho hA P (timeSlice ψ t)) i x = 0 ∧
      ∀ μ, deriv (fun s => ofForm (I := I) g ho hA P (timeSlice ψ s) i x μ) t =
        starTwo g (covCurl (C t) (ofForm (I := I) g ho hA P (timeSlice ψ t))) i x μ +
          π.gradientDeriv g L (C t) (ofForm (I := I) g ho hA P (timeSlice ψ t)) i x μ := by
  have ha := isConnectionPath_toForm (I := I) g ho hA hB hC hs
  have hc := SliceTerm.isConnection_of_isObstruction hψ
  set u : ℝ → FramePair A := fun t => ((0 : FrameZeroForm A),
    ofForm (I := I) g ho hA P (timeSlice ψ t)) with hu
  have hum (t : ℝ) : u t ∈ pairForms P :=
    ⟨(pairForms P).zero_mem.1,
      isOneForm_ofForm g ho hA hB (hc.isConnectionPath_timeSlice.isConnection t).1⟩
  have hue (t : ℝ) : pairEquiv g ho hA hB ⟨u t, hum t⟩ = hc.isSmooth_pair.path t := by
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact (map_zero FarTopology.Excision.ParallelFrame.spinCLM).trans (h0 (t, x)).symm
    · exact congrFun (toForm_ofForm g ho hA P fun y j => hc.2 (t, y) j.succ) x
  have h1 := restrictPair_timeDeriv ho hA hB hum (t := t)
    (q := hc.isSmooth_pair.cylinder_deriv_zero.path t) fun x => by
      simp only [hue]
      exact MetricBundle.hasDerivAt_cylinder (hc.isSmooth_pair.isDiffAt (t, x))
  have h2 := restrictPair_extendedHessian ho hA hB π hS (hC t) (T := 0)
    (Q := S.hessian (ha.isConnection t)) (fun v x => by rw [sub_zero]; rfl)
    (hc.isSmooth_pair.path t)
  rw [sub_zero, SliceTerm.hessian_path_of_isObstruction ha hψ hc, ← h1, ← hue,
    LinearEquiv.symm_apply_apply] at h2
  have h3 := congrFun (congrFun (congrArg Prod.fst h2) i) x
  have h4 (μ : Fin 3) := congrFun (congrFun (congrFun (congrArg Prod.snd h2) i) x) μ
  have h5 (μ : Fin 3) : covDeriv (C t) (0 : FrameZeroForm A) i x μ = 0 := by
    simp [covDeriv, pderiv]
  simp only [restrictPair, if_pos hx, timeDeriv, extendedHessian, hu] at h3 h4
  refine ⟨?_, fun μ => ?_⟩
  · have h6 : -covAdjoint g (C t) (ofForm (I := I) g ho hA P (timeSlice ψ t)) i x = 0 :=
      h3.trans (deriv_const _ _)
    exact neg_eq_zero.1 h6
  · refine (h4 μ).symm.trans ?_
    show _ + _ - covDeriv (C t) (0 : FrameZeroForm A) i x μ = _
    rw [h5, sub_zero]

end FurtherProofs.InstantonKnot.Official

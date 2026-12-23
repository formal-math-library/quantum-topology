/-
The cokernel of the linearised equation over positively curved four-manifolds of infinite volume.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothCokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Flat
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Round
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Harmonic

/-!
# Cokernels over positively curved manifolds

Let the curvature of a complete four-manifold of infinite volume be non-negative on self-dual
two-forms, for example zero.  Then the linearised equation at an anti-self-dual connection has a
dense image, since an element of its cokernel is parallel and square integrable.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsFlat.isPositivelyCurved`: flat manifolds.
* `FurtherProofs.InstantonKnot.MetricFrame.IsPositivelyCurved.eq_zero_of_volume_eq_top`: the
  cokernel is zero.
* `FurtherProofs.InstantonKnot.MetricFrame.IsPositivelyCurved.exists_denseRange`: manifolds with
  ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Function
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}

/-- Flat manifolds are positively curved. -/
theorem MetricFrame.IsFlat.isPositivelyCurved (hT : T.IsFlat) : T.IsPositivelyCurved := by
  intro x w
  have hk := T.mem_source_index x
  have h1 (j i : Fin 4) :
      (MetricBundle.trivial T ℍ[ℝ]).values.gaugeCurvature (T.index x) j i x = 0 := by
    ext p : 1
    rw [MetricBundle.values_gaugeCurvature_apply _ hk, hT hk]
    refine PiLp.ext fun m => ?_
    rw [PiLp.add_apply, MetricBundle.forms_gaugeCurvature_apply _ hk, hT hk,
      MetricBundle.gaugeCurvature_trivial hk]
    simp
  simp [MetricBundle.curvatureMap, h1]

/-- **The formula of Weitzenböck** for the adjoint equation of an anti-self-dual connection over a
positively curved manifold. -/
theorem MetricFrame.IsPositivelyCurved.inner_divergence_gradient (hT : T.IsPositivelyCurved)
    (hA : F.IsSolution 0 A) {w : M → FormSpace} (hw : F.values.IsSmooth w)
    (h0 : ∀ x, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      ((F.recentre hA.isConnection.1).values.deriv i w x) = 0) (x : M) :
    0 ≤ ⟪w x, (F.recentre hA.isConnection.1).values.divergence
      ((F.recentre hA.isConnection.1).values.gradient w) x⟫ := by
  set G := F.recentre hA.isConnection.1
  have hk := T.mem_source_index x
  have h1 := G.isParallelSymbol_valueSymbol.adjoint.inner_divergence_gradient
    isDiracSymbol_valueSymbol.adjoint hw h0 x (w x)
  have h2 (m : Fin 3) : PropertyP.selfDual (G.curvatureMap · · x) m = 0 := by
    ext p : 1
    have h3 (i j : Fin 4) : G.curvatureMap i j x p = ⁅F.curvature A i j x, p⁆ :=
      QuaternionBundle.curvatureMap_recentre ..
    have h4 : F.selfDualCurvature A m x = 0 :=
      (add_zero _).symm.trans (hA.selfDualCurvature_add m x)
    have h5 : ⁅F.selfDualCurvature A m x, p⁆ = 0 := by simp [h4, Ring.lie_def]
    refine Eq.trans ?_ h5
    simp only [PropertyP.selfDual, QuaternionBundle.selfDualCurvature, add_apply, h3]
    simp only [Ring.lie_def, add_mul, mul_add, add_sub_add_comm]
  obtain ⟨v, hv⟩ := ((MetricBundle.trivial T ℍ[ℝ]).values.turn (T.index x) x).surjective
    (G.values.turn (T.index x) x (w x))
  rw [MetricBundle.sum_inner_values_eq _ hk, ← hv,
    ← (MetricBundle.trivial T ℍ[ℝ]).isParallelSymbol_valueSymbol.adjoint.sum_inner_curvatureMap
      hk] at h1
  have h3 : mapForm 4 (0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).toLinearMap (w x) = 0 := PiLp.ext fun m => by simp
  simp only [h2, h3, map_zero, inner_zero_right, Finset.sum_const_zero, mul_zero, zero_add] at h1
  linarith [hT x v]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] {τ : M → ℝ}

/-- **The cokernel over a positively curved manifold of infinite volume** is zero. -/
theorem MetricFrame.IsPositivelyCurved.eq_zero_of_volume_eq_top (hT : T.IsPositivelyCurved)
    (hτ : IsExhaustion T.frame τ) (hv : T.volume univ = ⊤) (hA : F.IsSolution 0 A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {q : Lp (ImaginaryForm 4) 2 T.volume}
    (hq : ∀ J, ⟪q, F.deformationOperator hA.isConnection hb J⟫ = 0) : q = 0 := by
  obtain ⟨w, hw, -, hqw, h0⟩ :=
    QuaternionBundle.exists_isSmooth_of_inner_deformationOperator hA.isConnection hb hq
  have hw2 : MemLp w 2 T.volume :=
    (memLp_congr_ae hqw).1 (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp q))
  have h1 := MetricBundle.gradient_eq_zero_of_inner_divergence
    (F := (F.recentre hA.isConnection.1).values) hτ hw hw2 (hT.inner_divergence_gradient hA hw h0)
  refine Lp.ext ?_
  filter_upwards [hqw, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h3 h4
  rw [h4]
  refine toForm.injective (h3.trans (Eq.trans ?_ (map_zero _).symm))
  have h5 (y : M) : ‖w y‖ = ‖w x‖ :=
    MetricBundle.norm_eq_of_deriv_eq_zero (F := (F.recentre hA.isConnection.1).values) isOpen_univ
      isPreconnected_univ (fun y _ => MetricBundle.IsSmooth.isDiffAt hw y)
      (fun y _ i => congrArg (fun a => a i) (congrFun h1 y)) (mem_univ y) (mem_univ x)
  have h6 := hw2.norm
  simp only [h5] at h6
  exact norm_eq_zero.1 (((memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 h6).resolve_right
    fun h => h.ne hv)

/-- **The linearised equation at an anti-self-dual connection** over a positively curved manifold
with cylindrical ends has a dense image, if the volume is infinite. -/
theorem MetricFrame.IsPositivelyCurved.exists_denseRange (hT : T.IsPositivelyCurved) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {κ : Type*} [Finite κ]
    {Φ : κ → T.End J} (hτ : IsEndSystem τ Φ) (hv : T.volume univ = ⊤)
    (hs : (0 : Perturbation F).problem.IsSolution ((), A)) :
    ∃ L, (0 : Perturbation F).problem.IsLinearization ((), A) L ∧ DenseRange L := by
  obtain ⟨hA, hb⟩ := hs.isField
  have h1 : F.IsSolution 0 A := ⟨hA, (Family.isSolution_of_metric_eq_one
    (P := (0 : Perturbation F).family Unit) (fun _ => rfl)
      ((0 : Perturbation F).family_term ()).symm hs).selfDualCurvature_add⟩
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (P := (0 : Perturbation F).family Unit)
    (F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const) hs.isField hC
  refine ⟨L, hL, ?_⟩
  set D := F.deformationOperator hA hb
  have h2 : DenseRange D := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.2
      ((Submodule.topologicalClosure_eq_top_iff (K := D.range)).2 ((Submodule.eq_bot_iff _).2
        fun q hq => ?_))
    exact hT.eq_zero_of_volume_eq_top hτ.isExhaustion hv h1 hb
      fun J => (real_inner_comm _ _).trans (hq _ ⟨J, rfl⟩)
  have h3 : ⇑L = (·, ()) ∘ D ∘ Prod.snd := funext fun y =>
    (Perturbation.linearization_apply hL hA hb hC y).trans
      (by rw [Perturbation.sliceDeriv_eq_deformationOperator (fun _ _ => rfl) hC hA hb]; rfl)
  rw [h3]
  exact (Surjective.denseRange fun y => ⟨y.1, rfl⟩).comp (h2.comp Prod.snd_surjective.denseRange
    D.continuous) (by fun_prop)

end FurtherProofs.InstantonKnot

/-
The sign of the trajectory on the perturbed flat torus, read by evaluation at one point.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedReversedSource
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Sign
import Canon.Lemmas.InstantonFloer.RelSignNegRow

/-!
# The sign read at one point of the cylinder

The trajectory on the perturbed flat torus runs along `s (i, j, k)` from `s = 1/16` to `s = 1/8`
with growing `s`.  So the evaluation `u ↦ ∑ₐ ⟪uₐ (0, 0), iₐ⟫` at one point of the cylinder frames
its linearised operator in the direction of the motion.  Glued with a complex framing it gives the
sign of the trajectory, and the evaluation with the opposite sign gives the opposite unit.

## Main results

* `GaugeAnalysis.TorusTrajectory.isFraming_evaluation`: an evaluation not zero on the line of solutions
  frames an operator which is onto.
* `GaugeAnalysis.TorusTrajectory.gluesWithSign_negRow_auxiliary`: a reversed auxiliary equation
  reverses the unit.
* `GaugeAnalysis.TorusTrajectory.exists_isTrajectorySign_eval`: the sign read by the evaluation.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter
open Manifold (FlatTorus)
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border imUnit norm_imUnit)

noncomputable section

set_option maxSynthPendingDepth 3

namespace GaugeAnalysis.TorusTrajectory

/-- A form not zero on the line of solutions frames an operator which is onto. -/
theorem isFraming_evaluation {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {q : U → ℝ} (hD : IsLinearMap ℝ fun u : U0 => D u) (hq : q ∈ Q0)
    (hql : IsLinearMap ℝ fun u : U0 => q u) (hon : ∀ f ∈ T0, ∃ u ∈ U0, D u = f) {v : U}
    (hv : v ∈ U0) (hv0 : D v = 0) (hqv : q v ≠ 0)
    (hline : ∀ u ∈ U0, D u = 0 → ∃ c : ℝ, u = c • v) :
    Border.IsFraming (⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ : Border U T) D U0 T0 Q0 := by
  refine (Border.isFraming_mk_iff _ _ _).2 ⟨fun j => j.elim0, fun _ => hq,
    fun u hu w hw => funext fun _ => hql.map_add ⟨u, hu⟩ ⟨w, hw⟩,
    fun c u hu => funext fun _ => hql.map_smul c ⟨u, hu⟩, fun f hf y => ?_⟩
  obtain ⟨u₀, hu₀, rfl⟩ := hon f hf
  set r : ℝ := (y 0 - q u₀) / q v
  have hDv : D (r • v) = 0 := (hD.map_smul r ⟨v, hv⟩).trans (by simp [hv0])
  have hDr : D (u₀ + r • v) = D u₀ :=
    (hD.map_add ⟨u₀, hu₀⟩ (r • ⟨v, hv⟩)).trans (by simp [hDv])
  have hqv' : q (r • v) = y 0 - q u₀ :=
    (hql.map_smul r ⟨v, hv⟩).trans (div_mul_cancel₀ _ hqv)
  have hqr : q (u₀ + r • v) = y 0 :=
    (hql.map_add ⟨u₀, hu₀⟩ (r • ⟨v, hv⟩)).trans (by simp [hqv'])
  refine ⟨(u₀ + r • v, Fin.elim0), ⟨U0.add_mem hu₀ (U0.smul_mem r hv), Prod.ext ?_ ?_⟩, ?_⟩
  · simp [Border.extend, hDr]
  · funext i
    simp [Border.extend, hqr, Subsingleton.elim i 0]
  rintro ⟨u, p⟩ ⟨hu, hx⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
  have hDu : D u = D u₀ := by simpa [Border.extend] using h1
  have hqu : q u = y 0 := by simpa [Border.extend] using congrFun h2 0
  obtain ⟨c, hc⟩ := hline (u - (u₀ + r • v)) (U0.sub_mem hu (U0.add_mem hu₀ (U0.smul_mem r hv)))
    ((hD.map_sub ⟨u, hu⟩ (⟨u₀, hu₀⟩ + r • ⟨v, hv⟩)).trans (by simp [hDu, hDr]))
  have hzero : c * q v = 0 := by
    have h : q (u - (u₀ + r • v)) = q u - q (u₀ + r • v) :=
      hql.map_sub ⟨u, hu⟩ (⟨u₀, hu₀⟩ + r • ⟨v, hv⟩)
    rw [hc, hqu, hqr, sub_self] at h
    exact (hql.map_smul c ⟨v, hv⟩).symm.trans h
  rw [(mul_eq_zero.1 hzero).resolve_right hqv, zero_smul, sub_eq_zero] at hc
  exact Prod.ext hc (funext fun j => j.elim0)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element} {A : ℝ → Form M}
  {bA c fα fβ : Border (PairPath M) (PairPath M)}

/-- A reversed equation of the auxiliary framing reverses the unit with which it glues. -/
theorem gluesWithSign_negRow_auxiliary {σ : ℤ} (h : GluesWithSign P π bA c fα fβ A σ)
    (i : Fin bA.n) : GluesWithSign P π (bA.negRow i) c fα fβ A (-σ) := by
  obtain ⟨T₀, hT⟩ := h
  refine ⟨T₀, fun T hT₀ => ?_⟩
  have hts := hT T hT₀
  rw [← coe_orientationSubmodule] at hts ⊢
  obtain ⟨j, hj⟩ : ∃ j, (bA.negRow i).transport (shift T) (shift (-T)) =
      (bA.transport (shift T) (shift (-T))).negRow j := by
    obtain ⟨m, n, ψ, Q, N⟩ := bA
    exact ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := Border.negRow_append (bA.transport (shift T) (shift (-T)))
    (fα.transport (shift (-T)) (shift T)) j
  rw [hj, hk]
  exact hts.negRow_left (fun q hq => neg_mem_evalForms_pair hq) (orientationSubmodule e).zero_mem
    (fun _ hv _ hw => (orientationSubmodule e).sub_mem hv hw) k

/-- **The sign read by evaluation at one point.**  On the perturbed flat torus the trajectory
along the diagonal, which grows from `1/16` to `1/8`, has the unit with which the evaluation of
`∑ₐ ⟪uₐ, iₐ⟫` at the time and point zero glues; the opposite evaluation glues with the opposite
unit, so it gives no sign. -/
theorem exists_isTrajectorySign_eval :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π) (σ : ℤ)
      (bA c : Border (PairPath (FlatTorus 3)) (PairPath (FlatTorus 3))),
      IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) diagPath ∧
      IsTrajectorySign P.toPerturbationFamily π (d.framing a) (d.framing b) diagPath σ ∧
      bA.m = 0 ∧ bA.n = 1 ∧ (∀ u i, bA.Q u i = ∑ k, ⟪(u 0).2 k 0, imUnit k⟫) ∧
      c.IsComplexFraming
        (pathOperator (fun t => hessian P.toPerturbationFamily π (diagPath t)) fun _ => 1)
        (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections torusModel)
        (orientationSections torusModel) (evalForms (FlatTorus 3)) ∧
      GluesWithSign P.toPerturbationFamily π bA c (d.framing a) (d.framing b) diagPath σ ∧
      ∀ i, GluesWithSign P.toPerturbationFamily π (bA.negRow i) c (d.framing a) (d.framing b)
          diagPath (-σ) ∧
        ¬ IsTrajectorySign P.toPerturbationFamily π (d.framing a) (d.framing b) diagPath (-σ) := by
  obtain ⟨P, π, h⟩ := exists_isAxisPerturbation
  set B0 := diagPoint h (t := 1 / 16) (.inl rfl)
  set B1 := diagPoint h (t := 1 / 8) (.inr rfl)
  obtain ⟨d, hda, hdb⟩ := exists_orientationData_pair B0 B1 (mk_diagPoint_ne h)
  set a := IrreducibleCriticalClass.mk B0
  set b := IrreducibleCriticalClass.mk B1
  have hflow : IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) diagPath := by
    rw [hda, hdb]
    exact isFlowLine_diagPath h
  have ha := isEndFraming_framing d a
  have hb := isEndFraming_framing d b
  have hnda : IsNondegenerate P.toPerturbationFamily π (d.rep a) :=
    hda.symm ▸ isNondegenerate_diagForm h (.inl rfl)
  have hndb : IsNondegenerate P.toPerturbationFamily π (d.rep b) :=
    hdb.symm ▸ isNondegenerate_diagForm h (.inr rfl)
  have hreg := isRegular_diagPath h
  have hone := hasIndexOne_diagPath h
  obtain ⟨σ, hσ⟩ := exists_forall_isTrajectorySign ha hb hnda hndb hflow hreg hone
  have h0 : IsTrajectorySign P.toPerturbationFamily π (d.framing a) (d.framing b) diagPath σ := by
    simpa using hσ 0
  obtain ⟨-, c, -, -, -, -, hc⟩ :=
    exists_isAuxiliaryPair ha.1 hb.1 ha.2.1 hb.2.1 hnda hndb hflow hreg hone
  obtain ⟨-, hon, hline⟩ := linearizedOperator_orientation hflow hreg hone
    (injective_hessianEnd_of_isNondegenerate ha.1.1 ha.2.1 hnda)
    (injective_hessianEnd_of_isNondegenerate hb.1.1 hb.2.1 hndb)
  set q : PairPath (FlatTorus 3) → ℝ :=
    fun u => ⟪(u 0).1 0, (0 : ℍ[ℝ])⟫ + ∑ k, ⟪(u 0).2 k 0, imUnit k⟫ with hqdef
  have hq : q ∈ evalForms (FlatTorus 3) := ⟨(0, 0), (0, imUnit), rfl⟩
  have hqv : 0 < q (velocity diagPath) := by
    obtain ⟨h1, h2⟩ := diagProfile_mem 0
    have hr : 0 < rate (diagProfile 0) := mul_pos (sub_pos.2 h1) (sub_pos.2 h2)
    simp [q, velocity_diagPath, diagForm, real_inner_smul_left, norm_imUnit, hr]
  set bA : Border (PairPath (FlatTorus 3)) (PairPath (FlatTorus 3)) :=
    ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩
  have hv : velocity diagPath ∈ orientationSubmodule torusModel := by
    refine sectionsSubmodule_le_orientationSubmodule ?_
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact velocity_mem_sections hflow
  have hbA : bA.IsFraming (linearizedOperator P.toPerturbationFamily π diagPath)
      (orientationSections torusModel) (orientationSections torusModel)
      (evalForms (FlatTorus 3)) := by
    rw [← coe_orientationSubmodule]
    exact isFraming_evaluation
      (isLinearMap_linearizedOperator hflow.1 (orientationSubmodule_le_smoothPaths (e := torusModel)))
      hq (isLinearMap_evalForms _ hq) hon hv (linearizedOperator_velocity hflow) hqv.ne' hline
  have hp : IsAuxiliaryPair P.toPerturbationFamily π bA c diagPath :=
    ⟨rfl, rfl, hbA, fun _ => hqv, hc⟩
  have hglue := gluesWithSign_of_isTrajectorySign ha hb hnda hndb hflow h0 hp
  refine ⟨P, π, d, a, b, σ, bA, c, hflow, h0, rfl, rfl, fun u _ => ?_, hc, hglue, fun i =>
    ⟨gluesWithSign_negRow_auxiliary hglue i, fun hneg => ?_⟩⟩
  · show q u = _
    simp [q]
  · have := hneg.2.2 bA c hp σ h0.1 hglue
    rcases Int.isUnit_iff.1 h0.1 with rfl | rfl <;> simp at this

end GaugeAnalysis.TorusTrajectory

end

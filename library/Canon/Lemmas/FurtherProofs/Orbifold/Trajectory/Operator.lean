/-
The linearised equation along a trajectory.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Fredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.VariationJet
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Solution
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Translates
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.VelocityForm

/-!
# The linearised equation along a trajectory

The linearised equation on the cylinder depends continuously on translations of a trajectory in
time.  So its index does not change.  The velocity of the trajectory is a solution.  It vanishes
only if the trajectory is constant, and then the linearised equation is an isomorphism.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.operator N A`: the linearised equation.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_isJet_velocity`: the velocity.
* `FurtherProofs.Orbifold.SliceDatum.exists_isRegularPoint`: the trajectories of small index.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal Topology
open Set Manifold Module MeasureTheory Filter Function
open FurtherProofs.InstantonKnot
  (ImaginaryForm headForm imaginaryPart isFredholm_of_fst_comp_inr norm_pathForm pathForm
  pathVelocity toForm toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A family of operators which is Lipschitz for a distance. -/
private theorem continuous_of_norm_sub_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : ℝ → X →L[ℝ] Y} {g : ℝ → ℝ → ℝ≥0∞} {K : ℝ≥0}
    (h : ∀ r s (δ : ℝ≥0), g r s ≤ δ → ‖D r - D s‖ ≤ K * δ)
    (hg : ∀ s, Tendsto (fun r => g r s) (𝓝 s) (𝓝 0)) : Continuous D := by
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK : (0 : ℝ) < K + 1 := by positivity
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hg s) (ENNReal.ofReal (ε / (K + 1)))
    (ENNReal.ofReal_pos.2 (div_pos hε hK))] with r hr
  rw [dist_zero_right, norm_norm]
  refine (h r s _ hr).trans_lt ?_
  rw [Real.coe_toNNReal _ (div_pos hε hK).le, mul_div_assoc', div_lt_iff₀ hK]
  nlinarith

private theorem surjective_of_exists {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : X →L[ℝ] Y} {P : ℕ → Prop}
    (h : ∃ k : ℕ, D.toLinearMap.index = k ∧ P k)
    (hP : ∀ k, P k → D.IsFredholm ∧ Surjective D ∧ finrank ℝ D.ker = k) :
    Surjective D ∧ (finrank ℝ D.ker : ℤ) = D.toLinearMap.index :=
  let ⟨k, hk, h1⟩ := h
  ⟨(hP k h1).2.1, (congrArg Nat.cast (hP k h1).2.2).trans hk.symm⟩

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (N) in
/-- The linearised equation at the connection `A` on the cylinder. -/
def operator (A : ℝ × N.Slice → FormSpace) : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  ((N.family Unit).problem fun _ _ => ()).fieldOperator ((), A)

theorem operator_eq {A : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.theory.IsField A)
    {C : ℝ≥0} (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) :
    N.operator A = N.perturbation.sliceDeriv hA.1 hA.2 hC 0 := by
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (P := N.family Unit) (z := ((), A))
    (N.bundle.cylinder.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const) hA
      hC
  rw [operator, hL.fieldOperator_eq hA]
  exact ContinuousLinearMap.ext (Family.linearization_apply_zero (fun _ => rfl)
    (N.perturbation.family_term ()).symm hA.1 hL hA.2 hC)

/-- The linearised problem in the direction of the fields, for any condition. -/
theorem fst_linearization_apply {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {C : Unit → (ℝ × N.Slice → FormSpace) → Φ} {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.theory.IsField A)
    {L : Unit × N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × Φ}
    (hL : ((N.family Unit).problem C).IsLinearization ((), A) L)
    (K : N.bundle.cylinder.imaginaryForms.jets) : (L ((), K)).1 = N.operator A K := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  exact (Family.linearization_apply_zero (fun _ => rfl) (N.perturbation.family_term ()).symm hA.1 hL
    hA.2 hC K).trans (congrArg (· K) (operator_eq hA hC).symm)

/-- Trajectories are fields on the cylinder. -/
theorem isField_pathForm (hE : finrank ℝ E = 3) (h : N.term.IsTrajectory X Y a) :
    N.bundle.cylinder.theory.IsField (pathForm a) :=
  ⟨h.isFlowLine.isConnectionPath.isConnection_pathForm, h.exists_norm_le hE⟩

/-- The linearised equation at regular connections. -/
theorem isFredholm_operator {A : ℝ × N.Slice → FormSpace} {k : ℕ}
    (hA : N.bundle.cylinder.theory.IsField A) (h : N.perturbation.IsRegularPoint k A) :
    (N.operator A).IsFredholm ∧ Surjective (N.operator A) ∧ finrank ℝ (N.operator A).ker = k := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  exact Eq.subst (motive := fun D : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume =>
      D.IsFredholm ∧ Surjective D ∧ finrank ℝ D.ker = k) (operator_eq hA hC).symm
        (h.isFredholm_sliceDeriv hA.1 hA.2 hC)

/-- A path of forms whose velocity decays, moved in time. -/
theorem tendsto_sectionDist_pathForm {v : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hv : N.bundle.IsConnectionPath v) {δ C : ℝ} (hδ : 0 < δ)
    (hb : ∀ t y, ‖pathVelocity v t y‖ ≤ C * Real.exp (-δ * |t|)) (s : ℝ) :
    Tendsto (fun r => N.frame.cylinder.sectionDist (pathForm fun t => v (t + r))
      (pathForm fun t => v (t + s))) (𝓝 s) (𝓝 0) := by
  refine MetricFrame.tendsto_sectionDist_translate (f := pathForm v)
    (f' := pathForm (pathVelocity v)) hδ (fun p => ?_) (fun p => (norm_pathForm _ p).trans_le
      (hb p.1 p.2)) (fun c => ?_) s
  · exact (headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.1
      (MetricBundle.hasDerivAt_cylinder (hv.isSmooth.isDiffAt p)).differentiableAt.hasDerivAt
  · exact (hv.comp_add c).isConnection_pathForm.1.stronglyMeasurable.aestronglyMeasurable

/-- The linearised equation at the translates of a trajectory. -/
theorem continuous_operator_translate (hE : finrank ℝ E = 3) (h : N.term.IsTrajectory X Y a) :
    Continuous fun c : ℝ => N.operator (pathForm fun t => a (t + c)) := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  obtain ⟨δ, hδ, B, hB⟩ := h.exists_velocity_le
  have hA (c : ℝ) := isField_pathForm hE (h.comp_add c)
  refine continuous_of_norm_sub_le (K := N.perturbation.linearBound (C₀ + 1)) (fun r s ε hε => ?_)
    (tendsto_sectionDist_pathForm h.isFlowLine.isConnectionPath hδ hB)
  have h1 : eLpNorm (fun p => pathForm (fun t => a (t + r)) p - pathForm (fun t => a (t + s)) p) 4
      N.frame.cylinder.volume ≤ ε := by
    refine (le_max_right _ _).trans (Eq.trans_le (MetricFrame.sectionDist_eq ?_).symm hε)
    exact ((hA r).1.1.sub (hA s).1.1).stronglyMeasurable.aestronglyMeasurable
  refine (congrArg norm (congrArg₂ (· - ·) (operator_eq (hA r) hC)
    (operator_eq (hA s) hC))).trans_le ?_
  exact Perturbation.norm_sliceDeriv_sub_le_of_near (hA s).1 (hA r).1 (hA s).2 (hA r).2 hC h1

/-- **The linearised equation along a trajectory** is a Fredholm operator. -/
theorem _root_.FurtherProofs.Orbifold.SliceTerm.IsTrajectory.isFredholm_operator
    [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3) (hN : N.term.IsRegular)
    (h : N.term.IsTrajectory X Y a) : (N.operator (pathForm a)).IsFredholm := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  rw [operator_eq (isField_pathForm hE h) hC]
  exact h.isInstanton.isFredholm_sliceDeriv hN (h.exists_norm_le hE) hC

/-- Translations in time keep the index. -/
theorem index_operator_translate [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3)
    (hN : N.term.IsRegular) (h : N.term.IsTrajectory X Y a) (c : ℝ) :
    (N.operator (pathForm fun t => a (t + c))).toLinearMap.index =
      (N.operator (pathForm a)).toLinearMap.index := by
  have h1 (c : ℝ) := (h.comp_add c).isFredholm_operator hE hN
  have h2 := (FloerAnalysis.isFredholm_index_eq_of_preconnected
    (continuous_operator_translate hE h) (fun c => ⟨(h1 c).finite_ker, (h1 c).isClosed_range⟩)
      (h1 0) c).2
  simpa only [add_zero] using h2

/-- **Trajectories of small index** are regular. -/
theorem exists_isRegularPoint {X Y : {B // N.term.IsCritical B}} {d : ℤ} (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation d) (h : N.term.IsTrajectory X.1 Y.1 a)
    (hd : (N.operator (pathForm a)).toLinearMap.index ≤ d) :
    ∃ k : ℕ, (N.operator (pathForm a)).toLinearMap.index = k ∧
      N.perturbation.IsRegularPoint k (pathForm a) := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hA := isField_pathForm hE h
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (P := N.family Unit) (z := ((), pathForm a))
    (N.bundle.cylinder.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const) hA
      (N.bundle.cylinder.imaginaryForms.isEmbedded hC₀)
  obtain ⟨h1, h2⟩ := isFredholm_of_fst_comp_inr (h.isFredholm_operator hE hM.isRegular)
    (fst_linearization_apply hA hL)
  replace h2 := h2.trans (add_sub_cancel_right _ _)
  have h3 := hN.isRegularTo _ _ ⟨(pathForm_mem_solutions hE h).1, pathForm_mem_withLimits hE h⟩ L hL
    h1 (h2.trans_le hd)
  have h4 := LinearMap.index_of_surjective h3
  exact ⟨_, h2.symm.trans h4, L, hL, h1, h4, h3⟩

/-- The linearised equation along a trajectory of small index. -/
theorem surjective_operator {X Y : {B // N.term.IsCritical B}} {d : ℤ} (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation d) (h : N.term.IsTrajectory X.1 Y.1 a)
    (hd : (N.operator (pathForm a)).toLinearMap.index ≤ d) :
    Surjective (N.operator (pathForm a)) ∧ (finrank ℝ (N.operator (pathForm a)).ker : ℤ) =
      (N.operator (pathForm a)).toLinearMap.index :=
  surjective_of_exists (exists_isRegularPoint hE hN h hd) fun _ =>
    isFredholm_operator (isField_pathForm hE h)

/-- **The velocity of a trajectory** solves the linearised equation. -/
theorem exists_isJet_velocity (hE : finrank ℝ E = 3) (h : N.term.IsTrajectory X Y a) :
    ∃ K : N.bundle.cylinder.imaginaryForms.jets, N.bundle.cylinder.imaginaryForms.IsJet K.1
      (fun p => imaginaryPart (pathForm (pathVelocity a) p)) ∧ N.operator (pathForm a) K = 0 := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hA := isField_pathForm hE h
  obtain ⟨K, hK, hK'⟩ := (h.isVariation_velocity hE).exists_isJet
  exact ⟨K, hK, (congrArg (· K) (operator_eq hA hC)).trans (hK' hA.1 hA.2 _ hC)⟩

/-- The velocity vanishes only if the trajectory is constant. -/
theorem eq_of_jetValue_eq_zero (h : N.term.IsTrajectory X Y a)
    {j : N.bundle.cylinder.imaginaryForms.jets} (hj : N.bundle.cylinder.imaginaryForms.IsJet j.1
      fun p => imaginaryPart (pathForm (pathVelocity a) p))
    (h0 : N.bundle.cylinder.imaginaryForms.jetValue j = 0) (t : ℝ) : a t = X := by
  have hv := h.isFlowLine.isConnectionPath.velocity.isConnection_pathForm
  have h1 (p : ℝ × N.Slice) : imaginaryPart (pathForm (pathVelocity a) p) = 0 := by
    refine MetricBundle.eqOn_of_ae_eq (F := N.bundle.cylinder.imaginaryForms) isOpen_univ
      (fun p _ => hv.isSmooth_imaginaryPart.isSmoothAt p)
      (g := 0) (fun p _ => MetricBundle.isSmooth_zero.isSmoothAt p) ?_ (mem_univ p)
    filter_upwards [hj.fst_ae_eq, Lp.coeFn_zero (ImaginaryForm 4) 2 N.frame.cylinder.volume]
      with p h2 h3 _
    exact h2.symm.trans ((congrArg (fun f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume => f p)
      h0).trans h3)
  have h2 (t : ℝ) (y : N.Slice) : HasDerivAt (fun t => a t y) 0 t := by
    have h3 := congrArg toForm (h1 (t, y))
    rw [toForm_imaginaryPart (hv.2 (t, y)), map_zero] at h3
    have h4 : pathVelocity a t y = 0 := norm_eq_zero.1 ((norm_pathForm _ (t, y)).symm.trans
      ((congrArg norm h3).trans norm_zero))
    rw [← h4]
    exact (h.isFlowLine.hasDerivAt t (mem_univ t) y).differentiableAt.hasDerivAt
  refine funext fun y => tendsto_nhds_unique (tendsto_const_nhds.congr fun s => ?_)
    (h.tendsto_atBot y)
  exact is_const_of_deriv_eq_zero (fun t => (h2 t y).differentiableAt) (fun t => (h2 t y).deriv) t s

/-- The linearised equation at constant trajectories. -/
theorem isInvertible_operator (hE : finrank ℝ E = 3) (hN : N.term.IsRegular)
    (h : N.term.IsTrajectory X Y a) (h0 : ∀ t, a t = X) :
    (N.operator (pathForm a)).IsInvertible := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hX := (h.exists_orderSize_left_le hE).1
  rw [operator_eq (isField_pathForm hE h) hC]
  exact isInvertible_sliceDeriv hX.1 (hN X hX) _ _ (fun p => congrArg
    (fun b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => liftForm (b p.2)) (h0 p.1)) hC

end SliceDatum

end FurtherProofs.Orbifold

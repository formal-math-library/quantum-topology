/-
The sign of a trajectory does not change when the trajectory is moved in time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Operator

/-!
# Signs of trajectories

The solutions of the linearised equation along a trajectory of index one are the multiples of the
velocity.  So the linearised equation together with one equation which is positive on the velocity
is an isomorphism.  Its sign does not change when the trajectory is moved in time.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.IsVelocityOperator a j S`: such isomorphisms.
* `FurtherProofs.Orbifold.SliceDatum.IsVelocitySign o a σ`: their sign.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_isVelocitySign`: **the sign**.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal Topology RealInnerProductSpace
open Set Manifold Module MeasureTheory Filter Function
open FurtherProofs.InstantonKnot
  (ImaginaryForm corner imaginaryPart norm_imaginaryPart_le norm_tailForm_le pathForm pathVelocity)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Operators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- An operator with one further equation. -/
private def withEquation (D : X →L[ℝ] Y) (l : X →L[ℝ] ℝ) :
    X × (Fin 0 → ℝ) →L[ℝ] Y × (Fin 1 → ℝ) :=
  .inl ℝ Y (Fin 1 → ℝ) ∘L D ∘L .fst ℝ X (Fin 0 → ℝ) +
    (.inr ℝ Y (Fin 1 → ℝ) ∘L .toSpanSingleton ℝ 1) ∘L l ∘L .fst ℝ X (Fin 0 → ℝ)

private theorem withEquation_apply (D : X →L[ℝ] Y) (l : X →L[ℝ] ℝ) (x : X × (Fin 0 → ℝ)) :
    withEquation D l x = (D x.1, fun _ => l x.1) := by
  refine Prod.ext ?_ (funext fun i => ?_) <;> simp [withEquation]

private theorem corner_withEquation (D : X →L[ℝ] Y) (l : X →L[ℝ] ℝ) :
    corner (withEquation D l) = D :=
  ContinuousLinearMap.ext fun x => congrArg Prod.fst (withEquation_apply D l (x, 0))

private theorem continuous_withEquation {D : ℝ → X →L[ℝ] Y} {l : ℝ → X →L[ℝ] ℝ} (hD : Continuous D)
    (hl : Continuous l) : Continuous fun c => withEquation (D c) (l c) :=
  (continuous_const.clm_comp (hD.clm_comp continuous_const)).add
    (continuous_const.clm_comp (hl.clm_comp continuous_const))

/-- The operator is invertible if the kernel is a line on which the equation does not vanish. -/
private theorem isInvertible_withEquation [CompleteSpace X] [CompleteSpace Y] {D : X →L[ℝ] Y}
    {l : X →L[ℝ] ℝ} (hD : Surjective D) (h1 : finrank ℝ D.ker = 1) {v : X} (hv : D v = 0)
    (hl : l v ≠ 0) : (withEquation D l).IsInvertible := by
  have hv0 : (⟨v, hv⟩ : D.ker) ≠ 0 := fun h =>
    hl ((congrArg (fun x : D.ker => l x) h).trans (map_zero l))
  have hk (x : X) (hx : D x = 0) : ∃ c : ℝ, c • v = x := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv0).1 h1 ⟨x, hx⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  refine ⟨.ofBijective (withEquation D l) ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · have hx' := (withEquation_apply D l x).symm.trans hx
    obtain ⟨c, hc⟩ := hk x.1 (congrArg Prod.fst hx')
    have h2 : l x.1 = 0 := congrFun (congrArg Prod.snd hx') 0
    rw [← hc, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hl] at h2
    exact Prod.ext (by rw [← hc, h2, zero_smul]; rfl) (Subsingleton.elim _ _)
  · obtain ⟨x, hx⟩ := hD y.1
    refine ⟨(x + ((y.2 0 - l x) / l v) • v, 0), (withEquation_apply D l _).trans ?_⟩
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [hx, hv]
    · rw [Subsingleton.elim i 0]
      simp [hl]

end Operators

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The velocity changes slowly far out. -/
theorem exists_norm_pathVelocity_le (hE : finrank ℝ E = 3)
    (h : N.term.IsTrajectory X Y a) : ∃ δ > 0, ∃ C : ℝ, ∀ t y,
      ‖pathVelocity (pathVelocity a) t y‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, h1⟩ := (h.isVariation_velocity hE).exists_orderSize_le
  obtain ⟨C, hC⟩ := h1 1
  have hv := h.isFlowLine.isConnectionPath.velocity
  refine ⟨δ, hδ, C, fun t y => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  rw [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ ((N.bundle.toMetricBundle.isParallel_tailForm.orderSize_le norm_tailForm_le 1
    hv.isConnection_pathForm.1 (t, y)).trans (hC (t, y)))
  refine le_trans ?_ (MetricBundle.orderSize_deriv_zero_le _ 0 hv.isSmooth (t, y))
  rw [MetricBundle.orderSize_zero, MetricBundle.cylinder_deriv_zero (hv.isSmooth.isDiffAt (t, y))]
  exact le_rfl

omit [J.Boundaryless] in
private theorem pathVelocity_translate (c : ℝ) :
    pathVelocity (fun t => a (t + c)) = fun t => pathVelocity a (t + c) :=
  funext fun t => funext fun y => deriv_comp_add_const (fun t => a t y) c t

/-- The velocities of the translates of a trajectory. -/
private theorem continuous_jetValue (hE : finrank ℝ E = 3) (h : N.term.IsTrajectory X Y a)
    {K : ℝ → N.bundle.cylinder.imaginaryForms.jets}
    (hK : ∀ c : ℝ, N.bundle.cylinder.imaginaryForms.IsJet (K c).1 fun p =>
      imaginaryPart (pathForm (pathVelocity fun t => a (t + c)) p)) :
    Continuous fun c => N.bundle.cylinder.imaginaryForms.jetValue (K c) := by
  obtain ⟨δ, hδ, C, hC⟩ := exists_norm_pathVelocity_le hE h
  have hv := h.isFlowLine.isConnectionPath.velocity
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_edist_tendsto_0.2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sectionDist_pathForm hv hδ hC s) (fun _ => zero_le) fun r => ?_
  rw [MetricFrame.sectionDist_eq ((hv.comp_add r).isConnection_pathForm.1.sub
    (hv.comp_add s).isConnection_pathForm.1).stronglyMeasurable.aestronglyMeasurable]
  refine le_trans ?_ (le_max_left _ _)
  rw [Lp.edist_def]
  refine eLpNorm_mono_ae ?_
  filter_upwards [(hK r).fst_ae_eq, (hK s).fst_ae_eq] with p h1 h2
  rw [pathVelocity_translate] at h1 h2
  rw [Pi.sub_apply, show N.bundle.cylinder.imaginaryForms.jetValue (K r) p = _ from h1,
    show N.bundle.cylinder.imaginaryForms.jetValue (K s) p = _ from h2, ← map_sub]
  exact norm_imaginaryPart_le _

/-- The isomorphism `S` is the linearised equation at the trajectory `a` together with one equation
which is positive on the velocity `j` of the trajectory. -/
structure IsVelocityOperator (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (j : N.bundle.cylinder.imaginaryForms.jets)
    (S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)) : Prop where
  isJet : N.bundle.cylinder.imaginaryForms.IsJet j.1 fun p =>
    imaginaryPart (pathForm (pathVelocity a) p)
  corner_eq : corner S = N.operator (pathForm a)
  isInvertible : S.IsInvertible
  apply_eq_zero : (S (j, 0)).1 = 0
  pos : 0 < (S (j, 0)).2 0

/-- **The velocity of a trajectory of index one** gives the linearised equation a further equation
which makes it an isomorphism. -/
private theorem isVelocityOperator {X Y : {B // N.term.IsCritical B}} (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (h : N.term.IsTrajectory X.1 Y.1 a)
    (h0 : (N.operator (pathForm a)).toLinearMap.index = 1)
    {j : N.bundle.cylinder.imaginaryForms.jets} (hj : N.bundle.cylinder.imaginaryForms.IsJet j.1
      fun p => imaginaryPart (pathForm (pathVelocity a) p)) (hj0 : N.operator (pathForm a) j = 0) :
    N.IsVelocityOperator a j (withEquation (N.operator (pathForm a))
      (innerSL ℝ (N.bundle.cylinder.imaginaryForms.jetValue j) ∘L
        N.bundle.cylinder.imaginaryForms.jetValue)) := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  obtain ⟨h1, h2⟩ := surjective_operator hE hN h h0.le
  replace h2 := Nat.cast_eq_one.1 (h2.trans h0)
  have h3 : 0 < ⟪N.bundle.cylinder.imaginaryForms.jetValue j,
      N.bundle.cylinder.imaginaryForms.jetValue j⟫ := by
    refine real_inner_self_pos.2 fun h0 => ?_
    obtain ⟨e, he⟩ := isInvertible_operator hE hM.isRegular h (eq_of_jetValue_eq_zero h hj h0)
    have h4 : (N.operator (pathForm a)).ker = ⊥ := by
      rw [← he]
      exact LinearMap.ker_eq_bot.2 e.injective
    rw [h4, finrank_bot] at h2
    exact zero_ne_one h2
  refine ⟨hj, corner_withEquation _ _, isInvertible_withEquation h1 h2 hj0 h3.ne', ?_, ?_⟩
  · rw [withEquation_apply]
    exact hj0
  · rw [withEquation_apply]
    exact h3

/-- **Trajectories of index one** are regular: together with an equation which is positive on the
velocity the linearised equation is an isomorphism. -/
theorem exists_isVelocityOperator {X Y : {B // N.term.IsCritical B}} (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (h : N.term.IsTrajectory X.1 Y.1 a)
    (h1 : (N.operator (pathForm a)).toLinearMap.index = 1) :
    ∃ j S, N.IsVelocityOperator a j S := by
  obtain ⟨j, hj, hj0⟩ := exists_isJet_velocity hE h
  exact ⟨j, _, isVelocityOperator hE hN h h1 hj hj0⟩

/-- The orientation `o` gives the sign `σ` to all translates of the trajectory `a`, if their
velocities are positive. -/
def IsVelocitySign {K : Set (ℝ × N.Slice → FormSpace)} (o : (N.family Unit).Signs K)
    (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (σ : ℤ) : Prop :=
  ∀ c : ℝ, ∃ j S, N.IsVelocityOperator (fun t => a (t + c)) j S ∧
    ∃ h : (pathForm fun t => a (t + c)) ∈ K, o.sign ⟨((), pathForm fun t => a (t + c)), h⟩ S = σ

/-- **The sign of a trajectory** of index one does not change when the trajectory is moved in
time. -/
theorem exists_isVelocitySign {X Y : {B // N.term.IsCritical B}} (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (h : N.term.IsTrajectory X.1 Y.1 a)
    (h1 : (N.operator (pathForm a)).toLinearMap.index = 1) {K : Set (ℝ × N.Slice → FormSpace)}
    (o : (N.family Unit).Signs K) (hK : ∀ c : ℝ, (pathForm fun t => a (t + c)) ∈ K) :
    ∃ σ : ℤ, IsVelocitySign o a σ := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  choose j hj hj0 using fun c => exists_isJet_velocity hE (h.comp_add c)
  have hS (c : ℝ) := isVelocityOperator hE hN (h.comp_add c)
    ((index_operator_translate hE hM.isRegular h c).trans h1) (hj c) (hj0 c)
  have h1 := continuous_operator_translate hE h
  have h2 := continuous_jetValue hE h hj
  let f (c : ℝ) : N.frame.cylinder.FieldSpace {z : Unit × (ℝ × N.Slice → FormSpace) | z.2 ∈ K} :=
    ⟨((), pathForm fun t => a (t + c)), hK c⟩
  have hf : Continuous f := by
    obtain ⟨δ, hδ, B, hB⟩ := h.exists_velocity_le
    refine continuous_iff_continuousAt.2 fun s => tendsto_iff_edist_tendsto_0.2 ?_
    refine (tendsto_sectionDist_pathForm h.isFlowLine.isConnectionPath hδ hB s).congr fun r => ?_
    exact ((congrArg (max · _) (edist_self ())).trans (max_eq_right zero_le)).symm
  exact ⟨_, fun c => ⟨j c, _, hS c, hK c, o.sign_eq_of_continuous hf (continuous_withEquation h1
    (((innerSL ℝ).continuous.comp h2).clm_comp continuous_const)) (fun c => (hS c).corner_eq)
      (fun c => (hS c).isInvertible) c 0⟩⟩

end SliceDatum

end FurtherProofs.Orbifold

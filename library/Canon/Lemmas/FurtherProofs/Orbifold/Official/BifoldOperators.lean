/-
The operators which orient critical connections over a bifold, as operators on slow paths.
-/
import Canon.Lemmas.GaugeAnalysis.WebFloer.PathVelocity
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CarriedPath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrientingField
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowOperators

/-!
# The operators over a bifold

The operators which orient critical connections and trajectories of a marked bundle over a closed
bifold are operators on slow paths over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldSlice.slowOperators`: the operators.
* `FurtherProofs.Orbifold.Official.BifoldSlice.read`: connections as functions over the orbifold.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldSlice.endOperator_eq`: critical connections.
* `FurtherProofs.Orbifold.Official.BifoldSlice.isTrajectory_read`: trajectories.
* `FurtherProofs.Orbifold.Official.BifoldSlice.isTrajectorySign_iff`: their signs.
* `FurtherProofs.Orbifold.Official.BifoldSlice.exists_velocity`: the velocity of a trajectory.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold Module InstantonWeb FarTopology
open FarTopology.Excision hiding endOperator translate
open GaugeAnalysis hiding velocity
open FarTopology.Excision.TwistedFloerData (slideTime)
open FurtherProofs.InstantonKnot (isDirac_neg)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldSlice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) {w : Set N.Space}
  {π : InstantonWeb.Perturbation N.atlas univ w} {L : SpinLift N.bundle (univ \ (N.singular ∪ w))}

variable (N) in
/-- The Hessian of the connection is of Dirac type. -/
private theorem exists_isDirac : ∃ a b,
    N.quaternions.imaginaryPairs.readings.IsDirac (finBasis ℝ (Coord 3))
      (-N.quaternions.hessian N.quaternions.isConnection_zero.1) a b :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian N.quaternions.isConnection_zero.1
  ⟨_, _, isDirac_neg h⟩

/-- The value of an operator at a time. -/
private theorem pathOperator_apply {B : ℝ → FrameOneForm N.atlas} {s : ℝ → ℝ}
    {u : PairPaths N.atlas} {t r : ℝ} {α : FrameOneForm N.atlas} {p q} (hB : B t = α) (hs : s t = r)
    (hp : timeDerivative u t = p) (hq : u t = q) :
    pathOperator ξ π L B s u t = restrictToCharts (p + homotopyHessian ξ π L r α q) := by
  subst hB hs hp hq
  rfl

/-- Operators along moved paths. -/
theorem pathOperator_translate (B : ℝ → FrameOneForm N.atlas) (s : ℝ → ℝ) (c : ℝ)
    (v : PairPaths N.atlas) : pathOperator ξ π L B s (Excision.translate c v) =
      Excision.translate c (pathOperator ξ π L (fun t => B (t + c)) (fun t => s (t + c)) v) := by
  have h (t : ℝ) : timeDerivative (Excision.translate c v) t = timeDerivative v (t - c) :=
    Prod.ext (funext fun i => funext fun x => deriv_comp_sub_const (f := fun s => (v s).1 i x) c t)
      (funext fun i => funext fun x => funext fun μ =>
        deriv_comp_sub_const (f := fun s => (v s).2 i x μ) c t)
  funext t
  have ht : t - c + c = t := sub_add_cancel t c
  have h1 := pathOperator_apply (π := π) (L := L) ξ (B := B) (s := s) rfl rfl (h t)
    (rfl : _ = v (t - c))
  have h2 := pathOperator_apply (π := π) (L := L) ξ (B := fun t => B (t + c))
    (s := fun t => s (t + c)) (u := v) (congrArg B ht) (congrArg s ht) rfl rfl
  exact h1.trans h2.symm

/-- A connection as a function over the orbifold. -/
def read (B : FrameOneForm N.atlas) : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  toForm N.metric N.convex_domain (B - N.form)

theorem form_add_ofForm_read {B : FrameOneForm N.atlas} (hB : N.bundle.IsConnection B) :
    N.form + ofForm N.metric N.convex_domain N.bundle (read B) = B := by
  rw [read, ofForm_toForm N.metric N.convex_domain (isOneForm_sub hB N.isConnection),
    add_sub_cancel]

theorem read_form_add_ofForm {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.quaternions.IsConnection B) :
    read (N.form + ofForm N.metric N.convex_domain N.bundle B) = B :=
  toForm_add_ofForm_sub N.metric N.isOriented N.convex_domain N.isConnection hB

variable {S : SliceTerm N.quaternions}

/-- **The operators over a bifold** which orient critical connections and trajectories. -/
def slowOperators (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S) :
    SlowOperators (isSmooth_unitForm ξ S) (PairPaths N.atlas) where
  space := orientingSubmodule N.bundle
  path := orientingPath N.metric N.isOriented N.convex_domain N.isConnection
  forms := pointEvaluations N.atlas
  shift := Excision.translate
  product u t := ξ.pairI (u t)
  operator a s :=
    pathOperator ξ π L (fun t => N.form + ofForm N.metric N.convex_domain N.bundle (a t)) s
  isSlowSpace _ := isSlowSpace_orientingPath N.metric N.isOriented N.convex_domain N.isConnection
    N.exists_isDirac.choose_spec.choose_spec
  isPathOperator ha s := by
    have h1 := isPathOperator_pathOperator ξ hS (fun t => isConnection_add_ofForm N.metric
      N.isOriented N.convex_domain N.isConnection (ha t)) s
        (-N.quaternions.hessian N.quaternions.isConnection_zero.1)
    simp only [toForm_add_ofForm_sub N.metric N.isOriented N.convex_domain N.isConnection (ha _),
      ← sub_eq_add_neg] at h1
    exact h1
  isTimeShift := ⟨fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ v => funext fun _ =>
    congrArg v (by ring), fun v => funext fun t => congrArg v (sub_zero t)⟩
  operator_shift _ _ := pathOperator_translate ξ _ _
  eq_shift h := eq_translate N.metric N.isOriented N.convex_domain N.isConnection h
  eq_product {u w} h := funext fun t =>
    (symm_orientingPath N.metric N.isOriented N.convex_domain N.isConnection u t).symm.trans
      ((congrArg (fun v => ((pairEquiv N.metric N.isOriented N.convex_domain
        N.isConnection).symm v).1) (h t)).trans ((symm_fieldStructure ξ S _).trans (congrArg ξ.pairI
          (symm_orientingPath N.metric N.isOriented N.convex_domain N.isConnection w t))))
  exists_areLocalForms _ := areLocalForms_pointEvaluations N.metric N.isOriented N.convex_domain
    N.isConnection N.exists_isDirac.choose_spec.choose_spec
  isLinearMap := isLinearMap_pointEvaluations
  eq_zero hu := eq_zero_of_pointEvaluations hu.1
  smul_mem c _ := smul_mem_pointEvaluations c
  comp_shift_mem c _ := comp_translate_mem_pointEvaluations c
  neg_comp_product_mem := neg_comp_pairI_mem_pointEvaluations ξ

variable (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)

/-- The operator of a path of connections. -/
private theorem operator_eq {B : ℝ → FrameOneForm N.atlas} (hB : ∀ t, N.bundle.IsConnection (B t))
    (s : ℝ → ℝ) :
    (slowOperators ξ hS).operator (fun t => read (B t)) s = pathOperator ξ π L B s := by
  unfold slowOperators
  simp only [form_add_ofForm_read (hB _)]

/-- **The operator of a connection.** -/
theorem endOperator_eq {α : FrameOneForm N.atlas} (hα : N.bundle.IsConnection α) :
    (slowOperators ξ hS).endOperator (read α) = Excision.endOperator ξ π L α :=
  operator_eq ξ hS (fun _ => hα) _

theorem endOperator_ofForm {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.quaternions.IsConnection B) : (slowOperators ξ hS).endOperator B =
      Excision.endOperator ξ π L (N.form + ofForm N.metric N.convex_domain N.bundle B) := by
  rw [← endOperator_eq ξ hS (isConnection_add_ofForm N.metric N.isOriented N.convex_domain
    N.isConnection hB), read_form_add_ofForm hB]

include hS in
/-- **Trajectories** over the orbifold. -/
theorem isTrajectory_read {α β : FrameOneForm N.atlas} {B : ℝ → FrameOneForm N.atlas}
    (hα : N.bundle.IsConnection α) (hβ : N.bundle.IsConnection β)
    (hB : IsFlowLine N.metric π L α β B) :
    S.IsTrajectory (read α) (read β) fun t => read (B t) :=
  isTrajectory_of_isFlowLine N.metric N.isOriented N.convex_domain N.isConnection hS hα hβ hB

/-- **The signs of trajectories.** -/
theorem isTrajectorySign_iff {B : ℝ → FrameOneForm N.atlas} (hB : ∀ t, N.bundle.IsConnection (B t))
    {b b' : Border (PairPaths N.atlas) (PairPaths N.atlas)} {σ : ℤ} :
    (slowOperators ξ hS).IsTrajectorySign (fun t => read (B t)) (velocity B) b b' σ ↔
      ∃ e c : Border (PairPaths N.atlas) (PairPaths N.atlas),
        IsPositiveFraming e (pathOperator ξ π L B fun _ => 0) (orientingSections N.bundle)
            (pointEvaluations N.atlas) (velocity B) ∧
          c.IsComplexFraming (pathOperator ξ π L B fun _ => 1) (fun u t => ξ.pairI (u t))
            (fun u t => ξ.pairI (u t)) (orientingSections N.bundle) (orientingSections N.bundle)
            (pointEvaluations N.atlas) ∧
          ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
            (fun r => pathOperator ξ π L (fun t => B (slideTime T r t))
              fun t => Real.smoothTransition (-slideTime (-T) r t))
            (orientingSections N.bundle) (orientingSections N.bundle) (pointEvaluations N.atlas)
            ((e.transport (Excision.translate T) (Excision.translate (-T))).append
              (b.transport (Excision.translate (-T)) (Excision.translate T)))
            ((c.transport (Excision.translate (-T)) (Excision.translate T)).append
              (b'.transport (Excision.translate T) (Excision.translate (-T)))) σ := by
  unfold SlowOperators.IsTrajectorySign
  simp only [operator_eq ξ hS hB, operator_eq ξ hS fun t => hB (slideTime _ _ t)]
  rfl

/-- **The velocity of a trajectory** is a slow path. -/
theorem exists_velocity {α β : FrameOneForm N.atlas} {B : ℝ → FrameOneForm N.atlas}
    (hα : N.bundle.IsConnection α) (hβ : N.bundle.IsConnection β)
    (hB : IsFlowLine N.metric π L α β B) : ∃ u : (slowOperators ξ hS).space,
      (u : PairPaths N.atlas) = velocity B ∧ ∀ t x, ((slowOperators ξ hS).path u t x).1 =
        WithLp.toLp 2 (0, InstantonKnot.pathVelocity (fun t => read (B t)) t x) := by
  refine ⟨⟨velocity B, mem_orientingSections_of_mem_cylinderSections
    (velocity_mem_cylinderSections hB hα hβ)⟩, rfl, fun t x => ?_⟩
  have h1 (i) (y) (hy : y ∈ N.atlas.domain i) (μ) :
      HasDerivAt (fun s => (B s - N.form) i y μ) ((velocity B t).2 i y μ) t := by
    have h2 : DifferentiableAt ℝ (fun s => B s i y μ) t :=
      (((hB.2.1 i μ).contDiffAt (prod_mem_nhds univ_mem
        ((N.atlas.isOpen_domain i).mem_nhds hy))).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    exact h2.hasDerivAt.sub_const _
  have h2 := (hasDerivAt_toForm N.metric N.convex_domain h1 x).deriv
  exact congrArg (WithLp.toLp 2) (Prod.ext (map_zero Excision.ParallelFrame.spinCLM) h2.symm)

end FurtherProofs.Orbifold.Official.BifoldSlice

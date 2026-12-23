/-
Automorphisms of a slice carry trajectories along.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Monopole.Transport.Orientations
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CylinderAction
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Derivatives

/-!
# Automorphisms of a slice carry trajectories along

An automorphism of the bundle of a slice which commutes with its term carries trajectories to
trajectories.  The linearised equations along these trajectories correspond, too.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.isTrajectory_carry`: **trajectories**.
* `FurtherProofs.Orbifold.SliceDatum.IsCylinderAction.operator_carry`: the linearised equations.
* `FurtherProofs.Orbifold.SliceDatum.index_operator_carry`: their indices.
-/

open scoped Manifold Quaternion Topology
open Set Filter MeasureTheory Module
open FurtherProofs.InstantonKnot (ImaginaryForm formMap formMap_one_apply headForm
  norm_formMap_one pathForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {h : N.bundle.IsTurn N.bundle u c}
  {z : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- One-forms along the slices. -/
private theorem formMap_headForm (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    formMap 1 (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (headForm 3 ℍ[ℝ] v) =
      headForm 3 ℍ[ℝ] (formMap 1 (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v) := by
  refine PiLp.ext fun i => (formMap_one_apply U _ i).trans ?_
  exact Fin.cases (map_zero U) (fun i => (formMap_one_apply U v i).symm) i

omit [J.Boundaryless] in
/-- Paths of connections as connections over the cylinder. -/
theorem carry_pathForm (h : N.bundle.IsTurn N.bundle u c)
    (z : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    h.cylinder.carry (pathForm z) = pathForm fun t => h.carry (z t) := funext fun p =>
  (congrArg (· + _) (formMap_headForm (u p.2).symm (z p.1 p.2))).trans (map_add _ _ _).symm

variable (hu : h.Keeps N.term.toFun)
include hu

/-- The gradients at connections which correspond. -/
private theorem gradient_carry (hX : N.bundle.IsConnection X) (x : N.Slice) :
    N.term.gradient (h.carry X) x =
      formMap 1 ((u x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (N.term.gradient X x) := by
  refine PiLp.ext fun i => ?_
  rw [formMap_one_apply, SliceTerm.gradient_apply, SliceTerm.gradient_apply,
    h.curvature_carry (hX.1.isDiffAt x), hu X hX, formMap_one_apply]
  exact (map_add (u x).symm _ _).symm

/-- **Trajectories correspond.** -/
theorem isTrajectory_carry (hz : N.term.IsTrajectory X Y z) :
    N.term.IsTrajectory (h.carry X) (h.carry Y) fun t => h.carry (z t) := by
  have hc := hz.isFlowLine.isConnectionPath
  have h1 : N.term.IsFlowLine univ fun t => h.carry (z t) := by
    refine ⟨h.isBundleMap.isConnectionPath rfl hc, fun t _ x => ?_⟩
    rw [gradient_carry hu (hc.isConnection t), ← map_neg]
    exact ((formMap 1 _).hasFDerivAt.comp_hasDerivAt t
      (hz.isFlowLine.hasDerivAt t (mem_univ t) x)).add_const _
  have h2 {l : Filter ℝ} {X : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N.Slice)
      (hX : Tendsto (fun t => z t x) l (𝓝 (X x))) :
      Tendsto (fun t => h.carry (z t) x) l (𝓝 (h.carry X x)) :=
    (((formMap 1 _).continuous.tendsto _).comp hX).add_const _
  refine ⟨h1, ?_, fun x => h2 x (hz.tendsto_atBot x), fun x => h2 x (hz.tendsto_atTop x)⟩
  obtain ⟨δ, hδ, C, hC⟩ := hz.exists_velocity_le
  refine ⟨δ, hδ, C, fun t x => le_of_eq_of_le ?_ (hC t x)⟩
  rw [h1.velocity_eq (mem_univ t), hz.isFlowLine.velocity_eq (mem_univ t), norm_neg, norm_neg,
    gradient_carry hu (hc.isConnection t), norm_formMap_one]

/-- The equations on the cylinder correspond. -/
private theorem isImage_cylinder :
    h.cylinder.IsImage ((N.family Unit).problem fun _ _ => ()) ((N.family Unit).problem
      fun _ _ => ()) where
  metric_eq _ _ := rfl
  condition_eq _ _ := rfl
  term_eq l A p hA := by
    have h1 (A : ℝ × N.Slice → FormSpace) : (N.family Unit).term l A p =
        headForm 3 ℍ[ℝ] (N.term.toFun (timeSlice A p.1) p.2) :=
      (congrFun (congrFun (N.perturbation.family_term l) A) p).trans (one_smul ℝ _)
    have h2 : timeSlice (h.cylinder.carry A) p.1 = h.carry (timeSlice A p.1) :=
      funext fun x => PiLp.ext fun i => congrArg (· + c x i)
        ((formMap_one_apply (u x).symm _ i.succ).trans
          (formMap_one_apply (u x).symm (timeSlice A p.1 x) i).symm)
    refine (h1 _).trans ?_
    rw [h2, hu _ (hA.isConnectionPath_timeSlice.isConnection p.1), ← formMap_headForm]
    exact congrArg _ (h1 A).symm

variable {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}

/-- **The linearised equations** at connections which correspond. -/
theorem IsCylinderAction.operator_carry (hab : N.IsCylinderAction u a b)
    {A : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.theory.IsField A) :
    N.operator (h.cylinder.carry A) =
      b.toContinuousLinearMap ∘L N.operator A ∘L a.symm.toContinuousLinearMap := by
  have hP := isImage_cylinder hu
  have h1 (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) : hP.transfer.values () f = b f :=
    Lp.ext ((h.cylinder.exists_lpEquiv.choose_spec f).trans (hab.coeFn_apply h f).symm)
  have h2 (K : N.bundle.cylinder.imaginaryForms.jets) : hP.transfer.jets K = a K :=
    N.bundle.cylinder.imaginaryForms.injective_jetValue <|
      (Lp.ext ((h.cylinder.exists_jetEquiv.choose_spec.2 K).trans
        (h.cylinder.exists_lpEquiv.choose_spec _).symm)).trans
          ((h1 _).trans (hab.jetValue_apply K).symm)
  refine ContinuousLinearMap.ext fun K => ?_
  obtain ⟨K, rfl⟩ := a.surjective K
  have h3 := hP.transfer.fieldOperator_pairs (l := ()) hA (.of_forall fun _ _ _ => rfl) K
  refine (congrArg (N.operator (h.cylinder.carry A)) (h2 K).symm).trans (h3.trans ((h1 _).trans ?_))
  exact congrArg (fun K => b (N.operator A K)) (a.symm_apply_apply K).symm

/-- **The indices of trajectories** which correspond. -/
theorem index_operator_carry [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3)
    (hN : N.term.IsRegular) (hz : N.term.IsTrajectory X Y z) :
    (N.operator (pathForm fun t => h.carry (z t))).toLinearMap.index =
      (N.operator (pathForm z)).toLinearMap.index := by
  obtain ⟨a, b, hab⟩ := exists_isCylinderAction h
  rw [← carry_pathForm, hab.operator_carry hu (isField_pathForm hE hz)]
  exact (FloerAnalysis.isFredholm_equiv_comp (hz.isFredholm_operator hE hN) a.symm b).2

end FurtherProofs.Orbifold.SliceDatum

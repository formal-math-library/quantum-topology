/-
A point of the moduli space of trajectories on the flat torus, whose end may be a translate.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedDegenerateFraming
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.IndexOne
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# A trajectory between two classes of the flat torus

For the perturbation by the three axis functions there are two classes of irreducible critical
points and orientation data with a trajectory of index one from the representative of the first to
that of the second.  For orientation data with the second representative moved by the constant
gauge transformation `i` the same orbit is a point of the moduli space, although the trajectory
does not end at that representative.

## Main results

* `GaugeAnalysis.TorusTrajectory.exists_trajectoryOrbits_moved_end`: the example.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open MeasureTheory Set Filter
open Manifold (FlatTorus)
open InstantonFloer.Closed
open SingularInstanton (imUnit re_imUnit norm_imUnit)
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

variable {P : PerturbationFamily torusModel} {π : P.Element}

/-- The constant gauge transformation `i`. -/
theorem const_imUnit_mem : (fun _ : FlatTorus 3 => imUnit 0) ∈ gaugeGroup (FlatTorus 3) :=
  ⟨contMDiff_const, fun _ => norm_imUnit 0⟩

/-- An irreducible connection stays irreducible under a gauge transformation. -/
theorem isIrreducible_gaugeTransform {g : FlatTorus 3 → ℍ[ℝ]} (hg : g ∈ gaugeGroup (FlatTorus 3))
    {A : Form (FlatTorus 3)} (hA : IsIrreducible torusModel A) :
    IsIrreducible torusModel (gaugeTransform torusModel g A) := by
  intro k hk hfix
  have hgs := star_mem_gaugeGroup hg
  have hgk := mul_mem_gaugeGroup hg hk
  have hback : gaugeTransform torusModel (fun x => star (g x))
      (gaugeTransform torusModel g A) = A := by
    rw [← gaugeTransform_mul torusModel hg hgs,
      funext fun x => mul_star_of_mem_gaugeGroup hg x]
    exact funext fun a => funext fun x => by
      simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have hfix' : gaugeTransform torusModel (fun x => g x * k x * star (g x)) A = A := by
    rw [gaugeTransform_mul torusModel hgk hgs, gaugeTransform_mul torusModel hg hk, hfix, hback]
  have hcancel : ∀ x, k x = star (g x) * (g x * k x * star (g x)) * g x := fun x => by
    have h1 := star_mul_of_mem_gaugeGroup hg x
    calc k x = (star (g x) * g x) * k x * (star (g x) * g x) := by rw [h1, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rcases hA _ (mul_mem_gaugeGroup hgk hgs) hfix' with h | h
  · refine Or.inl (funext fun x => ?_)
    rw [hcancel x, congrFun h x, Pi.one_apply, mul_one, star_mul_of_mem_gaugeGroup hg x]
  · refine Or.inr (funext fun x => ?_)
    rw [hcancel x, congrFun h x]
    simp [star_mul_of_mem_gaugeGroup hg x]

/-- The size of the curvature of a class at the origin. -/
def curvatureSize : CriticalClass P π → ℝ :=
  Quot.lift (fun A => ‖starCurvature torusModel A.1 0 0‖) fun A B ⟨g, hg, h⟩ => by
    show ‖starCurvature torusModel A.1 0 0‖ = ‖starCurvature torusModel B.1 0 0‖
    rw [h, starCurvature_gaugeTransform torusModel hg A.2.1, norm_mul, norm_mul, norm_star, hg.2,
      one_mul, mul_one]

/-- The irreducible critical point at the end `t` of the diagonal. -/
def diagPoint (h : IsAxisPerturbation P π) {t : ℝ} (ht : t = 1 / 16 ∨ t = 1 / 8) :
    IrreducibleCriticalPoint P π :=
  ⟨diagForm t, diagForm_mem_criticalSet h ht, isIrreducible_diagForm
    (Real.sin_pos_of_pos_of_lt_pi (by rcases ht with rfl | rfl <;> norm_num)
      (by rcases ht with rfl | rfl <;> linarith [Real.pi_gt_three])).ne'⟩

/-- The two ends of the diagonal are two classes. -/
theorem mk_diagPoint_ne (h : IsAxisPerturbation P π) :
    IrreducibleCriticalClass.mk (diagPoint h (t := 1 / 16) (.inl rfl)) ≠
      IrreducibleCriticalClass.mk (diagPoint h (t := 1 / 8) (.inr rfl)) := fun he => by
  have h1 := congrArg curvatureSize (congrArg Subtype.val he)
  simp only [IrreducibleCriticalClass.mk, curvatureSize, CriticalClass.mk, diagPoint,
    starCurvature_diagForm, norm_smul, norm_imUnit] at h1
  norm_num at h1

/-- There are orientation data with two given representatives of two classes. -/
theorem exists_orientationData_pair (B B' : IrreducibleCriticalPoint P π)
    (hne : IrreducibleCriticalClass.mk B ≠ IrreducibleCriticalClass.mk B') :
    ∃ d : OrientationData P π, d.rep (IrreducibleCriticalClass.mk B) = B.1 ∧
      d.rep (IrreducibleCriticalClass.mk B') = B'.1 := by
  classical
  choose R hR using fun c : IrreducibleCriticalClass P π =>
    (show ∃ B, IrreducibleCriticalClass.mk B = c from
      let ⟨B, hB⟩ := c.2
      ⟨B, Subtype.ext hB⟩)
  obtain ⟨d, hd⟩ := exists_orientationData_rep (Function.update
      (Function.update R (IrreducibleCriticalClass.mk B) B) (IrreducibleCriticalClass.mk B') B')
    fun c => by
      by_cases hc : c = IrreducibleCriticalClass.mk B'
      · rw [hc, Function.update_self]
      · by_cases hc' : c = IrreducibleCriticalClass.mk B
        · rw [Function.update_of_ne hc, hc', Function.update_self]
        · rw [Function.update_of_ne hc, Function.update_of_ne hc', hR]
  exact ⟨d, by rw [hd, Function.update_of_ne hne, Function.update_self],
    by rw [hd, Function.update_self]⟩

/-- A path exponentially close late to a form tends to it at every point. -/
theorem tendsto_of_isExpSmall_Ici {A : ℝ → Form (FlatTorus 3)} {β : Form (FlatTorus 3)}
    (h : IsExpSmall torusModel (Ici 0) fun t => (0, A t - β)) (a : Fin 3) (x : FlatTorus 3) :
    Tendsto (fun t => A t a x) atTop (𝓝 (β a x)) := by
  obtain ⟨δ, hδ, hC⟩ := h
  obtain ⟨C, hC⟩ := hC 0 []
  have hlim := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -δ < 0 by linarith))).const_mul C
  rw [mul_zero] at hlim
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ hlim)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h1 := (hC t ht x).2 a
  rw [abs_of_nonneg ht] at h1
  exact h1

/-- **A point of the moduli space whose end is a translate.**  On the flat torus there are a space
of perturbations, a perturbation, two classes and two orientation data such that the same orbit is
a point of both moduli spaces, the trajectory ends at the second representative of the first data
and at a different gauge transform of that of the second data. -/
theorem exists_trajectoryOrbits_moved_end :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d d' : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π) (A : ℝ → Form (FlatTorus 3)),
      a ≠ b ∧ velocity A ≠ 0 ∧ d'.rep a = d.rep a ∧ d'.rep b ≠ d.rep b ∧
        IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) A ∧
        HasIndexOne P.toPerturbationFamily π A ∧ IsRegular P.toPerturbationFamily π A ∧
        translationOrbit A ∈ trajectoryOrbits d a b ∧
        translationOrbit A ∈ trajectoryOrbits d' a b ∧
        ∀ A' ∈ translationOrbit A,
          ¬ IsFlowLine P.toPerturbationFamily π (d'.rep a) (d'.rep b) A' := by
  obtain ⟨P, π, h⟩ := exists_isAxisPerturbation
  let B0 := diagPoint h (t := 1 / 16) (.inl rfl)
  let B1 := diagPoint h (t := 1 / 8) (.inr rfl)
  let B1' : IrreducibleCriticalPoint P.toPerturbationFamily π :=
    ⟨gaugeTransform torusModel (fun _ => imUnit 0) B1.1,
      gaugeTransform_mem_criticalSet _ π const_imUnit_mem B1.2.1,
      isIrreducible_gaugeTransform const_imUnit_mem B1.2.2⟩
  set a := IrreducibleCriticalClass.mk B0
  set b := IrreducibleCriticalClass.mk B1
  have hab : a ≠ b := mk_diagPoint_ne h
  have hB1' : IrreducibleCriticalClass.mk B1' = b :=
    (Subtype.ext (Quot.sound ⟨_, const_imUnit_mem, rfl⟩)).symm
  obtain ⟨d, hda, hdb⟩ := exists_orientationData_pair B0 B1 hab
  obtain ⟨d', hda', hdb'⟩ := exists_orientationData_pair B0 B1' (hB1'.symm ▸ hab)
  rw [hB1'] at hdb'
  have hne : B1'.1 ≠ B1.1 := fun he => by
    have h1 := congrArg QuaternionAlgebra.imJ (congrFun (congrFun he 1) (0 : FlatTorus 3))
    simp [B1', B1, diagPoint, gaugeTransform, diagForm, OrientedFrame.deriv,
      Manifold.frameDeriv_fun_const, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK,
      inv_eq_star_of_mem_gaugeGroup const_imUnit_mem (0 : FlatTorus 3)] at h1
    norm_num at h1
  have hflow := isFlowLine_diagPath h
  have hind := hasIndexOne_diagPath h
  refine ⟨P, π, d, d', a, b, diagPath, hab, velocity_diagPath_ne_zero, hda'.trans hda.symm,
    by rw [hdb', hdb]; exact hne, by rw [hda, hdb]; exact hflow, hind, isRegular_diagPath h,
    ?_, ?_, ?_⟩
  · refine mem_trajectoryOrbits_iff.2
      ⟨(diagPath, fun _ => 1), ⟨one_mem_gaugeGroup, ?_, hind⟩, rfl⟩
    rw [hda, hdb]
    show IsFlowLine _ π _ (gaugeTransform torusModel (fun _ => 1) B1.1) diagPath
    rwa [show gaugeTransform torusModel (fun _ => 1) B1.1 = B1.1 from funext fun a => funext
      fun x => by simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]]
  · refine mem_trajectoryOrbits_iff.2 ⟨(diagPath, fun _ => star (imUnit 0)),
      ⟨star_mem_gaugeGroup const_imUnit_mem, ?_, hind⟩, rfl⟩
    rw [hda', hdb']
    show IsFlowLine _ π _ (gaugeTransform torusModel (fun _ => star (imUnit 0))
      (gaugeTransform torusModel (fun _ => imUnit 0) B1.1)) diagPath
    rwa [← gaugeTransform_mul torusModel const_imUnit_mem (star_mem_gaugeGroup const_imUnit_mem),
      funext fun x => mul_star_of_mem_gaugeGroup const_imUnit_mem x,
      show gaugeTransform torusModel (fun _ => 1) B1.1 = B1.1 from funext fun a => funext
      fun x => by simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]]
  · rintro A' ⟨c, rfl⟩ hA
    rw [hdb'] at hA
    exact hne (funext fun a => funext fun x => tendsto_nhds_unique
      (tendsto_of_isExpSmall_Ici hA.2.2.2.2 a x)
      ((tendsto_of_isExpSmall_Ici hflow.2.2.2.2 a x).comp (tendsto_atTop_add_const_right _ c
        tendsto_id)))

end GaugeAnalysis.TorusTrajectory

end

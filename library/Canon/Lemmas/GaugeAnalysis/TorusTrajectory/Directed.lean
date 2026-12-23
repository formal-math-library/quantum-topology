/-
Which classes a point of the moduli space joins, and a point whose end is a winding translate.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Trajectory
import Canon.Lemmas.Manifold.TorusCoefficients
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The direction and the gauge freedom of an orbit of trajectories

An orbit of trajectories of index one fixes the class at each of its two ends, so an orbit from `a`
to `b` is none from `b` to `a`.  On the flat torus the trajectory of the axis perturbation may be
given with the second representative moved by a gauge transformation that winds once along the
first circle, and then no constant gauge transformation carries that representative to the end.

## Main results

* `GaugeAnalysis.TorusTrajectory.eq_of_mem_trajectoryOrbits`: an orbit joins one pair of classes.
* `GaugeAnalysis.TorusTrajectory.exists_trajectoryOrbits_directed`: the direction, on the torus.
* `GaugeAnalysis.TorusTrajectory.exists_trajectoryOrbits_wound_end`: the winding end.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj torusPhase)
open InstantonFloer.Closed FarTopology.InstantonClosed
open SingularInstanton (imUnit)
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}

/-- Two trajectories which are translates of one another have the same ends. -/
theorem eq_ends_of_translate {α β α' β' : Form M} {A : ℝ → Form M} {c : ℝ}
    (h : IsFlowLine P π α β A) (h' : IsFlowLine P π α' β' fun t => A (t + c)) :
    α = α' ∧ β = β' :=
  ⟨funext fun a => funext fun x => tendsto_nhds_unique
      ((tendsto_ends_of_isFlowLine h a x).1.comp (tendsto_atBot_add_const_right _ c tendsto_id))
      (tendsto_ends_of_isFlowLine h' a x).1,
    funext fun a => funext fun x => tendsto_nhds_unique
      ((tendsto_ends_of_isFlowLine h a x).2.comp (tendsto_atTop_add_const_right _ c tendsto_id))
      (tendsto_ends_of_isFlowLine h' a x).2⟩

/-- **An orbit of trajectories joins one pair of classes.** -/
theorem eq_of_mem_trajectoryOrbits [T2Space M] [CompactSpace M] (d : OrientationData P π)
    {a b a' b' : IrreducibleCriticalClass P π} {O : Set (ℝ → Form M)}
    (hO : O ∈ trajectoryOrbits d a b) (hO' : O ∈ trajectoryOrbits d a' b') : a = a' ∧ b = b' := by
  obtain ⟨⟨A, g⟩, ⟨hg, hA, -⟩, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
  obtain ⟨⟨A', g'⟩, ⟨hg', hA', -⟩, he⟩ := mem_trajectoryOrbits_iff.1 hO'
  obtain ⟨c, rfl⟩ : A' ∈ translationOrbit A := by
    rw [← show translationOrbit A' = translationOrbit A from he]
    exact ⟨0, by simp⟩
  obtain ⟨hs, ht⟩ := eq_ends_of_translate hA hA'
  obtain ⟨Ba, hBa, rfl⟩ := (d.representative a).2
  obtain ⟨Ba', hBa', rfl⟩ := (d.representative a').2
  obtain ⟨Bb, hBb, rfl⟩ := (d.representative b).2
  obtain ⟨Bb', hBb', rfl⟩ := (d.representative b').2
  refine ⟨congrArg _ (Subtype.ext (hBa.trans (hs.trans hBa'.symm))), Subtype.ext ?_⟩
  have key : ∀ (B : IrreducibleCriticalPoint P π) {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M),
      CriticalClass.mk ⟨B.1, B.2.1⟩ = CriticalClass.mk
        ⟨gaugeTransform e k B.1, gaugeTransform_mem_criticalSet P π hk B.2.1⟩ :=
    fun B k hk => Quot.sound ⟨k, hk, rfl⟩
  refine (key Bb hg).trans (Eq.trans (congrArg _ (Subtype.ext ?_)) (key Bb' hg').symm)
  exact (congrArg _ hBb).trans (ht.trans (congrArg _ hBb'.symm))

end General

/-- A gauge transformation by the constant one is the identity. -/
theorem gaugeTransform_const_one (A : Form (FlatTorus 3)) :
    gaugeTransform torusModel (fun _ => 1) A = A :=
  funext fun a => funext fun x => by
    simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]

/-- **The orbit is directed**: on the flat torus a trajectory of index one from the representative
of one class to that of another gives a point from the first to the second class, none from the
second to the first, and none for another pair of classes. -/
theorem exists_trajectoryOrbits_directed :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π) (A : ℝ → Form (FlatTorus 3)),
      a ≠ b ∧ IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) A ∧
        HasIndexOne P.toPerturbationFamily π A ∧
        translationOrbit A ∈ trajectoryOrbits d a b ∧
        translationOrbit A ∉ trajectoryOrbits d b a ∧
        ∀ a' b', translationOrbit A ∈ trajectoryOrbits d a' b' → a' = a ∧ b' = b := by
  obtain ⟨P, π, d, -, a, b, A, hab, -, -, -, hflow, hind, -, hmem, -, -⟩ :=
    exists_trajectoryOrbits_moved_end
  refine ⟨P, π, d, a, b, A, hab, hflow, hind, hmem, fun h => ?_, fun a' b' h => ?_⟩
  · exact hab (eq_of_mem_trajectoryOrbits d hmem h).1
  · exact ⟨(eq_of_mem_trajectoryOrbits d hmem h).1.symm,
      (eq_of_mem_trajectoryOrbits d hmem h).2.symm⟩

/-- The phase `cos (2π x₀) + sin (2π x₀) i` of the first circle. -/
def winding (x : FlatTorus 3) : ℍ[ℝ] :=
  (torusPhase ![1, 0, 0] x).re • (1 : ℍ[ℝ]) + (torusPhase ![1, 0, 0] x).im • imUnit 0

/-- It is a gauge transformation. -/
theorem winding_mem : winding ∈ gaugeGroup (FlatTorus 3) := by
  refine ⟨((Manifold.FlatTorus.contMDiff_re_torusPhase _).smul contMDiff_const).add
    ((Manifold.FlatTorus.contMDiff_im_torusPhase _).smul contMDiff_const), fun x => ?_⟩
  have h : Quaternion.normSq (winding x) = 1 := by
    rw [Quaternion.normSq_def']
    simp [winding, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
    have h1 := Manifold.FlatTorus.norm_torusPhase ![1, 0, 0] x
    have h2 := Complex.sq_norm (torusPhase ![1, 0, 0] x)
    rw [h1, Complex.normSq_apply] at h2
    nlinarith
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (winding x)]

/-- It takes the two values `1` and `-1`. -/
theorem winding_half : winding 0 = 1 ∧
    winding (proj (EuclideanSpace.single 0 (1 / 2 : ℝ))) = -1 := by
  constructor
  · rw [← Manifold.FlatTorus.proj_zero]
    simp [winding, Manifold.FlatTorus.torusPhase_proj]
  · simp only [winding, Manifold.FlatTorus.torusPhase_proj, Fin.sum_univ_three]
    simp [show (2 * (Real.pi : ℂ) * Complex.I * 2⁻¹) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]

/-- **The end counts up to every gauge transformation, not only the constant ones**: on the flat
torus an orbit is a point of the moduli space from `a` to `b` while none of its trajectories ends
at a transform of the representative of `b` by a constant. -/
theorem exists_trajectoryOrbits_wound_end :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π) (A : ℝ → Form (FlatTorus 3)),
      a ≠ b ∧ translationOrbit A ∈ trajectoryOrbits d a b ∧
        ∀ A' ∈ translationOrbit A, ∀ u : ℍ[ℝ], ‖u‖ = 1 →
          ¬ IsFlowLine P.toPerturbationFamily π (d.rep a)
            (gaugeTransform torusModel (fun _ => u) (d.rep b)) A' := by
  obtain ⟨P, π, h⟩ := exists_isAxisPerturbation
  let B0 := diagPoint h (t := 1 / 16) (.inl rfl)
  let B1 := diagPoint h (t := 1 / 8) (.inr rfl)
  have hw := star_mem_gaugeGroup winding_mem
  let B1' : IrreducibleCriticalPoint P.toPerturbationFamily π :=
    ⟨gaugeTransform torusModel (fun x => star (winding x)) B1.1,
      gaugeTransform_mem_criticalSet _ π hw B1.2.1, isIrreducible_gaugeTransform hw B1.2.2⟩
  have hab : IrreducibleCriticalClass.mk B0 ≠ IrreducibleCriticalClass.mk B1 := mk_diagPoint_ne h
  have hB1' : IrreducibleCriticalClass.mk B1' = IrreducibleCriticalClass.mk B1 :=
    (Subtype.ext (Quot.sound ⟨_, hw, rfl⟩)).symm
  obtain ⟨d, hda, hdb⟩ := exists_orientationData_pair B0 B1' (hB1'.symm ▸ hab)
  rw [hB1'] at hdb
  have hflow := isFlowLine_diagPath h
  have hend : gaugeTransform torusModel winding B1'.1 = B1.1 := by
    rw [← gaugeTransform_mul torusModel hw winding_mem,
      funext fun x => star_mul_of_mem_gaugeGroup winding_mem x]
    exact gaugeTransform_const_one _
  refine ⟨P, π, d, _, _, diagPath, hab, mem_trajectoryOrbits_iff.2
    ⟨(diagPath, winding), ⟨winding_mem, ?_, hasIndexOne_diagPath h⟩, rfl⟩, ?_⟩
  · rw [hda, hdb]
    show IsFlowLine _ π _ (gaugeTransform torusModel winding B1'.1) diagPath
    rw [hend]
    exact hflow
  · rintro A' ⟨c, rfl⟩ u hu hA
    rw [hda, hdb] at hA
    have hc : (fun _ : FlatTorus 3 => u) ∈ gaugeGroup (FlatTorus 3) :=
      ⟨contMDiff_const, fun _ => hu⟩
    have hfix : gaugeTransform torusModel (fun x => star (winding x) * u) B1.1 = B1.1 := by
      rw [gaugeTransform_mul torusModel hw hc]
      exact (eq_ends_of_translate hflow hA).2.symm
    have hne : u ≠ 0 := fun h0 => by simp [h0] at hu
    obtain ⟨h0, h1⟩ := winding_half
    rcases B1.2.2 _ (mul_mem_gaugeGroup hw hc) hfix with he | he <;>
      · have e0 := congrFun he 0
        have e1 := congrFun he (proj (EuclideanSpace.single 0 (1 / 2 : ℝ)))
        simp only [h0, star_one, one_mul] at e0
        simp only [h1, star_neg, star_one, neg_one_mul] at e1
        have h2 : u = -u := e0.trans e1.symm
        refine hne ((smul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := ℝ)))
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.2 h2

end GaugeAnalysis.TorusTrajectory

end

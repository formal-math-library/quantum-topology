/-
Trajectories lie in families of trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsPositiveChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Solution

/-!
# Trajectories lie in families of trajectories

On the cylinder over a slice whose solutions are regular, every trajectory lies in a family of
trajectories with the right number of parameters, whose volume is that of the solutions.

## Main results

* `SliceDatum.exists_isTrajectoryChart`: the family through a trajectory.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold Filter Module MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {X Y : {B // N.term.IsCritical B}}

omit [J.Boundaryless] in
/-- The cylinder over a connected slice has no closed part. -/
private theorem exists_time_pos [ConnectedSpace N.Slice] {U : Set (ℝ × N.Slice)} (hU : IsClopen U)
    (h : U.Nonempty) : ∃ y ∈ U, 0 < N.cylinder.time y := by
  obtain ⟨y⟩ : Nonempty N.Slice := inferInstance
  have h1 : 0 < (1 : ℝ) * ((1 : ℝ), y).1 := by simp
  rw [hU.eq_univ h]
  exact ⟨_, mem_univ _, h1.trans_eq (N.cylinder.isEndSystem.apply_map (.inr 0) (1, y)
    (((N.cylinder.endAt (.inr 0)).mem_source_map (1, y)).2 h1)).symm⟩

/-- **Every trajectory lies in a family of trajectories** which comes from a parametrisation of the
solutions with the orientation of the signs. -/
theorem exists_isTrajectoryChart (hE : finrank ℝ E = 3) (hN : N.term.IsSmoothTerm) {k : ℕ}
    (hk : k ≠ 0) (hW : N.cylinder.IsRegularUpTo N.perturbation k)
    (o : (N.perturbation.family Unit).Signs (N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧)))
    {g : N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.gaugeGroup)
    {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.term.IsTrajectory X.1 (N.bundle.gaugeTransform g Y.1) a)
    (hd : ((), pathForm a) ∈ N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k) :
    ∃ r > 0, ∃ (γ : EuclideanSpace ℝ (Fin k) → N.perturbation.problem.SolutionSpace
        (N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k))
      (φ : EuclideanSpace ℝ (Fin k) → ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      Problem.IsPositiveChart (P := N.perturbation.problem) o.sgn (Metric.ball 0 r) γ ∧
        N.term.IsTrajectoryChart X.1 Y.1 (Metric.ball 0 r) φ ∧ φ 0 = a ∧
          ∀ s ∈ Metric.ball 0 r, ∃ u : N.bundle.cylinder.boundedGaugeGroup,
            N.bundle.cylinder.gaugeTransform u.1.1 (γ s).field = pathForm (φ s) ∧
            (LinearIndependent ℝ fun j => QuaternionBundle.conjForm u.1.1 (Problem.direction
              (Problem.tangentVector γ s (EuclideanSpace.single j 1))).2) ∧ ∀ v,
              N.term.IsVariation (pathForm (φ s)) (QuaternionBundle.conjForm u.1.1
                (Problem.direction (Problem.tangentVector γ s v)).2) ∧
              ∃ ξ, N.bundle.cylinder.IsSmooth ξ ∧ (∀ p, (ξ p).re = 0) ∧ ∀ p,
                QuaternionBundle.conjForm u.1.1
                  (Problem.direction (Problem.tangentVector γ s v)).2 p =
                    N.bundle.cylinder.covForm (pathForm (φ s)) ξ p +
                      headForm 3 ℍ[ℝ] (fderiv ℝ (fun s => φ s p.1 p.2) s v) := by
  have hS : N.term.IsRegular := (hW.isMorse (.inr 0)).isRegular
  have : ConnectedSpace N.Slice := (hW.isMorse (.inr 0)).connectedSpace
  have hn := ha.hasNondegenerateEnds hE hS
  let z : N.perturbation.problem.SolutionSpace
      (N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k) :=
    ⟨((), pathForm a), (pathForm_mem_solutions (X := X) (Y := ⟨_, Y.2.gaugeTransform hg⟩) hE ha).1,
      hd⟩
  obtain ⟨D, hD⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hD
  obtain ⟨K, hK⟩ := hn.orderSize_le 1
  obtain ⟨ρ, hρ, h1⟩ := hn.exists_isSolutionChart_of_jets hC one_pos k
  have hreg : N.term.IsRegularAt (pathForm a) k := fun hA hb C hC =>
    (hW.isRegularPoint le_rfl z).isFredholm_sliceDeriv hA hb hC
  obtain ⟨r₀, hr₀, j₀, hj₀⟩ := hreg.exists_isZeroChart hN z.isSolution.isField.1 hK
    z.isSolution.isField.2 hC (Metric.closedBall_mem_nhds 0 (show (0 : ℝ) < ρ from hρ))
  obtain ⟨r, hr, j, hj, γ, hγ0, hγ, ht⟩ := hW.exists_isPositiveChart_of_isZeroChart (by simp [hE])
    (fun U hU h => exists_time_pos hU h) o hk z hC hr₀ hj₀
  choose! w hw using ht
  have hs {s} (hs : s ∈ Metric.ball 0 r) : N.term.IsNearSolution (pathForm a)
      fun p => toForm (w s p) := by
    obtain ⟨v, hv, h2⟩ := N.term.exists_isNearSolution (Q := N.perturbation)
      (fun _ p => N.term.line_toFun p) z.isSolution.isField.1 z.isSolution.isField.2 hC hE
      (hj.apply hs)
    rwa [((hw s hs).1.section_eq hv)]
  have : N.term.line.problem.IsInvariant
      (N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k) :=
    inferInstanceAs (N.perturbation.problem.IsInvariant _)
  obtain ⟨φ, hφ, h2⟩ := ha.exists_isTrajectoryChart hE hS (h1 r j w hj.contDiffOn hj.injOn
    fun s h => ⟨hj.injective_fderiv h, mem_closedBall_zero_iff.1 (hj.mem h), (hw s h).1, hs h⟩)
    hγ.toIsSmoothChart (fun s h => congrArg Prod.snd (hw s h).2)
    fun s _ => hW.isRegularPoint le_rfl (γ s)
  refine ⟨r, hr, γ, φ, hγ, { hφ with exists_isTrajectory := fun h => ?_ }, ?_,
    fun s h => (h2 s h).2⟩
  · obtain ⟨u, hu, h3⟩ := hφ.exists_isTrajectory h
    rw [← QuaternionBundle.gaugeTransform_mul hg hu] at h3
    exact ⟨_, mul_mem hg hu, h3⟩
  · refine (h2 0 (Metric.mem_ball_self hr)).1 ?_
    have h3 := congrArg Prod.snd (hw 0 (Metric.mem_ball_self hr)).2
    simp only [hγ0] at h3
    exact left_eq_add.1 h3

end FurtherProofs.InstantonKnot.SliceDatum

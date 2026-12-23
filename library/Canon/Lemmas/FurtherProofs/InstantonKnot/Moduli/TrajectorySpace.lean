/-
The trajectories between two classes of critical connections as a space with charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CompactChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryParts

/-!
# The space of trajectories

The trajectories from one critical connection to a class of critical connections are the points of a
Hausdorff and Lindelöf space, the space of orbits of the solutions on the cylinder.  Families of
trajectories are open embeddings of open sets of `ℝᵏ` in this space.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.exists_trajectorySpace`
-/

open scoped Manifold Quaternion
open Set Metric Topology
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {X Y : {B // N.term.IsCritical B}} {k : ℕ}

/-- **The space of trajectories** from `X` to the class of `Y` whose linearised equation has `k`
independent solutions: each of its points `q` lies in the image of an open embedding `c q` of an
open set of `ℝᵏ`, and the points are the members of the families `φ q` of trajectories. -/
theorem exists_trajectorySpace (hE : Module.finrank ℝ E = 3) (hN : N.term.IsSmoothTerm) (hk : k ≠ 0)
    (hW : N.cylinder.IsRegularUpTo N.perturbation k)
    {o : (N.perturbation.family Unit).Signs (N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧))}
    (ho : o.IsInvariant) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : LindelofSpace Q)
      (V : Q → Set (EuclideanSpace ℝ (Fin k))) (c : Q → EuclideanSpace ℝ (Fin k) → Q)
      (φ : Q → EuclideanSpace ℝ (Fin k) → ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (v : Q → EuclideanSpace ℝ (Fin k) → Fin k → ℝ × N.Slice → FormSpace),
      (∀ q, IsOpen (V q) ∧ IsOpenEmbedding ((V q).domRestrict (c q)) ∧ (∃ s ∈ V q, c q s = q) ∧
        IsPiece o (V q) (φ q) (v q)) ∧
      (∀ q q', ∀ s ∈ V q, ∀ s' ∈ V q', φ q s = φ q' s' ↔ c q s = c q' s') ∧
      ∀ (Y' : {B // N.term.IsCritical B}) (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
        N.term.IsTrajectory X.1 Y'.1 a → ((), pathForm a) ∈
          N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k →
            ∃ q, ∃ s ∈ V q, φ q s = a := by
  have hS : N.term.IsRegular := (hW.isMorse (.inr 0)).isRegular
  choose r hr γ φ v h1 h2 h3 h4 using exists_isPiece (X := X) (Y := Y) hE hN hk hW ho (Θ := 0)
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  let Q := OrbitSpace N.bundle.cylinder.boundedGaugeGroup
    (N.perturbation.problem.SolutionSpace (N.cylinder.ofDimension N.perturbation.problem
      (limits ⟦X⟧ ⟦Y⟧) k))
  let z (q : Q) := q.exists_mk_eq.choose
  have hz (q : Q) : OrbitSpace.mk (z q) = q := q.exists_mk_eq.choose_spec
  -- the trajectory depends on the orbit alone
  have key {z z'} {s s'} (hs : s ∈ ball 0 (r z)) (hs' : s' ∈ ball 0 (r z')) :
      φ z s = φ z' s' ↔ (OrbitSpace.mk (γ z s) : Q) = OrbitSpace.mk (γ z' s') := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2
        ⟨rfl, (h ▸ (h4 z s hs).1).trans (h4 z' s' hs').1.symm⟩)
    · obtain ⟨g, hg, ht⟩ := (h3 z).exists_isTrajectory hs
      obtain ⟨g', hg', ht'⟩ := (h3 z').exists_isTrajectory hs'
      have h5 := (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 h)).2
      exact eq_of_isGaugeEquivalent_pathForm (Y := ⟨_, Y.2.gaugeTransform hg⟩)
        (Y' := ⟨_, Y.2.gaugeTransform hg'⟩) hS ht ht'
        ((h4 z s hs).1.symm.trans (h5.trans (h4 z' s' hs').1))
  refine ⟨Q, inferInstance, Problem.SolutionSpace.t2Space_orbitSpace,
    N.cylinder.lindelofSpace_orbitSpace fun z hz => hz.1, fun q => ball 0 (r (z q)),
    fun q s => OrbitSpace.mk (γ (z q) s), fun q => φ (z q), fun q => v (z q),
    fun q => ⟨isOpen_ball, (h1 _).isOpenEmbedding,
      ⟨0, mem_ball_self (hr _), (h2 _).trans (hz q)⟩, h3 _⟩, fun q q' s hs s' hs' => key hs hs',
    fun Y' a ha hd => ?_⟩
  let y : N.perturbation.problem.SolutionSpace
      (N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k) :=
    ⟨((), pathForm a), (pathForm_mem_solutions hE ha).1, hd⟩
  have h0 := mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin k))) (hr (z (OrbitSpace.mk y)))
  refine ⟨OrbitSpace.mk y, 0, h0, ?_⟩
  obtain ⟨g, hg, ht⟩ := (h3 (z (OrbitSpace.mk y))).exists_isTrajectory h0
  have h5 := (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1
    ((h2 _).trans (hz (OrbitSpace.mk y))))).2
  exact eq_of_isGaugeEquivalent_pathForm (Y := ⟨_, Y.2.gaugeTransform hg⟩) hS ht ha
    ((h4 _ _ h0).1.symm.trans h5)

end SliceDatum

end FurtherProofs.InstantonKnot

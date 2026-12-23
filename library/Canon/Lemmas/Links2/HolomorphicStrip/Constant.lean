/-
Constant disks as holomorphic strips.
-/
import Canon.FloerAnalysis.Continuation
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# Constant disks

A constant disk is holomorphic for every family of almost complex structures over the strip.  In a
symmetric product its class has multiplicity zero at every point that it does not contain.
-/

open scoped Manifold ContDiff

open HeegaardFloer Metric

namespace Published2.HolomorphicStrip

section Manifold

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x : X}

/-- A constant disk at a common point of the two subsets is a Whitney disk. -/
theorem isWhitneyDisk_const (hx : x ∈ Tα ∩ Tβ) :
    IsWhitneyDisk Tα Tβ x x (ContinuousMap.const _ x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X]

/-- A constant disk is holomorphic for every family of almost complex structures. -/
theorem const_mem_continuationModuli {K : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    (hK : FloerAnalysis.IsAlmostComplexFamily I K) (hx : x ∈ Tα ∩ Tβ) :
    ContinuousMap.const _ x ∈ FloerAnalysis.continuationModuli I K Tα Tβ x x
      (Quot.mk _ ⟨_, isWhitneyDisk_const hx⟩) := by
  have h : ∀ z ∈ ball (0 : ℂ) 1, diskExtension (ContinuousMap.const _ x) z = x := fun z hz =>
    dif_pos (ball_subset_closedBall hz)
  refine ⟨hK, isWhitneyDisk_const hx, rfl, contMDiffOn_const.congr h, fun z hz => ?_⟩
  rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h).mfderiv_eq, mfderiv_const]
  exact (map_zero _).symm

end Manifold

/-- The class of a constant disk has multiplicity zero at the points that the disk does not contain. -/
theorem hasClassMultiplicity_const {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a b : Fin d → Set S} {x : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b) {p : S}
    (hp : ∀ q : Fin d → S, SymmetricProductSpace.mk q = x → ∀ i, q i ≠ p) :
    HasClassMultiplicity SymmetricProductSpace.mk a b p (Quot.mk _ ⟨_, isWhitneyDisk_const hx⟩) 0 := by
  refine ⟨_, isWhitneyDisk_const hx, rfl, ∅, 0, fun z hz => ⟨?_, fun h => absurd h (by simp)⟩,
    fun z h => absurd h (by simp), by simp⟩
  rintro ⟨q, hq, i, hi⟩
  exact (hp q (hq.trans (dif_pos hz)) i hi).elim

end Published2.HolomorphicStrip

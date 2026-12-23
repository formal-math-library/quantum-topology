import Canon.Lemmas.Cluster.QuantumIntertwiner.Elementary
import Canon.Lemmas.Links2.QuantumCluster.Dilog

/-!
# The canonical representation of the quantum double

The operators of the canonical representation of the quantum double on `L²(ℝ ^ I)` are an
irreducible Weyl system for the form of the double, and the pull-back along the monomial part of a
mutation is a unitary that carries the generators of the mutated feed to their monomial images.
-/

open Cluster MeasureTheory

namespace Published2.QuantumCluster

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The canonical representation is a Weyl system for the form of the double. -/
theorem weylSystem_doubleSystem (f : RationalFeed I) (ħ : ℝ) :
    WeylSystem ((2 * Real.pi * ħ) • doubleForm ℝ f) (f.doubleSystem ħ) := by
  rw [smul_doubleForm]
  exact f.weylSystem_doubleSystem ħ

omit [DecidableEq I] in
/-- The canonical representation is irreducible. -/
theorem irreducible_doubleSystem (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) :
    WeylSystem.Irreducible (f.doubleSystem ħ) := fun K hK h =>
  WeylSystem.irreducible_schrodinger K hK fun w x hx => by
    obtain ⟨v, rfl⟩ := f.surjective_phaseMap hħ w
    exact h v x hx

/-- The pull-back along the monomial part of a mutation is unitary and intertwines the canonical
representations. -/
theorem exists_mutationPullback (f : RationalFeed I) (ħ : ℝ) (k : I) :
    ∃ P : Schrodinger.L2 I ≃ₗᵢ[ℂ] Schrodinger.L2 I,
      P.toLinearIsometry.toContinuousLinearMap = f.mutationPullback k (Equiv.refl I) ∧
        ∀ v x, P ((RationalFeed.ClusterTransformation.mutation f k).doubleSystem ħ v x) =
          f.doubleSystem ħ (doubleMonomialMap ℝ f.ε k v) (P x) := by
  have hinv : Function.Involutive (f.mutationPullback k (Equiv.refl I)) := fun h => by
    refine Lp.ext ?_
    filter_upwards [f.coeFn_mutationPullback k (f.mutationPullback k (Equiv.refl I) h),
      (LinearMap.measurePreserving_volume_of_involutive
        (f.logMutationPrime_involutive k)).quasiMeasurePreserving.ae
          (f.coeFn_mutationPullback k h)] with a e1 e2
    rw [e1, e2, f.logMutationPrime_involutive k a]
  refine ⟨⟨LinearEquiv.ofInvolutive _ hinv, fun h => ?_⟩, rfl, fun v x => ?_⟩
  · simp [RationalFeed.mutationPullback, norm_relabelling_apply]
  · rw [doubleMonomialMap_eq]
    exact f.intertwines_mutationPullback ħ k v x

end Published2.QuantumCluster

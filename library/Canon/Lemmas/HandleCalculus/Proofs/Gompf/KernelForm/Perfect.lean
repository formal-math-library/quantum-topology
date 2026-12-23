/-
Duality of twisted homology over a principal ideal domain.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Kronecker

/-!
# Duality of twisted homology over a principal ideal domain

Let `R` be a principal ideal domain.  Every linear functional on the twisted homology of a space
is the evaluation of a cocycle.

## Main result

* `Canon.EdgeTwist.exists_cocycleEval_eq_of_isPrincipalIdealRing`
-/

open Finsupp Set

noncomputable section

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] [IsDomain R]
  [IsPrincipalIdealRing R] {k : ℕ}

variable (θ : EdgeTwist X R)

/-- The cycles of a space are the kernel of a map into a free module. -/
private theorem exists_ker_eq_relCycles {R : Type} [CommRing R] (θ : EdgeTwist X R) :
    ∃ d : TwistedChains X R k →ₗ[R] TwistedChains X R (k - 1),
      LinearMap.ker d = relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) k := by
  obtain _ | k := k
  · exact ⟨0, by rw [LinearMap.ker_zero]; exact twistedWithin_univ.symm⟩
  · refine ⟨θ.boundary k, Submodule.ext fun z => ?_⟩
    exact ⟨fun hz => ⟨twistedWithin_univ (R := R).ge trivial, hz⟩, fun hz => hz.2⟩

/-- The cochain of a functional on chains. -/
private theorem linearCombination_single_eq {R : Type} [CommRing R]
    (e : TwistedChains X R k →ₗ[R] R) (c : TwistedChains X R k) :
    linearCombination R (fun σ => e (single σ 1)) c = e c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single σ a => rw [linearCombination_single, ← map_smul, smul_single_one]

/-- Every functional on twisted homology is the evaluation of a cocycle. -/
theorem exists_cocycleEval_eq_of_isPrincipalIdealRing (g : θ.Homology univ k →ₗ[R] R) :
    ∃ φ, θ.cocycleEval k φ = g := by
  obtain ⟨d, hd⟩ := θ.exists_ker_eq_relCycles (k := k)
  obtain ⟨e, he⟩ := d.exists_comp_subtype_eq_of_free
    (g ∘ₗ relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) k ∘ₗ
      (LinearEquiv.ofEq _ _ hd).toLinearMap)
  have hZ : ∀ z : relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) k,
      e z = g (relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) k z) := fun z =>
    LinearMap.congr_fun he ⟨z, hd.ge z.2⟩
  have hφ : θ.coboundary k (fun σ => e (single σ 1)) = 0 := by
    funext σ
    have hc : θ.boundary k (single σ 1) ∈
        relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) k := by
      obtain _ | k := k
      · exact twistedWithin_univ (R := R).ge trivial
      · exact ⟨twistedWithin_univ (R := R).ge trivial, θ.boundary_boundary _⟩
    have h := θ.linearCombination_boundary (fun σ => e (single σ 1)) (single σ 1)
    rw [linearCombination_single_eq, linearCombination_single, one_smul, hZ ⟨_, hc⟩,
      relClass_eq_zero.2 ⟨single σ 1, twistedWithin_univ (R := R).ge trivial, by simp⟩,
      map_zero] at h
    exact h.symm
  refine ⟨⟨_, hφ⟩, LinearMap.ext fun a => ?_⟩
  obtain ⟨z, rfl⟩ := relClass_surjective a
  rw [← hZ]
  exact linearCombination_single_eq e z

end Canon.EdgeTwist

end

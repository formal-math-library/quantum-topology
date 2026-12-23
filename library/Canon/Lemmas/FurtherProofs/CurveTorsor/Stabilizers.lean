/-
Stabilisers in the Galois group of functions, points and elements of the Lie algebra.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.ExtendLie
import Mathlib.FieldTheory.KrullTopology

/-!
# Open stabilisers

Let `Ω` be an algebraic extension of `K` and `G = Spec H` a group of finite type over a subfield `k`
of `K`. The automorphisms of `Ω` over `K` that are close to the identity in the Krull topology fix a
given function on `G` over `Ω`, a given point and a given element of the Lie algebra, as each of
them is described by finitely many elements of `Ω`.

## Main results

* `CurveTorsor.eventually_rTensor_eq`, `CurveTorsor.eventually_twistPoint_eq`,
  `CurveTorsor.eventually_twistLie_eq`.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Module
open scoped Topology

namespace CurveTorsor

variable {k K Ω : Type*} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] [Algebra.IsIntegral K Ω] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The automorphisms close to the identity fix a given element. -/
theorem eventually_apply_eq (a : Ω) : ∀ᶠ σ : Ω ≃ₐ[K] Ω in 𝓝 1, σ a = a :=
  (stabilizer_isOpen_of_isIntegral a).mem_nhds (one_mem (MulAction.stabilizer (Ω ≃ₐ[K] Ω) a))

/-- The automorphisms close to the identity fix a given function. -/
theorem eventually_rTensor_eq (F : Ω ⊗[k] H) : ∀ᶠ σ : Ω ≃ₐ[K] Ω in 𝓝 1,
    (σ.restrictScalars k).toLinearMap.rTensor H F = F := by
  induction F using TensorProduct.induction_on with
  | zero => exact .of_forall fun σ => map_zero _
  | add F G hF hG => exact (hF.and hG).mono fun σ h => by rw [map_add, h.1, h.2]
  | tmul c a => exact (eventually_apply_eq c).mono fun σ h => congrArg (· ⊗ₜ[k] a) h

variable [Algebra.FiniteType k H]

/-- The automorphisms close to the identity fix a given point. -/
theorem eventually_twistPoint_eq (g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) :
    ∀ᶠ σ : Ω ≃ₐ[K] Ω in 𝓝 1, twistPoint (σ.restrictScalars k) g = g := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k H›.out
  have h : ∀ᶠ σ : Ω ≃ₐ[K] Ω in 𝓝 1, ∀ a ∈ s, σ (g.ofConv (1 ⊗ₜ a)) = g.ofConv (1 ⊗ₜ a) :=
    (Filter.eventually_all_finset s).2 fun a _ => eventually_apply_eq _
  refine h.mono fun σ hσ => WithConv.ofConv_injective (Algebra.TensorProduct.ext
    (Subsingleton.elim _ _) (AlgHom.ext_of_adjoin_eq_top hs fun a ha => ?_))
  exact (twistPoint_apply _ g a).trans (hσ a ha)

/-- The automorphisms close to the identity fix a given element of the Lie algebra. -/
theorem eventually_twistLie_eq (ξ : PointDerivation Ω (Ω ⊗[k] H)) :
    ∀ᶠ σ : Ω ≃ₐ[K] Ω in 𝓝 1, twistLie (σ.restrictScalars k) ξ = ξ := by
  have h : ξ ∈ Submodule.span Ω (Set.range (extend (k := k) (H := H) Ω)) := by
    rw [span_range_extend]
    trivial
  induction h using Submodule.span_induction with
  | mem ξ hξ =>
    obtain ⟨ξ, rfl⟩ := hξ
    exact .of_forall fun σ => twistLie_extend _ _ _
  | zero => exact .of_forall fun σ => lie_ext fun a => by simp
  | add ξ η _ _ hξ hη => exact (hξ.and hη).mono fun σ h => by rw [twistLie_add, h.1, h.2]
  | smul c ξ _ hξ =>
    exact (hξ.and (eventually_apply_eq c)).mono fun σ h => by
      rw [twistLie_smul, h.1]
      exact congrArg (· • ξ) h.2

end CurveTorsor

end

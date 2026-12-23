/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Product
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.RepresentationRing

/-!
# Restriction to a subgroup and coherent states

Let a compact group `K` have coherent states whose representations generate the unit ideal of the
representation ring, and let the image of `φ : H → K` contain all elements that keep the line of the
state.  Then the restriction from `K` to `H` is injective on the equivariant `K_0` of an algebra,
and a class for `K` is a multiple of a given class when its restriction is one of the restricted
class.

## Main results

* `KTheory.CoherentStates.GeneratesUnit.mem`: classes whose products with the representations lie
  in a submodule.
* `KTheory.CoherentStates.eq_zero_of_restrictMap_eq_zero`: the restriction is injective.
* `KTheory.CoherentStates.exists_k0Product_eq`: multiples of a given class.
-/

open Filter Matrix Topology

namespace KTheory.CoherentStates

variable {K : Type*} [Group K] [TopologicalSpace K] {S : CoherentStates K}

/-- A submodule over the representation ring contains a class when it contains its products with the
representations in large degree. -/
theorem GeneratesUnit.mem (hS : S.GeneratesUnit) {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] {σ : K →* (R →ₐ[ℂ] R)} {D : AddSubgroup (equivariantK0 σ)}
    (hD : ∀ a, ∀ z ∈ D, k0Product (isCommutingPair_scalars σ) a z ∈ D) {z : equivariantK0 σ}
    (hz : ∀ᶠ N in atTop, k0Product (isCommutingPair_scalars σ) (S.repClass N) z ∈ D) :
    z ∈ D := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hz
  obtain ⟨s, a, ha⟩ := hS M
  have h₁ := FurtherProofs.CoherentStates.k0Product_idemClass_one_left (isCommutingPair_scalars σ)
    continuous_const z
  have h₂ : k0Product (isCommutingPair_scalars σ) (∑ j ∈ s, k0Product (isCommutingPair_scalars
      (1 : K →* (ℂ →ₐ[ℂ] ℂ))) (a j) (S.repClass (M + j))) z = z :=
    (congrArg (fun c => k0Product (isCommutingPair_scalars σ) c z) ha).trans h₁
  rw [← h₂, map_sum, AddMonoidHom.finsetSum_apply]
  refine sum_mem fun j _ => ?_
  rw [← FurtherProofs.CoherentStates.k0Product_k0Product _ (isCommutingPair_scalars σ)]
  exact hD _ _ (hM _ (Nat.le_add_right M j))

variable [IsTopologicalGroup K] [CompactSpace K] {R R' B : Type*} [NormedRing R]
  [NormedAlgebra ℂ R] [CompleteSpace R] [NormedRing R'] [NormedAlgebra ℂ R'] [CompleteSpace R']
  [Ring B] [Algebra ℂ B] {σ : K →* (R →ₐ[ℂ] R)} {σ' : K →* (R' →ₐ[ℂ] R')} {σB : K →* (B →ₐ[ℂ] B)}
  {H : Type*} [Group H] [TopologicalSpace H] {φ : H →* K} {τ : H →* (R →ₐ[ℂ] R)}
  {τ' : H →* (R' →ₐ[ℂ] R')} {τB : H →* (B →ₐ[ℂ] B)}

/-- **The restriction of equivariant classes is injective.** -/
theorem eq_zero_of_restrictMap_eq_zero (hS : S.GeneratesUnit)
    (hL : ∀ g, ‖S.overlap g‖ = 1 → g ∈ Set.range φ) (hsum : HasRestrictedSummands φ)
    (hφ : Continuous φ) (hσ : Continuous fun q : K × R => σ q.1 q.2)
    (hτ : ∀ h r, AlgHom.id ℂ R (σ (φ h) r) = τ h (AlgHom.id ℂ R r)) {y : equivariantK0 σ}
    (hy : restrictMap hτ hφ y = 0) : y = 0 := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  obtain rfl : τ = σ.comp φ := MonoidHom.ext fun h => AlgHom.ext fun r => (hτ h r).symm
  have h := S.index_restrictGroup hσ hL hsum hφ y
  rw [show restrictGroup σ hφ y = 0 from hy, map_zero] at h
  refine AddSubgroup.mem_bot.1 (hS.mem (fun a z hz => ?_)
    ((Filter.Germ.coe_eq.1 h.symm).mono fun N hN => hN))
  rw [AddSubgroup.mem_bot.1 hz, map_zero]
  exact zero_mem _

/-- **A class whose restriction is a multiple of a restricted class** is a multiple of the class. -/
theorem exists_k0Product_eq (hS : S.GeneratesUnit) (hL : ∀ g, ‖S.overlap g‖ = 1 → g ∈ Set.range φ)
    (hsum : HasRestrictedSummands φ) (hφ : Continuous φ)
    (hσ : Continuous fun q : K × R => σ q.1 q.2) (hσ' : Continuous fun q : K × R' => σ' q.1 q.2)
    {f : R' →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} (hf : Continuous f) (h : IsCommutingPair σ' σB σ f g)
    (h' : IsCommutingPair τ' τB τ f g)
    (hτ : ∀ h r, AlgHom.id ℂ R (σ (φ h) r) = τ h (AlgHom.id ℂ R r))
    (hτ' : ∀ h r, σ' (φ h) r = τ' h r)
    (hτB : ∀ h r, AlgHom.id ℂ B (σB (φ h) r) = τB h (AlgHom.id ℂ B r)) (b : equivariantK0 σB)
    (x : equivariantK0 τ') {z : equivariantK0 σ}
    (hz : restrictMap hτ hφ z = k0Product h' x (restrictMap hτB hφ b)) :
    ∃ w, k0Product h w b = z := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  obtain rfl : τ = σ.comp φ := MonoidHom.ext fun h => AlgHom.ext fun r => (hτ h r).symm
  obtain rfl : τ' = σ'.comp φ := MonoidHom.ext fun h => AlgHom.ext fun r => (hτ' h r).symm
  obtain rfl : τB = σB.comp φ := MonoidHom.ext fun h => AlgHom.ext fun r => (hτB h r).symm
  have h₁ := S.index_restrictGroup hσ hL hsum hφ z
  rw [show restrictGroup σ hφ z = _ from hz] at h₁
  have h₂ := h₁.symm.trans (S.index_k0Product hσ hσ' hL hsum hφ hf h x b)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → equivariantK0 σ', S.index hσ' hL hsum x = (u : Filter.Germ atTop _) :=
    (Quotient.exists_rep (S.index hσ' hL hsum x)).imp fun u hu => hu.symm
  rw [hu] at h₂
  refine AddMonoidHom.mem_range.1 (hS.mem (D := ((k0Product h).flip b).range) ?_
    ((Filter.Germ.coe_eq.1 h₂).mono fun N hN => ⟨u N, hN.symm⟩))
  rintro a _ ⟨w, rfl⟩
  refine ⟨k0Product (isCommutingPair_scalars σ') a w, ?_⟩
  exact k0Product_assoc (isCommutingPair_scalars σ') h h (isCommutingPair_scalars σ)
    (fun c => f.commutes c) (fun _ => rfl) (fun _ => rfl) a w b

end KTheory.CoherentStates

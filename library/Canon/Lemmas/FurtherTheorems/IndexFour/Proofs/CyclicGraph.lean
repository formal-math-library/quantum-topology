import Canon.Lemmas.FurtherTheorems.IndexFour.Invariance
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CycleRecognition
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CyclicInvariant
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.FixedDimension

/-!
# The principal graph of the subfactor of an automorphism

The subfactor `{x ⊕ θ x}` of the matrices over a factor has the cycle of length `2 n` as principal
graph if `θ` has outer period `n`, and the two-sided path if no power of `θ` is inner.

## Main results

* `FurtherTheorems.IndexFour.IsCyclicPair.isomorphic_affineDynkinA`
* `FurtherTheorems.IndexFour.IsCyclicPair.isomorphic_dynkinAInftyInfty`
-/

universe u v

open scoped TensorProduct
open VonNeumannAlgebra (jonesIndex)

namespace FurtherTheorems.IndexFour

open PointedGraph Subfactor Crossed Module

/-- An injective homomorphism preserves the dimension of a subalgebra. -/
theorem finrank_map_of_injective {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {f : A →⋆ₐ[ℂ] B}
    (hf : Function.Injective f) (S : StarSubalgebra ℂ A) :
    finrank ℂ (S.map f) = finrank ℂ S :=
  (Submodule.equivMapOfInjective f.toAlgHom.toLinearMap hf
    S.toSubalgebra.toSubmodule).finrank_eq.symm

variable {H A : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {θ : A ≃⋆ₐ[ℂ] A} {φ : A →ₗ[ℂ] ℂ} {V : Type v} {Γ : PointedGraph V}

/-- The closed walks on the principal graph of the subfactor of an automorphism, from the commutant
of the coefficients in the crossed product. -/
theorem IsCyclicPair.walkCount_eq (hp : IsCyclicPair θ N M) (hφ : IsTracialFactor φ)
    (hΓ : N.IsPrincipalGraph M Γ) {D : Type} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {δ : Circle → D →⋆ₐ[ℂ] D} {n : ℕ} (hδ : HasSimpleWeights δ n) {g : D →⋆ₐ[ℂ] Crossed θ}
    (hg : Function.Injective g) (hgδ : ∀ c a, rot θ c (g a) = g (δ c a))
    (hrange : ∀ x, (∀ a, (∀ c, rot θ c a = a) → a * x = x * a) ↔ x ∈ Set.range g) (k : ℕ) :
    Γ.walkCount (2 * k) Γ.base = cycleCount n k := by
  have hJ := hp.isJonesTower hφ hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1
  rw [← Tower.finrank_relativeCommutant_eq_walkCount hJ hΓ.2.2.2.2 k,
    relativeCommutant_fixedLevel_zero hg hgδ hrange,
    finrank_map_of_injective (tensorHom_id_injective hg), hδ.finrank_fixedLevel]

/-- **An automorphism of outer period `n` gives the cycle of length `2 n`.** -/
theorem IsCyclicPair.isomorphic_affineDynkinA (hp : IsCyclicPair θ N M) (hφ : IsTracialFactor φ)
    (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4) {n : ℕ} {u : A} {γ : ℂ}
    (h : IsTwist θ n u γ) : Γ.Isomorphic (affineDynkinA (2 * n - 1)) :=
  have := hφ.nontrivial
  ((isomorphic_of_cycleCount hΓ h4 fun k => hp.walkCount_eq hφ hΓ (hasSimpleWeights_laurent h.pos)
    h.loop_injective h.rot_loop (forall_commute_iff_mem_range_loop h hφ.hasTrivialCentre)
      k).resolve_right fun h0 => h.pos.ne' h0.1).2

/-- The coefficients of a scalar. -/
theorem at_scalarHom (c : ℂ) (j : ℤ) :
    at' (scalarHom (Crossed θ) c) j = if 0 = j then c • 1 else 0 := by
  have h : scalarHom (Crossed θ) c = term θ (c • 1) 0 := by
    unfold term
    rw [ofAdd_zero, map_one, OneMemClass.coe_one, mul_one, map_smul, map_one]
    exact Algebra.algebraMap_eq_smul_one c
  rw [h, at_term]

/-- If no power of `θ` is inner, only the scalars commute with the coefficients of the crossed
product. -/
theorem forall_commute_iff_mem_range_scalarHom (hfree : ∀ k, 0 < k → IsFree (θ ^ k))
    (hA : HasTrivialCentre A) (x : Crossed θ) :
    (∀ a, (∀ c, rot θ c a = a) → a * x = x * a) ↔ x ∈ Set.range (scalarHom (Crossed θ)) := by
  have hfree' : ∀ j : ℤ, j ≠ 0 → IsFree (θ ^ j) := fun j hj => by
    obtain ⟨k, rfl | rfl⟩ := j.eq_nat_or_neg
    · rw [zpow_natCast]
      exact hfree k (by omega)
    · rw [zpow_neg, zpow_natCast]
      exact (hfree k (by omega)).inv
  constructor
  · intro hx
    have h1 : ∀ j a, a * at' x j = at' x j * (θ ^ j) a := fun j a => by
      rw [← at_coeffHom_mul, hx _ fun c => rot_coeffHom c a, at_mul_coeffHom]
    obtain ⟨c, hc⟩ := hA (at' x 0) fun a => ((h1 0 a).trans (by rw [zpow_zero]; rfl)).symm
    refine ⟨c, ext_at fun j => ?_⟩
    rw [at_scalarHom]
    split_ifs with hj
    · rw [← hj, hc]
    · exact (hfree' j (Ne.symm hj) _ (h1 j)).symm
  · rintro ⟨c, rfl⟩ a -
    exact (Algebra.commutes c a).symm

/-- **An automorphism no power of which is inner gives the two-sided path.** -/
theorem IsCyclicPair.isomorphic_dynkinAInftyInfty (hp : IsCyclicPair θ N M)
    (hφ : IsTracialFactor φ) (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4)
    (hfree : ∀ k, 0 < k → IsFree (θ ^ k)) : Γ.Isomorphic dynkinAInftyInfty := by
  have := hφ.nontrivial
  have := (coeffHom_injective (θ := θ)).nontrivial
  exact ((isomorphic_of_cycleCount hΓ h4 fun k => hp.walkCount_eq hφ hΓ hasSimpleWeights_scalar
    (g := scalarHom _) (algebraMap ℂ (Crossed θ)).injective
    (fun c a => AlgHomClass.commutes (rot θ c) a)
    (forall_commute_iff_mem_range_scalarHom hfree hφ.hasTrivialCentre) k).resolve_left
      fun h0 => absurd h0.1 (by omega)).2

end FurtherTheorems.IndexFour

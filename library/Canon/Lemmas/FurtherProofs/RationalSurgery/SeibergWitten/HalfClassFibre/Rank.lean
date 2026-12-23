/-
Ranks of lattices of transition classes.
-/
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Ranks

Two pieces of algebra over a Noetherian domain, used for abelian groups.  The first bounds the
rank of the quotient of the classes of a surface by those extending over either side of a
splitting.  The second deduces from a bound on the rank that an invariant with values in a
finitely generated group is determined up to torsion by a second invariant that is additive on
relations of the first.

## Main results

* `SeibergWitten.finite_quotient_sup_and_finrank_le`: the rank of the quotient.
-/

open Module Submodule

namespace FurtherProofs.RationalSurgery.SeibergWitten

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- **The rank of a quotient by two subgroups.**  If two subgroups each contain `g` independent
elements, the ambient group has rank at most `2 g` and their intersection has rank at most `r`,
then the quotient by both is finitely generated of rank at most `r`. -/
theorem finite_quotient_sup_and_finrank_le {H : Type*} [AddCommGroup H] [Module R H]
    [Module.Finite R H] {g r : ℕ} (hH : finrank R H ≤ 2 * g) {K₁ K₂ : Submodule R H}
    {v₁ v₂ : Fin g → H} {L₁ L₂ : H →ₗ[R] Fin g → R} (hv₁ : ∀ i, v₁ i ∈ K₁) (hv₂ : ∀ i, v₂ i ∈ K₂)
    (hL₁ : ∀ i, L₁ (v₁ i) = Pi.single i 1) (hL₂ : ∀ i, L₂ (v₂ i) = Pi.single i 1)
    (hr : finrank R ↥(K₁ ⊓ K₂) ≤ r) :
    Module.Finite R (H ⧸ (K₁ ⊔ K₂)) ∧ finrank R (H ⧸ (K₁ ⊔ K₂)) ≤ r := by
  have key : ∀ {K : Submodule R H} {v : Fin g → H} {L : H →ₗ[R] Fin g → R}, (∀ i, v i ∈ K) →
      (∀ i, L (v i) = Pi.single i 1) → g ≤ finrank R K := fun {K v L} hv hL => by
    let c : (Fin g → R) →ₗ[R] K := Fintype.linearCombination R fun i => ⟨v i, hv i⟩
    have hc : Function.LeftInverse (L.comp K.subtype) c := fun y => by
      rw [Fintype.linearCombination_apply, map_sum]
      simp only [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, hL]
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    simpa using LinearMap.finrank_le_finrank_of_injective (f := c) hc.injective
  refine ⟨inferInstance, ?_⟩
  let T : K₁ × K₂ →ₗ[R] H := K₁.subtype.coprod K₂.subtype
  have hrange : LinearMap.range T = K₁ ⊔ K₂ := by simp [T, LinearMap.range_coprod]
  have hker : finrank R (LinearMap.ker T) ≤ r := by
    have hmem : ∀ p : LinearMap.ker T, (p.1.1 : H) ∈ K₁ ⊓ K₂ := fun p => by
      refine Submodule.mem_inf.2 ⟨p.1.1.2, ?_⟩
      have h : (p.1.1 : H) + p.1.2 = 0 := LinearMap.mem_ker.1 p.2
      rw [eq_neg_of_add_eq_zero_left h]
      exact K₂.neg_mem p.1.2.2
    let j : LinearMap.ker T →ₗ[R] ↥(K₁ ⊓ K₂) :=
      (K₁.subtype ∘ₗ LinearMap.fst R K₁ K₂ ∘ₗ (LinearMap.ker T).subtype).codRestrict _ hmem
    refine (LinearMap.finrank_le_finrank_of_injective (f := j) fun p q h => ?_).trans hr
    have h1 : (p.1.1 : H) = q.1.1 := congrArg (fun x : ↥(K₁ ⊓ K₂) => (x : H)) h
    have hp : (p.1.1 : H) + p.1.2 = 0 := LinearMap.mem_ker.1 p.2
    have hq : (q.1.1 : H) + q.1.2 = 0 := LinearMap.mem_ker.1 q.2
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext
      (add_left_cancel (hp.trans (hq.symm.trans (congrArg (· + _) h1.symm))))))
  have h1 := (LinearMap.ker T).finrank_quotient_add_finrank
  rw [T.quotKerEquivRange.finrank_eq, hrange] at h1
  have h3 : finrank R K₁ + finrank R K₂ ≤ finrank R (K₁ × K₂) := by
    let f := LinearMap.fst R K₁ K₂
    have h := (LinearMap.ker f).finrank_quotient_add_finrank
    rw [(f.quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq] at h
    have := LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.inr R K₁ K₂).codRestrict (LinearMap.ker f) fun y => LinearMap.mem_ker.2 rfl)
      fun a b hab => congrArg (fun p : LinearMap.ker f => p.1.2) hab
    omega
  have h2 := (K₁ ⊔ K₂).finrank_quotient_add_finrank
  have := key hv₁ hL₁
  have := key hv₂ hL₂
  omega

end FurtherProofs.RationalSurgery.SeibergWitten

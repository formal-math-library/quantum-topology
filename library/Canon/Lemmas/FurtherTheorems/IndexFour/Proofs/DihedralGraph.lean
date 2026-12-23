import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CyclicGraph
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.DihedralInvariant

/-!
# The principal graph of the subfactor of two involutions

The subfactor `P ^ σ` of the crossed product `P ⋊ τ` has the extended diagram of type `D` with
`m + 3` vertices as principal graph if `τ σ` has outer period `m ≥ 2`, and the infinite diagram of
type `D` if no power of `τ σ` is inner.

## Main results

* `FurtherTheorems.IndexFour.IsDihedralPair.isomorphic_affineDynkinD`
* `FurtherTheorems.IndexFour.IsDihedralPair.isomorphic_dynkinDInfty`
-/

universe u v

open scoped TensorProduct
open VonNeumannAlgebra (jonesIndex)

namespace FurtherTheorems.IndexFour

open PointedGraph Subfactor Crossed Module

variable {H A : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} [Ring A] [StarRing A] [Algebra ℂ A] {σ τ : A ≃⋆ₐ[ℂ] A} {n : ℕ}
  {u w : A} {γ : ℂ} {φ : A →ₗ[ℂ] ℂ} {V : Type v} {Γ : PointedGraph V}

/-- If the subfactor is irreducible, the product of the involutions is outer. -/
theorem IsDihedralPair.two_le [Nontrivial A] (hp : IsDihedralPair σ τ N M)
    (hirr : IsIrreducible N M) (h : IsTwist (τ * σ) n u γ) : 2 ≤ n := by
  obtain ⟨ι, s, hs, -, hN⟩ := hp
  by_contra h1
  obtain rfl : n = 1 := by
    have := h.pos
    omega
  obtain ⟨c, hc⟩ := hirr.2 (ι (star u) * s : M.toStarSubalgebra) (Subtype.property _)
    (VonNeumannAlgebra.mem_commutant_iff.2 fun x hx => by
      obtain ⟨a, ha, hax⟩ := (hN ⟨x, hirr.1 hx⟩).1 hx
      have h2 : τ a = u * a * star u := by
        rw [← h.pow_apply, pow_one]
        exact congrArg τ ha.symm
      have h3 : ι a * (ι (star u) * s) = ι (star u) * s * ι a := by
        rw [mul_assoc, hs.mul_apply, h2, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
          mul_assoc u, ← mul_assoc (star u), h.star_mul_self, one_mul]
      rw [hax] at h3
      exact congrArg Subtype.val h3)
  have h2 : ι 0 + ι (star u) * s = ι (c • 1) + ι 0 * s := by
    rw [map_zero, zero_mul, zero_add, add_zero]
    exact (Subtype.ext hc).trans ((congrArg (c • ·) (map_one ι)).symm.trans
      (ι.toAlgHom.toLinearMap.map_smul c 1).symm)
  have h3 := h.star_mul_self
  rw [(hs.ext h2).2, zero_mul] at h3
  exact zero_ne_one h3

variable [StarModule ℂ A]

/-- The closed walks on the principal graph of the subfactor of two outer involutions, from the
commutant of the fixed points in the crossed product. -/
theorem IsDihedralPair.two_mul_walkCount_eq (hp : IsDihedralPair σ τ N M)
    (h : IsInvolutionPair σ τ w) (hφ : IsTracialFactor φ) (hΓ : N.IsPrincipalGraph M Γ) {D : Type}
    [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D] {δ : Circle → D →⋆ₐ[ℂ] D}
    {ε : D →⋆ₐ[ℂ] D} (hδ : HasSimpleWeights δ n) (hε : ∀ b, ε (ε b) = b)
    (hεδ : ∀ c b, ε (δ c b) = δ c⁻¹ (ε b)) {g : D →⋆ₐ[ℂ] Crossed (τ * σ)}
    (hg : Function.Injective g) (hgδ : ∀ i a, h.action i (g a) = g (Option.elim' ε δ i a))
    (hrange : ∀ x, (∀ a, (∀ i, h.action i a = a) → a * x = x * a) ↔ x ∈ Set.range g) {k : ℕ}
    (hk : 1 ≤ k) : 2 * Γ.walkCount (2 * k) Γ.base = cycleCount n k := by
  have hJ := hp.isJonesTower h hφ hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1
  rw [← Tower.finrank_relativeCommutant_eq_walkCount hJ hΓ.2.2.2.2 k,
    relativeCommutant_fixedLevel_zero hg hgδ hrange,
    finrank_map_of_injective (tensorHom_id_injective hg), hδ.two_mul_finrank_fixedLevel hε hεδ hk]

/-- **Two outer involutions with a product of outer period `m` give the extended diagram of type
`D` with `m + 3` vertices.** -/
theorem IsDihedralPair.isomorphic_affineDynkinD (hp : IsDihedralPair σ τ N M)
    (hφ : IsTracialFactor φ) (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4)
    (h : IsDihedralTwist σ τ n u w γ) : Γ.Isomorphic (affineDynkinD (n + 2)) := by
  have := hφ.nontrivial
  have hn := h.two_le
  obtain ⟨v, h, hv⟩ := h.exists_sigma_mul_eq_one hφ.hasTrivialCentre
  exact ((isomorphic_of_two_mul_cycleCount hΓ h4 (by omega) fun k hk =>
    hp.two_mul_walkCount_eq h.toIsInvolutionPair hφ hΓ (hasSimpleWeights_laurent h.isTwist.pos)
      (reflect_reflect _ fun _ => rfl)
      (fun c b => (reflect_rot _ _ b).trans (by rw [← inv_pow])) h.isTwist.loop_injective
      (h.action_loop hv) (h.forall_commute_iff_mem_range_loop hφ) hk).resolve_right
        fun h0 => by omega).2

/-- **Two outer involutions with a product of which no power is inner give the infinite diagram of
type `D`.** -/
theorem IsDihedralPair.isomorphic_dynkinDInfty (hp : IsDihedralPair σ τ N M)
    (hφ : IsTracialFactor φ) (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4)
    (h : IsInvolutionPair σ τ w) (hfree : ∀ k, 0 < k → IsFree ((τ * σ) ^ k)) :
    Γ.Isomorphic dynkinDInfty := by
  have := hφ.nontrivial
  have := (coeffHom_injective (θ := τ * σ)).nontrivial
  exact ((isomorphic_of_two_mul_cycleCount hΓ h4 zero_ne_one fun k hk =>
    hp.two_mul_walkCount_eq h hφ hΓ hasSimpleWeights_scalar (ε := StarAlgHom.id ℂ ℂ) (fun _ => rfl)
      (fun _ _ => rfl) (g := scalarHom _) (algebraMap ℂ (Crossed (τ * σ))).injective
      (fun i c => (AlgHomClass.commutes (h.action i) c).trans (by cases i <;> rfl))
      (fun x => (h.forall_commute_iff hφ x).trans
        (forall_commute_iff_mem_range_scalarHom hfree hφ.hasTrivialCentre x))
      hk).resolve_left fun h0 => by omega).2

end FurtherTheorems.IndexFour

/-
The Alexander polynomials of a link in an integral homology sphere as orders of an Alexander module.
-/
import Canon.Lemmas.FurtherTheorems.TorresFormula.FreeHomology
import Canon.Lemmas.FurtherTheorems.TorresFormula.OrientedTube
import Canon.FurtherTheorems.TorresFormula

/-!
# Alexander polynomials and Alexander modules

## Main result

* `FurtherTheorems.TorresFormula.isAlexanderPolynomial_iff_isOrder`: let `ψ` be a surjection of the
  group of a link onto `ℤⁿ` whose kernel is the commutator subgroup and which sends the positive
  meridians to the basis vectors.  The Alexander polynomials of the link are the Laurent polynomials
  `Δ` such that `Δ(t₁⁻¹, …, tₙ⁻¹)` is an order of the Alexander module of `ψ`.
-/

open scoped Manifold ContDiff
open FundamentalGroup

namespace FurtherTheorems.TorresFormula

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M n}

/-- Moving a positive meridian along a path gives a positive meridian. -/
theorem IsMeridian.map_path {i : Fin n} {x y : L.complement} {g : FundamentalGroup L.complement x}
    (hg : IsMeridian o L i g) (γ : Path x y) :
    IsMeridian o L i (fundamentalGroupMulEquivOfPath γ g) := by
  obtain ⟨T, hT, δ, rfl⟩ := hg
  exact ⟨T, hT, δ.trans γ, fundamentalGroupMulEquivOfPath_trans δ γ _⟩

/-- A homomorphism of a group to `ℤⁿ` whose kernel is the commutator subgroup is the only one with
its values on elements that it sends to the basis vectors. -/
theorem eq_of_apply_eq_single {G : Type*} [Group G] {φ χ : G →* Multiplicative (Fin n → ℤ)}
    (hφ : φ.ker = commutator G) {m : Fin n → G}
    (hm : ∀ i, φ (m i) = Multiplicative.ofAdd (Pi.single i 1))
    (hm' : ∀ i, χ (m i) = Multiplicative.ofAdd (Pi.single i 1)) : φ = χ := by
  ext1 g
  have key : ∀ ξ : G →* Multiplicative (Fin n → ℤ),
      (∀ i, ξ (m i) = Multiplicative.ofAdd (Pi.single i 1)) →
        ξ (List.ofFn fun i => m i ^ (φ g).toAdd i).prod = φ g := fun ξ hξ => by
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    simp [hξ, Finset.sum_apply, Pi.single_apply]
  have h1 : g * (List.ofFn fun i => m i ^ (φ g).toAdd i).prod⁻¹ ∈ commutator G := by
    rw [← hφ, MonoidHom.mem_ker, map_mul, map_inv, key φ hm, mul_inv_cancel]
  have h2 := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker χ h1)
  rw [map_mul, map_inv, key χ hm', mul_inv_eq_one] at h2
  exact h2.symm

/-- The Alexander polynomials of a link in an integral homology sphere as orders: let `ψ` be a
surjection of the group of the link onto `ℤⁿ` whose kernel is the commutator subgroup and which
sends the positive meridians of the components to the basis vectors.  The action of the Alexander
module of `ψ` is conjugation, the inverse of the deck translation, so the variables are inverted. -/
theorem isAlexanderPolynomial_iff_isOrder [PathConnectedSpace L.complement] [CompactSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {x : L.complement}
    (ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ))
    (hψ : Function.Surjective ψ) (hker : ψ.ker = commutator (FundamentalGroup L.complement x))
    (hmer : ∀ (i : Fin n) (g : FundamentalGroup L.complement x), IsMeridian o L i g →
      ψ g = Multiplicative.ofAdd (Pi.single i 1)) (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    IsAlexanderPolynomial o L Δ ↔
      Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (Alexander.MultiModule ψ hψ)
        (AddMonoidAlgebra.mapDomain (fun s => -s) Δ) := by
  constructor
  · rintro ⟨-, x', e, Δ₀, he, hΔ₀, rfl⟩
    obtain ⟨T, hT⟩ := exists_tube_preservesOrientation L o
    let δ : Path x x' := PathConnectedSpace.somePath x x'
    let φ : FundamentalGroup L.complement x' →* Multiplicative (Fin n → ℤ) :=
      AddMonoidHom.toMultiplicativeRight ((e : _ →+ Fin n → ℤ).comp
        (Manifold3.freeClass.comp (MonoidHom.toAdditive Abelianization.of)))
    have hφ : ψ = φ.comp (fundamentalGroupMulEquivOfPath δ).toMonoidHom := by
      refine eq_of_apply_eq_single hker (m := fun i => fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (T.basePoint i) x) (T.meridianClass i))
        (fun i => hmer i _ ⟨T, hT, _, rfl⟩) fun i => ?_
      exact congrArg Multiplicative.ofAdd (he i _ (IsMeridian.map_path ⟨T, hT, _, rfl⟩ δ))
    refine (isOrder_multiModule_iff_isAlexanderPolynomial ψ hψ
      (fundamentalGroupMulEquivOfPath δ).symm e (fun g => ?_) Δ₀).2 hΔ₀
    rw [hφ]
    simp [φ]
  · intro h
    obtain ⟨e, he⟩ := exists_freeFirstHomology_addEquiv ψ hψ hker
    have hΔ := mapDomain_mapDomain_symm e Δ
    exact ⟨hM, x, e, AddMonoidAlgebra.mapDomain e.symm Δ, fun i g hg =>
      (he g).trans (congrArg Multiplicative.toAdd (hmer i g hg)),
      (isOrder_multiModule_iff_isAlexanderPolynomial ψ hψ (MulEquiv.refl _) e
        (fun g => (he g).symm) _).1 (hΔ.symm ▸ h), hΔ.symm⟩

end FurtherTheorems.TorresFormula

/-
Galois cocycles with values in a semisimple group over the function field of a curve.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.FixedSection
import Canon.Lemmas.FurtherProofs.CurveTorsor.FixedVectors
import Canon.Lemmas.FurtherProofs.CurveTorsor.InvariantTorus
import Canon.Lemmas.FurtherProofs.CurveTorsor.TorusPoints

/-!
# Steinberg's theorem over the function field of a curve

Let `G` be a connected semisimple group over an algebraically closed field `k` of characteristic
zero and `K` the function field of a curve over `k`, with algebraic closure `Ω`. A cocycle of the
Galois group with values in `G(Ω)` twists the action on `Lie G` over `Ω`. The twisted action fixes a
generic element, and the invariants of this element are those of an element `η` fixed by the Galois
group itself. The two are conjugate, so the cocycle is equivalent to one with values in the
centraliser of `η`. This is a torus, and there cocycles are trivial because norms are surjective.

## Main results

* `CurveTorsor.exists_eq_mul_inv_twistPoint`
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Module
open scoped Topology

universe u

namespace CurveTorsor

variable {k Ω H : Type u} {K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K]
  [CurveField.IsCurveField k K] [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  [IsAlgClosure K Ω] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsKilling k (PointDerivation k H)]

/-- **Steinberg's theorem** over the function field of a curve: the cocycles of the Galois group
with values in a connected semisimple group are trivial. -/
theorem exists_eq_mul_inv_twistPoint {c : (Ω ≃ₐ[K] Ω) → WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)}
    (hc : ∀ σ τ, c (σ * τ) = c σ * twistPoint (σ.restrictScalars k) (c τ))
    (h1 : ∀ᶠ σ in 𝓝 1, c σ = 1) :
    ∃ g, ∀ σ, c σ = g * (twistPoint (σ.restrictScalars k) g)⁻¹ := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : IsGalois K Ω := ⟨⟩
  have : Infinite K := .of_injective _ (Nat.cast_injective (R := K))
  have := isKilling (k := k) (H := H) Ω
  have := connectedSpace_tensorProduct k H Ω
  let Ad := lieAdjointRepresentation Ω (Ω ⊗[k] H)
  have hAd (σ : Ω ≃ₐ[K] Ω) (g) (ξ : PointDerivation Ω (Ω ⊗[k] H)) :
      twistLie (σ.restrictScalars k) (Ad g ξ) =
        Ad (twistPoint (σ.restrictScalars k) g) (twistLie (σ.restrictScalars k) ξ) :=
    twistLie_adjoint _ g ξ
  have hinv (g ξ) : Ad g⁻¹ (Ad g ξ) = ξ := Ad.inv_self_apply g ξ
  obtain ⟨δ, hδ, hδ0, hgen⟩ := exists_invariant_torus Ω (Ω ⊗[k] H)
  let s (σ : Ω ≃ₐ[K] Ω) : PointDerivation Ω (Ω ⊗[k] H) →+ PointDerivation Ω (Ω ⊗[k] H) :=
    AddMonoidHom.mk' (fun ξ => Ad (c σ) (twistLie (σ.restrictScalars k) ξ)) fun ξ η => by
      rw [twistLie_add, map_add]
  obtain ⟨ξ, hξ, hδξ⟩ := exists_fixed_apply_ne_zero s
    (fun σ a ξ => by
      change Ad _ _ = _ • Ad _ _
      rw [twistLie_smul, map_smul]
      rfl)
    (fun σ τ ξ => by
      change Ad _ _ = Ad _ (twistLie _ (Ad _ _))
      rw [hAd, twistLie_twistLie, hc, map_mul]
      rfl)
    (fun ξ => by
      obtain ⟨E, hE, hEσ⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1
        (h1.and (eventually_twistLie_eq (k := k) ξ))
      refine ⟨E, hE, fun σ hσ => ?_⟩
      obtain ⟨h2, h3⟩ := hEσ hσ
      change Ad _ _ = _
      rw [h2, h3, map_one]
      rfl)
    hδ.1 hδ0
  have hξ' (σ : Ω ≃ₐ[K] Ω) : Ad (c σ) (twistLie (σ.restrictScalars k) ξ) = ξ := hξ σ
  obtain ⟨η, hη, hση⟩ := exists_fixed_slice Ω ξ
  have hη' (σ : Ω ≃ₐ[K] Ω) : twistLie (σ.restrictScalars k) η = η :=
    hση _ fun P hP => by rw [← hP.2 (c σ), hξ']
  obtain ⟨hconj, X, _, _, _, φ, hφ, hφη⟩ := hgen η (by rwa [← hη δ hδ])
  obtain ⟨g, hg⟩ := hconj ξ fun P hP => (hη P hP).symm
  let T (σ : Ω ≃ₐ[K] Ω) : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) →* WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) :=
    twistHom (σ.restrictScalars k)
  have hT (σ τ z) : T σ (T τ z) = T (σ * τ) z := twistPoint_twistPoint _ _ z
  have hTη (σ z) : Ad (T σ z) η = twistLie (σ.restrictScalars k) (Ad z η) := by
    rw [hAd, hη']
    rfl
  obtain ⟨z, hz⟩ := exists_eq_mul_inv_of_torus (K := K) hφ
    (fun σ t => (hφη _).1 (by
      refine (hTη σ _).trans ?_
      rw [(hφη _).2 ⟨t, rfl⟩, hη']))
    (c := fun σ => g⁻¹ * c σ * T σ g)
    (fun σ => (hφη _).1 (by
      change Ad _ _ = _
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hTη, hg]
      exact (congrArg (Ad g⁻¹) ((hξ' σ).trans hg.symm)).trans (hinv g η)))
    (fun σ τ => by
      change _ = _ * T σ _
      rw [map_mul, map_mul, map_inv, hT, hc]
      change g⁻¹ * (c σ * T σ (c τ)) * _ = _
      group)
    ((h1.and (eventually_twistPoint_eq g)).mono fun σ h => by
      change g⁻¹ * c σ * twistPoint _ g = 1
      rw [h.1, h.2, mul_one, inv_mul_cancel])
  refine ⟨g * z, fun σ => ?_⟩
  have h : g⁻¹ * c σ * T σ g = z * (T σ z)⁻¹ := hz σ
  change c σ = g * z * (T σ (g * z))⁻¹
  rw [map_mul, mul_inv_rev, ← mul_assoc, mul_assoc g, ← h]
  group

end CurveTorsor

end

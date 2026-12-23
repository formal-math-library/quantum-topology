import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.AffineSpace
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedCover

/-!
# Strict localisations and closed subschemes

Strict localisations are compatible with closed subschemes, and they have a universal property.

## Main results

* `exists_algHom_of_surjective`: the fibre of a strict localisation over a strictly local closed
  subscheme.
* `exists_algHom_of_weaklyEtale`: the universal property of strict localisations.
-/

universe u

open TensorProduct IsLocalRing ComparisonTheorems.GeometricCanonicalBasis StatementNotions
open StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft includeRight)

namespace FurtherNotions.WebsterWilliamson

/-- The kernel of the map to the base change along a surjective map. -/
theorem mem_map_of_one_tmul_eq_zero {A K B : Type*} [CommRing A] [CommRing K] [CommRing B]
    [Algebra A K] [Algebra A B] (hK : Function.Surjective (algebraMap A K)) {b : B}
    (hb : (1 : K) ⊗ₜ[A] b = 0) : b ∈ (RingHom.ker (algebraMap A K)).map (algebraMap A B) := by
  have h : (1 : A) ⊗ₜ[A] b ∈ RingHom.ker (Algebra.TensorProduct.map (Algebra.ofId A K) (.id A B)) :=
    (Algebra.TensorProduct.map_tmul ..).trans (by rw [map_one]; exact hb)
  rw [Algebra.TensorProduct.rTensor_ker _ hK] at h
  let I := (RingHom.ker (algebraMap A K)).map (algebraMap A B)
  have h' : (RingHom.ker (Algebra.ofId A K)).map (includeLeft : A →ₐ[A] A ⊗[A] B) ≤
      I.comap (Algebra.TensorProduct.lid A B) := Ideal.map_le_iff_le_comap.2 fun a ha ↦ by
    change a • (1 : B) ∈ I
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Ideal.mem_map_of_mem _ ha
  have h'' : (1 : A) • b ∈ I := h' h
  rwa [one_smul] at h''

/-- Let `K` be a strictly local quotient of `A`. Then a weakly étale local `A`-algebra whose closed
point lies over that of `K` has `K` as a quotient, by the same equations. -/
theorem exists_algHom_of_surjective {A K B : Type u} [CommRing A] [CommRing K] [CommRing B]
    [Algebra A K] [Algebra A B] [IsLocalRing K] [HasEtaleSections K] [IsLocalRing B]
    [Algebra.WeaklyEtale A B] (hK : Function.Surjective (algebraMap A K))
    (h : ∀ a, IsUnit (algebraMap A B a) → IsUnit (algebraMap A K a)) :
    ∃ q : B →ₐ[A] K, ∀ b, q b = 0 → b ∈ (RingHom.ker (algebraMap A K)).map (algebraMap A B) := by
  have : Nontrivial (B ⊗[A] K) := nontrivial_tensorProduct_of_surjective hK fun a ha h' ↦
    not_isUnit_zero (ha ▸ h a h')
  have : Nontrivial (K ⊗[A] B) := (Algebra.TensorProduct.comm A K B).toEquiv.nontrivial
  have hs := Algebra.TensorProduct.includeRight_surjective B hK
  have : IsLocalRing (K ⊗[A] B) :=
    .of_surjective' (includeRight : B →ₐ[A] K ⊗[A] B).toRingHom hs
  have := IsLocalHom.of_surjective (includeRight : B →ₐ[A] K ⊗[A] B).toRingHom hs
  have : IsLocalHom (algebraMap K (K ⊗[A] B)) := ⟨fun c hc ↦ by
    obtain ⟨a, rfl⟩ := hK c
    refine h a ((isUnit_map_iff (includeRight : B →ₐ[A] K ⊗[A] B).toRingHom _).1 ?_)
    rw [← IsScalarTower.algebraMap_apply] at hc
    exact ((includeRight : B →ₐ[A] K ⊗[A] B).commutes a).symm ▸ hc⟩
  let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom A K (K ⊗[A] B))
    (WeaklyEtale.bijective_algebraMap K (K ⊗[A] B))
  refine ⟨e.symm.toAlgHom.comp includeRight, fun b hb ↦ mem_map_of_one_tmul_eq_zero hK ?_⟩
  exact (map_eq_zero_iff e.symm e.symm.injective).1 hb

/-- **The universal property of strict localisations**: a map to a strictly local ring that
respects the closed points extends to them. -/
theorem exists_algHom_of_weaklyEtale {k S B C : Type u} [Field k] [CommRing S] [CommRing B]
    [CommRing C] [Algebra k S] [Algebra k B] [Algebra k C] [Algebra S B] [IsScalarTower k S B]
    [Algebra.WeaklyEtale S B] [IsLocalRing C] [HasEtaleSections C] (ρ : B →ₐ[k] k) (ρ' : C →ₐ[k] k)
    {σ : S →ₐ[k] C} (h : ρ'.comp σ = ρ.comp (IsScalarTower.toAlgHom k S B)) :
    ∃ φ : B →ₐ[k] C, φ.comp (IsScalarTower.toAlgHom k S B) = σ := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower k S C := .of_algebraMap_eq fun c ↦ (σ.commutes c).symm
  let := (ρ'.comp σ).toRingHom.toAlgebra
  let f : B →ₐ[S] k := { ρ with commutes' := fun s ↦ congr($h.symm s) }
  let g : C →ₐ[S] k := { ρ' with commutes' := fun s ↦ rfl }
  let ψ : C ⊗[S] B →ₐ[S] k := Algebra.TensorProduct.lift g f fun _ _ ↦ .all _ _
  have hψ : (RingHom.ker ψ).comap (algebraMap C (C ⊗[S] B)) = RingHom.ker ρ' := Ideal.ext fun c ↦ by
    change ψ (c ⊗ₜ 1) = 0 ↔ g c = 0
    simp [ψ]
  have := RingHom.ker_isMaximal_of_surjective ρ' fun c ↦ ⟨algebraMap k C c, ρ'.commutes c⟩
  have := RingHom.ker_isPrime ψ
  have : (RingHom.ker ψ).LiesOver (maximalIdeal C) :=
    ⟨(hψ.trans (eq_maximalIdeal inferInstance)).symm⟩
  have := HasEtaleSections.faithfullyFlat_of_liesOver C (RingHom.ker ψ)
  obtain ⟨s⟩ := WeaklyEtale.nonempty_algHom C (C ⊗[S] B)
  refine ⟨((s.restrictScalars S).comp includeRight).restrictScalars k, AlgHom.ext fun x ↦ ?_⟩
  exact ((s.restrictScalars S).comp includeRight).commutes x

end FurtherNotions.WebsterWilliamson

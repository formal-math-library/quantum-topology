/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactReal.Conjugation
import Canon.Lemmas.Lie.CompactStrata.RootForms
import Canon.Lemmas.Lie.CompactStrata.RootPlanes
import Canon.Lemmas.RootSystem.WeylCharacterProduct
import Canon.Lemmas.Verlinde.AlcoveComplex.Antisymmetrization

/-!
# The Weyl numerator on the maximal torus

In the coordinates of a frame whose matrix is the orthogonal sum of the Cartan matrices of the
factors, the Weyl denominator times the product of the Weyl characters of a tuple `x` is the
antisymmetrisation of `x + ρ` over the product of the Weyl groups.

## Main results

* `LieStrata.IsCompactFrame.eq_rho_of_two_smul_eq_sum`: half the sum of the positive roots is `ρ`.
* `LieStrata.IsCompactFrame.coeff_denominator_mul_prod_weylCharacter`: Weyl's formula.
-/

noncomputable section

open Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex
open scoped Matrix.Norms.L2Operator

namespace LieStrata.IsCompactFrame

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
  {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {B : LieAlgebra.Basis (Σ j, I j) H}
  {n : Type*} [Fintype n] [DecidableEq n] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {S : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame S φ B τ) {P : ℕ} {β : Fin P → (Σ j, I j) → ℤ}
  (hβ : Function.Injective β) (hrange : Set.range β = positiveRootSet B)

include hF hβ hrange

omit hβ in
/-- The positive roots of a frame are those of the datum with its matrix. -/
theorem image_eq_finite_positiveRoots_toFinset [DecidableEq (Σ j, I j)]
    {D : CartanDatum (Σ j, I j)} (hD : ∀ p q, B.A p q = D.cartan q p) (hfin : D.IsFiniteType) :
    hfin.finite_positiveRoots.toFinset = Finset.univ.image β := by
  refine Finset.ext fun γ => ?_
  rw [Set.Finite.mem_toFinset, Finset.mem_image, show
    (∃ k ∈ (Finset.univ : Finset (Fin P)), β k = γ) ↔ γ ∈ Set.range β by simp, hrange]
  exact ⟨fun h => ⟨h.2, (hF.mem_roots_iff hD).1 h.1⟩,
    fun h => ⟨(hF.mem_roots_iff hD).2 ⟨h.2.1, h.2.2⟩, h.1⟩⟩

/-- Half the sum of the positive roots has all its coordinates equal to one. -/
theorem eq_rho_of_two_smul_eq_sum {ρ : (Σ j, I j) → ℤ}
    (hρ : 2 • ρ = ∑ k, rootWeight B (β k)) : ρ = fun _ => 1 := by
  classical
  obtain ⟨D, hD, hfin⟩ := B.exists_cartanDatum
  have h := hfin.finsum_toWeight_positiveRoots
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin.finite_positiveRoots,
    hF.image_eq_finite_positiveRoots_toFinset hrange hD hfin,
    Finset.sum_image fun _ _ _ _ h => hβ h] at h
  have hw : ∀ k, rootWeight B (β k) = D.toWeight (β k) := fun k => funext fun q => by
    simp [rootWeight, CartanDatum.toWeight_apply, hD]
  simp only [hw, h] at hρ
  funext q
  have h2 := congrFun hρ q
  simp only [Pi.smul_apply, CartanDatum.rho] at h2
  simpa using h2

variable [DecidableEq J] [∀ j, DecidableEq (I j)] (hsimple : ∀ j, (C j).IsSimple)
  (hsame : ∀ j i i', B.A ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i)
  (hother : ∀ j j' i i', j ≠ j' → B.A ⟨j, i⟩ ⟨j', i'⟩ = 0)
include hsimple hsame hother

/-- **Weyl's formula on the maximal torus**: the denominator times the product of the Weyl
characters of the factors is the antisymmetrisation of `x + ρ`. -/
theorem coeff_denominator_mul_prod_weylCharacter {x : ∀ j, I j → ℤ} (hx : ∀ j i, 0 ≤ x j i)
    (z : (Σ j, I j) → ℤ) :
    (AddMonoidAlgebra.single (fun _ => 1) (1 : ℤ) *
        (∏ k, (1 - AddMonoidAlgebra.single (-rootWeight B (β k)) (1 : ℤ))) *
        ∏ j, AddMonoidAlgebra.mapDomain (Function.ExtendByZero.hom ℤ (Sigma.mk j))
          ((C j).weylCharacter (x j))).coeff z =
      antisymmetrization C (Finsupp.single (fun j => x j + (C j).rho) 1) fun j i => z ⟨j, i⟩ := by
  obtain ⟨D, hD, hfin⟩ := B.exists_cartanDatum
  have hs : ∀ j i i', D.cartan ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i i' := fun j i i' => by
    rw [← hD, hsame]
  have ho : ∀ j j' i i', j ≠ j' → D.cartan ⟨j, i⟩ ⟨j', i'⟩ = 0 := fun j j' i i' hne => by
    rw [← hD, hother _ _ _ _ hne.symm]
  have hden : AddMonoidAlgebra.single (fun _ => 1) (1 : ℤ) *
      (∏ k, (1 - AddMonoidAlgebra.single (-rootWeight B (β k)) (1 : ℤ))) =
        D.weylAlternant D.rho := by
    rw [hfin.weylAlternant_rho_eq_prod, hF.image_eq_finite_positiveRoots_toFinset hrange hD hfin,
      Finset.prod_image fun _ _ _ _ h => hβ h]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ => ?_)
    congr 3
    funext q
    simp [rootWeight, CartanDatum.toWeight_apply, hD]
  have hprod : D.weylCharacter (fun p => x p.1 p.2) =
      ∏ j, AddMonoidAlgebra.mapDomain (Function.ExtendByZero.hom ℤ (Sigma.mk j))
        ((C j).weylCharacter (x j)) :=
    AddMonoidAlgebra.ext (Finsupp.ext fun w => by
      rw [hfin.coeff_weylCharacter_sigma hs ho (fun j => (hsimple j).1) hx,
        AddMonoidAlgebra.coeff_prod_mapDomain_extendByZero])
  rw [hden, ← hprod, hfin.weylAlternant_rho_mul_weylCharacter,
    show (fun p => x p.1 p.2) + D.rho =
      fun p : Σ j, I j => (fun j => x j + (C j).rho) p.1 p.2 from rfl,
    hfin.weylAlternant_sigma hs ho (fun j => (hsimple j).1) (y := fun j => x j + (C j).rho)
      (fun j i => by have := hx j i; simp only [Pi.add_apply, CartanDatum.rho]; omega),
    AddMonoidAlgebra.coeff_prod_mapDomain_extendByZero, antisymmetrization_single_apply hsimple]

end LieStrata.IsCompactFrame

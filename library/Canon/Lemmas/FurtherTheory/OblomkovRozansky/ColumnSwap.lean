/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.EquivariantTensor.ParityShift
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.StatementNotions.OblomkovRozansky.KoszulPresentation
import Canon.OblomkovRozansky.KoszulMatrices.Twist

/-!
# Exchanging the columns of a Koszul matrix

Exchanging the two entries of some rows of a Koszul matrix replaces their generators by the dual
ones.  The factorization stays the same up to a shift of the parity by the number of these rows and
a twist by the product of their weights.

## Main results

* `FurtherTheory.nonempty_koszulPresentation`: a presentation from a basis with the Koszul signs.
* `FurtherTheory.KoszulPresentation.exchange`: the exchange of columns.
* `FurtherTheory.KoszulPresentation.exists_exchange`: the same for regular weights.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

open scoped symmDiff

namespace FurtherTheory

open ExteriorMonomial EquivariantTensor

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι] {a b : ι → S.Point → ℂ}
  {χ : ι → StrongGroup G n ℓ → ℂˣ} {X : MixedFactorization S F}

/-- A basis in which the differential has the coefficients of the Koszul differential, with the
parities and weights of the monomials, presents a factorization by a Koszul matrix. -/
theorem nonempty_koszulPresentation (e : Module.Basis (Finset ι) ℂ X.carrier)
    (hrep : ∀ h A, X.rep h (e A) =
      ((∏ k ∈ A, (χ k (strongProj G n ℓ h))⁻¹ : ℂˣ) : ℂ) • e A)
    (hsign : ∀ A, X.sign (e A) = (-1 : ℂ) ^ A.card • e A)
    (hdiff : ∀ z A A', e.repr (X.diff ∅ z (e A)) A' =
      koszulCoeff b z A A' + koszulCoeff a z A' A) :
    Nonempty (KoszulPresentation a b (weightAction χ) X) := by
  let θ := (Pi.basisFun ℂ ι).ExteriorAlgebra
  let φ : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] X.carrier := θ.equiv e (Equiv.refl _)
  have hφ : ∀ A, φ (θ A) = e A := fun A => θ.equiv_apply A e (Equiv.refl _)
  have hD : ∀ z v, X.diff ∅ z (φ v) = φ (ExteriorAlgebra.ι ℂ (fun k => a k z) * v +
      CliffordAlgebra.contractLeft (∑ k, b k z • LinearMap.proj k) v) := fun z v => by
    refine koszul_of_basis (fun A => ?_) v
    refine (congrArg (X.diff ∅ z) (hφ A)).trans (e.repr.injective (Finsupp.ext fun A' => ?_))
    rw [hdiff, ← repr_koszul e b a z A A']
    exact congrArg (fun v => e.repr v A')
      (Finset.sum_congr rfl fun k _ => congrArg _ (hφ _).symm)
  refine ⟨.ofDiff φ (fun h => map_of_basis fun A => ?_) (involute_of_basis fun A => ?_) hD⟩
  · rw [show (Pi.basisFun ℂ ι).ExteriorAlgebra = θ from rfl, hφ, hrep, Units.coe_prod]
  · rw [show (Pi.basisFun ℂ ι).ExteriorAlgebra = θ from rfl, hφ, hsign]

/-- Exchanging the entries of the rows in `R` shifts the parity by the number of these rows and
twists by the product of their weights. -/
theorem KoszulPresentation.exchange (P : KoszulPresentation a b (weightAction χ) X)
    (R : Finset ι) {ψ : EquivGroup G n ℓ →* ℂˣ} (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (e : ∀ h, ψ h = ∏ k ∈ R, χ k (strongProj G n ℓ h)) :
    Nonempty (KoszulPresentation (fun k => if k ∈ R then b k else a k)
      (fun k => if k ∈ R then a k else b k)
      (weightAction fun k => if k ∈ R then (χ k)⁻¹ else χ k)
      (if Odd R.card then parityShift.obj ((characterTwist ψ hψ).obj X)
        else (characterTwist ψ hψ).obj X)) := by
  obtain ⟨f, -, hf, hs, hd, -⟩ := P.exists_basis R
  have hrep : ∀ h A, (ψ h : ℂ) • X.rep h (f A) = ((∏ k ∈ A,
      ((if k ∈ R then (χ k)⁻¹ else χ k) (strongProj G n ℓ h))⁻¹ : ℂˣ) : ℂ) • f A := fun h A => by
    rw [hf, smul_smul, ← Units.val_mul, e, ← mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun k _ => mul_inv_cancel _, one_mul]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp
  split_ifs with hR
  · have hsign : ∀ A, -X.sign (f A) = (-1 : ℂ) ^ A.card • f A := fun A => by
      rw [hs, pow_add, hR.neg_one_pow, neg_one_mul, neg_smul, neg_neg]
    exact nonempty_koszulPresentation (X := parityShift.obj ((characterTwist ψ hψ).obj X)) f hrep
      hsign hd
  · have hsign : ∀ A, X.sign (f A) = (-1 : ℂ) ^ A.card • f A := fun A => by
      rw [hs, pow_add, (Nat.not_odd_iff_even.1 hR).neg_one_pow, one_mul]
    exact nonempty_koszulPresentation (X := (characterTwist ψ hψ).obj X) f hrep hsign hd

/-- If the weights of the exchanged rows are regular characters, so is their product, and the twist
exists. -/
theorem KoszulPresentation.exists_exchange (P : KoszulPresentation a b (weightAction χ) X)
    (R : Finset ι) (h : ∀ k ∈ R, ∃ ψ ∈ regularCharacters R₀ n ℓ, ∀ s, χ k s = ψ s) :
    ∃ (ψ : EquivGroup G n ℓ →* ℂˣ) (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ),
      (∀ h, ψ h = ∏ k ∈ R, χ k (strongProj G n ℓ h)) ∧
      Nonempty (KoszulPresentation (fun k => if k ∈ R then b k else a k)
        (fun k => if k ∈ R then a k else b k)
        (weightAction fun k => if k ∈ R then (χ k)⁻¹ else χ k)
        (if Odd R.card then parityShift.obj ((characterTwist ψ hψ).obj X)
          else (characterTwist ψ hψ).obj X)) := by
  choose! ψ hψ e using h
  have hp : ∀ h, (∏ k ∈ R, ψ k).comp (strongProj G n ℓ) h =
      ∏ k ∈ R, χ k (strongProj G n ℓ h) := fun h => by
    rw [MonoidHom.comp_apply, MonoidHom.finsetProd_apply]
    exact Finset.prod_congr rfl fun k hk => (e k hk _).symm
  exact ⟨_, (prod_mem hψ).2.1, hp, P.exchange R _ hp⟩

end FurtherTheory

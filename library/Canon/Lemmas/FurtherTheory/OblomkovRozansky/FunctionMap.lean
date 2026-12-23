/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.Lemmas.OblomkovRozansky.CharacterTwist
import Canon.MatrixFactorization.Equivariant.TensorForms
import Canon.OblomkovRozansky.ReducedSpace

/-!
# Multiplication by a function with a character

A regular function that the group multiplies by a character maps the twist of a factorization to the
factorization.  On the reduced space each eigenvalue of `X` is such a function.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.functionHom`: multiplication by the function.
* `FurtherTheory.eigenvalueHom`: multiplication by a diagonal entry of `X`.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky

namespace MatrixFactorization.EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F f : S.Point → ℂ} (χ : TwistCharacter R₀ n ℓ) (hf : f ∈ S.ring)
  (hχ : ∀ h z, (χ.char h : ℂ) * f (h • z) = f z) (P : MixedFactorization S F)

include hf in
/-- The total operator is linear over the functions fixed by the root subgroups. -/
theorem total_smul_of_fixed (hroot : ∀ (a : Root n ℓ) t z, f (rootSubgroup (G := G) a t • z) = f z)
    {m : Finset (Root n ℓ) → S.Point → P.carrier} (hm : m ∈ S.cochains P.carrier) :
    P.total (fun T z => f z • m T z) = fun T z => f z • P.total m T z := by
  have hc := BorelSpace.ceOn_pointwise (L := fun z => f z • LinearMap.id) P.rational P.rational
    (fun w => smul_mem_regularMaps hf (const_mem_regularMaps w))
    (fun a t z w => by simp [hroot]) Finset.univ hm
  funext T z
  exact (congrArg₂ (· + ·) (congrFun (congrFun hc T) z)
    (congrFun (congrFun (Forms.mul_smul_right _ _ f P.diff m) T) z)).trans (smul_add _ _ _).symm

/-- Multiplication by a function with a character, from the twist. -/
def functionHom : P.twist χ ⟶ P where
  field := Forms.single ∅ fun z => f z • LinearMap.id
  homogeneous := BorelSpace.isHomogeneous_single_empty
    (fun w => smul_mem_regularMaps hf (const_mem_regularMaps w)) (fun z w => by simp)
    fun s z w => by simp [twistRep_apply, smul_smul, ← hχ (strongIncl G n ℓ s) z]
  comm m hm := by
    have ha (m' : Finset (Root n ℓ) → S.Point → P.carrier) :
        S.act P.sign P.sign (Forms.single ∅ fun z => f z • LinearMap.id) m' =
          fun T z => f z • m' T z :=
      BorelSpace.act_single_empty_of_even P.sign_sign (fun z w => by simp) m'
    rw [twist_total]
    exact (ha _).trans (((congrArg P.total (ha m)).trans (total_smul_of_fixed hf P (fun a t z => by
      rw [← hχ (rootSubgroup a t) z, χ.rootSubgroup_eq_one, Units.val_one, one_mul]) hm)).symm)

end MatrixFactorization.EquivariantFactorization

namespace FurtherTheory

variable {n : ℕ}

/-- The character `λ²`, inverse to that of the entries of `X`. -/
def squareCharacter (n ℓ : ℕ) : TwistCharacter unitFunctions n ℓ where
  char :=
    { toFun := fun h => h.2.2.1 ^ 2
      map_one' := one_pow 2
      map_mul' := fun _ _ => mul_pow _ _ 2 }
  regular := by
    have h : (fun h : EquivGroup Unit n ℓ => (h.2.2.1 : ℂ)) ∈ equivGroupRing unitFunctions n ℓ :=
      Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    exact pow_mem h 2
  rootSubgroup_eq_one _ _ := one_pow 2

/-- The group multiplies a diagonal entry of `X` by the inverse of `λ²`. -/
theorem eigenvalue_smul (i : Fin n) (h : EquivGroup Unit n 2) (z : (reducedSpace n).Point) :
    ((squareCharacter n 2).char h : ℂ) * (h • z).X i i = z.X i i := by
  have e := conj_apply_self (h.2.1 0).2 (fun _ : Unit => z.upper) () i
  show ((h.2.2.1 ^ 2 : ℂˣ) : ℂ) * (((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) *
    conj (h.2.1 0 : GL (Fin n) ℂ) (fun _ : Unit => z.X) () i i) = z.X i i
  rw [e, ← mul_assoc, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, one_mul]

/-- Multiplication by a diagonal entry of `X`, a map from the twist. -/
def eigenvalueHom (i : Fin n) {F : (reducedSpace n).Point → ℂ}
    (P : MixedFactorization (reducedSpace n) F) : P.twist (squareCharacter n 2) ⟶ P :=
  P.functionHom _ (X_mem_reducedRing i i) (eigenvalue_smul i)

end FurtherTheory

end

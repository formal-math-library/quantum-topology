/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NumberTheory.PrimeSquareClasses
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Components
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.SuperCharacter
import Canon.Lemmas.TensorCat.WittGroup.SuperHalfDim

/-!
# The Witt space over super vector spaces has infinitely many components

For every odd prime `p` there is a braided fusion category of dimension `2 * p` with Müger centre
`sVec`.  Half the dimension is an invariant of the class in the super Witt group modulo squares of
quotients of totally positive numbers, and different primes are different there.

* `HigherFusion.SVectNondegenerate.exists_FPdimCat_eq`: the categories.
* `HigherFusion.SVectNondegenerate.prime_eq_of_superClass_eq`: their classes are different.
* `HigherFusion.infinite_π₀_witt`: the Witt space has infinitely many components.
-/

universe u

open CategoryTheory Simplicial TensorCat SuperBraidedFusionCat

namespace HigherFusion

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

namespace SVectNondegenerate

open VecG in
/-- For an odd prime `p` there is a braided fusion category of dimension `2 * p` with Müger centre
`sVec`. -/
theorem exists_FPdimCat_eq {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    ∃ A : SVectNondegenerate k, FPdimCat k A.carrier = 2 * p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p : k) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p (hζ.isUnit_unit hp.ne_zero)
  have h2 : IsUnit (2 : ZMod p) := IsUnit.mk0 _ fun h =>
    hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 h))
  let ψ := AddChar.zmodChar p (hζ.isUnit_unit hp.ne_zero).pow_eq_one
  let e : (SuperVec k).1 ⥤ VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle
      (sVecCharCocycle ψ)) := pushforward (sVecToSVecChar ψ).toCocycleHom
  have : e.Braided := pushforward_braided _
  have : e.Additive := pushforward_additive _
  have : e.Linear k := pushforward_linear _
  have : e.Full := pushforward_sVecToSVecChar_full ψ
  have : e.Faithful := pushforward_faithful _
  obtain ⟨A, hA⟩ := exists_isBraidedEquivalent (e := e) (essImage_sVecToSVecChar ψ hψ h2)
  refine ⟨A, ?_⟩
  rw [FPdimCat_eq_of_isTensorEquivalent k hA.isTensorEquivalent, VecG.FPdimCat_eq]
  simp

variable {k}

/-- If half the dimensions of two categories with the same class are primes, they are the same
prime. -/
theorem prime_eq_of_superClass_eq {A B : SVectNondegenerate k} (h : A.superClass = B.superClass)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hA : FPdimCat k A.carrier = 2 * p)
    (hB : FPdimCat k B.carrier = 2 * q) : p = q := by
  have h₀ := mk_halfDimUnit_eq_of_isSuperWittEquivalent k _ _ (superClass_eq_iff.1 h)
  rw [QuotientGroup.eq, mem_totallyPositiveSquareUnits] at h₀
  obtain ⟨a, b, ha, hb, e⟩ := h₀
  by_contra hpq
  refine MinpolyRoots.prime_mul_sq_ne_prime_mul_sq hq hp (Ne.symm hpq) ha hb ?_
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [← e, Units.val_mul, Units.val_inv_eq_inv_val, halfDimUnit, halfDimUnit, Units.val_mk0,
    Units.val_mk0, hA, hB]
  field_simp

end SVectNondegenerate

/-- The super Witt group is infinite. -/
theorem infinite_superClass : Infinite (SuperClass k) := by
  have : Infinite ↥({p | p.Prime} \ {2} : Set ℕ) :=
    (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).to_subtype
  choose A hA using fun p : ↥({p | p.Prime} \ {2} : Set ℕ) =>
    SVectNondegenerate.exists_FPdimCat_eq k p.2.1 p.2.2
  exact Infinite.of_injective (fun p => (A p).superClass) fun p q h =>
    Subtype.ext (SVectNondegenerate.prime_eq_of_superClass_eq h p.2.1 q.2.1 (hA p) (hA q))

/-- **The Witt space over super vector spaces has infinitely many components.** -/
theorem infinite_π₀_witt : Infinite (SSet.π₀ (witt k).X) :=
  have := infinite_superClass k
  Infinite.of_surjective _ superClassOfComponent_surjective

end HigherFusion

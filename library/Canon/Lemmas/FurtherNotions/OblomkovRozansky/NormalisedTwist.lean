/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Adjoints
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CrossingCharacters
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.TorusCharacter
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.UnitStabiliser

/-!
# Twists that fix the straight strands

A twist by a character, with any parity, that fixes the straight strands is the twist by a character
of one copy of `B` and its inverse on the other copy.  If the crossings are twisted in this way,
each by a character of its own, then one character serves for all of them.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_balancedTwist_of_unit`
* `FurtherNotions.OblomkovRozansky.exists_common_balancedTwist`
-/

noncomputable section

open CategoryTheory MatrixFactorization
open EquivariantFactorization OblomkovRozansky FurtherTheory FurtherNotions.KnorrerMatrix

namespace FurtherNotions.OblomkovRozansky

section TwistShift

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {m ℓ : ℕ} {S : BorelSpace G R₀ m ℓ}
  {F : S.Point → ℂ} {χ ψ ξ : EquivGroup G m ℓ →* ℂˣ}

/-- Two shifts of the parity in succession. -/
theorem shiftParity_shiftParity (p q : ℕ) (X : MixedFactorization S F) :
    (shiftParity p).obj ((shiftParity q).obj X) = (shiftParity (p + q)).obj X := by
  simp only [shiftParity, smul_smul, pow_add]

/-- Two twists and shifts of the parity in succession. -/
theorem nonempty_twistShift (hχ) (hψ) (hξ) (h : χ * ψ = ξ) (p q : ℕ)
    (X : LargeHomotopyCategory S F (split := false)) :
    Nonempty ((characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p).obj
        ((characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy q).obj X) ≅
      (characterTwistHomotopy ξ hξ ⋙ shiftParityHomotopy (p + q)).obj X) := by
  subst h
  exact ⟨(CategoryTheory.Quotient.functor _).mapIso (eqToIso ((shiftParity_shiftParity p q _).trans
    (congrArg (shiftParity (p + q)).obj (characterTwist_characterTwist X.as hχ hψ))))⟩

end TwistShift

variable {n : ℕ}

/-- **A twist that fixes the straight strands**, with any parity, is the twist by a character of one
copy of `B` and its inverse on the other copy. -/
theorem exists_balancedTwist_of_unit {χ : EquivGroup Unit n 2 →* ℂˣ}
    (hχ : (fun g => (χ g : ℂ)) ∈ equivGroupRing unitFunctions n 2)
    {ψ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} (hψ : (fun g => (ψ g : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2)
    (h : ∀ g, ψ g = χ (1, g.2)) {p : ℕ} {q r : ℤ}
    (t : (characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy p).obj ((homotopyClass n).obj
        ((unitMatrixFactorization n).twist (scalingCharacter _ n 2 q r))) ≅
      (homotopyClass n).obj ((unitMatrixFactorization n).twist (scalingCharacter _ n 2 q r))) :
    ∃ a : Fin n → ℤ, ∀ X : ConvolutionCategory n,
      Nonempty ((characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy p).obj X ≅
        (twistHomotopyFunctor (balancedCharacter _ a 0 1)).obj X) := by
  let U := unitMatrixFactorization n
  have t' := twistIso (-q) (-r) t
  have hU : (U.twist (scalingCharacter _ n 2 q r)).twist (scalingCharacter _ n 2 (-q) (-r)) =
      U.twist (scalingCharacter _ n 2 0 0) := by
    rw [twist_twist, neg_add_cancel, neg_add_cancel]
  have hV : ((shiftParity p).obj ((characterTwist ψ hψ).obj
      (U.twist (scalingCharacter _ n 2 q r)))).twist (scalingCharacter _ n 2 (-q) (-r)) =
        (shiftParity p).obj ((characterTwist ψ hψ).obj (U.twist (scalingCharacter _ n 2 0 0))) := by
    rw [← hU]
    exact congrArg (shiftParity p).obj (twist_comm _ (twistCharacter ψ hψ) _)
  rw [hU] at t'
  have t'' := eqToIso (congrArg (homotopyClass n).obj hV.symm) ≪≫ t'
  let z := (homotopyClass n).mapIso (twistZero U).iso
  obtain ⟨hp, h₁⟩ := even_and_eq_one_of_unit_iso (hψ := hψ)
    ((characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy p).mapIso z ≪≫ t'' ≪≫ z.symm)
  obtain ⟨a, ha⟩ := exists_balancedCharacter hχ fun c t => (h _).symm.trans (h₁ c t)
  refine ⟨a, fun X => ?_⟩
  let c : ConstantIso ((shiftParity p).obj ((characterTwist ψ hψ).obj X.as))
      (X.as.twist (balancedCharacter _ a 0 1)) :=
    { toEquiv := LinearEquiv.refl ℂ X.as.carrier
      isConstant :=
        { map_rep := fun g v => congrArg (fun c : ℂˣ => (c : ℂ) • X.as.rep g v)
            ((h g).trans ((ha _).trans ((balancedCharacter_char a 0 1 _).trans
              (balancedCharacter_char a 0 1 g).symm)))
          map_sign := fun v => by
            show (-1 : ℂ) ^ p • X.as.sign v = X.as.sign v
            rw [hp.neg_one_pow, one_smul]
          map_total := fun v T z => congrFun (congrFun ((total_twistShift X.as _).trans
            (twist_total _ _).symm) T) z } }
  exact ⟨(homotopyClass n).mapIso c.iso⟩

/-- The crossings of two strands on the reduced space: `C_+` at `true`, and `C_-` at `false`. -/
def reducedLetter (s : Bool) : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z :=
  if s then reducedCrossing else (characterTwist ((copyEntry _ 0 0)⁻¹ * copyEntry _ 1 1)
    (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj reducedCrossing

/-- Some integers have given differences. -/
theorem exists_differences (d : Fin (n - 1) → ℤ) :
    ∃ a : Fin n → ℤ, ∀ i, a (rightStrand i) - a (leftStrand i) = d i := by
  refine ⟨fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => (j : ℕ) < k), d j, fun i => ?_⟩
  have h : Finset.univ.filter (fun j : Fin (n - 1) => (j : ℕ) < rightStrand i) =
      insert i (Finset.univ.filter fun j : Fin (n - 1) => (j : ℕ) < leftStrand i) := by
    ext j
    simp [leftStrand, rightStrand, Fin.ext_iff]
    omega
  refine (congrArg (· - _) ((congrArg (fun s => ∑ j ∈ s, d j) h).trans
    (Finset.sum_insert (by simp [leftStrand])))).trans (add_sub_cancel_right _ _)

theorem balancedCharacter_add {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {ℓ : ℕ}
    (a b : Fin n → ℤ) (k l : Fin ℓ) (g : EquivGroup G n ℓ) :
    (balancedCharacter R₀ (a + b) k l).char g =
      (balancedCharacter R₀ a k l).char g * (balancedCharacter R₀ b k l).char g := by
  simp only [balancedCharacter_char, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- **One character for all crossings.**  Let `V i s` be the value of the inclusion functor of the
strands `i` and `i + 1` on a crossing of two strands, twisted by `⟨b i, -b i⟩`.  Then the crossings
formed with these values are the crossings `strandCrossing`, twisted by `⟨a, -a⟩` for one character
`a` of `B`. -/
theorem exists_common_balancedTwist {V : Fin (n - 1) → Bool → ConvolutionCategory n}
    {b : Fin (n - 1) → Fin n → ℤ}
    (h : ∀ i s, Nonempty (V i s ≅ (twistHomotopyFunctor (balancedCharacter _ (b i) 0 1)).obj
      ((knorrerFunctor n).obj ((inclusionFunctor (strands_le i)).obj
        ((Quotient.functor _).obj (reducedLetter s)))))) :
    ∃ a : Fin n → ℤ, ∀ i s, Nonempty ((homotopyClass n).obj
        ((degreeShift (n * (n - 1) + 1) 1).obj (V i s).as) ≅
      (homotopyClass n).obj ((strandCrossing i s).twist (balancedCharacter _ a 0 1))) := by
  obtain ⟨a, ha⟩ := exists_differences fun i => b i (rightStrand i) - b i (leftStrand i)
  refine ⟨a, fun i s => ?_⟩
  obtain ⟨e⟩ := h i s
  have f := twistIso (-(n * (n - 1) + 1 : ℤ)) (-1) e
  let c := b i - a
  have hc : c (leftStrand i) = c (rightStrand i) := by
    have h := ha i
    simp only [c, Pi.sub_apply]
    omega
  obtain ⟨t⟩ := nonempty_twist_strandCrossing i s hc (balancedCharacter _ c 0 1).regular
    (balancedCharacter_char c 0 1)
  let X := ((knorrerFunctor n).obj ((inclusionFunctor (strands_le i)).obj
    ((Quotient.functor _).obj (reducedLetter s)))).as
  have h₁ : strandCrossing i s = X.twist (scalingCharacter _ n 2 (-(n * (n - 1) + 1)) (-1)) :=
    degreeShift_obj _ _ _
  have h₂ : (X.twist (balancedCharacter _ (b i) 0 1)).twist
      (scalingCharacter _ n 2 (-(n * (n - 1) + 1)) (-1)) =
        ((strandCrossing i s).twist (balancedCharacter _ c 0 1)).twist
          (balancedCharacter _ a 0 1) := by
    rw [twist_comm, ← h₁]
    exact (twist_twist_of_mul _ fun g => by
      rw [← balancedCharacter_add, add_sub_cancel]).symm
  rw [degreeShift_obj]
  exact ⟨f ≪≫ eqToIso (congrArg (homotopyClass n).obj h₂) ≪≫
    (twistHomotopyFunctor (balancedCharacter _ a 0 1)).mapIso t⟩

end FurtherNotions.OblomkovRozansky

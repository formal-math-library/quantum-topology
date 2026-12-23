/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandTwists
import Canon.Lemmas.OblomkovRozansky.HyperTensorIso
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BraidWeights
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.DualBundle
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.HyperScaling
import Canon.Lemmas.StatementNotions.OblomkovRozansky.LineBundleCohomology

/-!
# The homology of two straight strands

The closure of two straight strands is the Koszul complex of the commutator of `X` and `Y`.  Its
terms, and those of its products with the exterior powers of the dual tautological bundle, are line
bundles of degrees from `-2` to `0` on the fibres of the free flag Hilbert scheme over the plane of
the diagonal entries.  Only the degrees `0` and `-2` have cohomology, in even parity, so the
dimensions add up.

## Main definitions

* `FurtherNotions.OblomkovRozansky.characterLine`: the functions with the action of a character.
* `FurtherNotions.OblomkovRozansky.HasPlaneHomology`: the dimensions of the polynomials in two
  variables.

## Main results

* `FurtherNotions.OblomkovRozansky.isShortExact_koszulComplex`: a Koszul complex and its two terms.
* `FurtherNotions.OblomkovRozansky.finrank_unlink`, `FurtherNotions.OblomkovRozansky.subsingleton_unlink`:
  the homology of two straight strands.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky OblomkovRozansky.PeriodicComplex
open FurtherTheory.TwoStrands FurtherTheory.CrossingTwist
open OblomkovRozansky.FreeTriple (functions vecEntry)
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

/-! ### Koszul complexes and lines -/

section Lines

variable {n : ℕ} {χ χ₀ χ₁ : EquivGroup Unit n 1 →* ℂˣ}

/-- The functions with the action multiplied by a character, of the parity `δ`. -/
def characterLine (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing unitFunctions n 1) (δ : ZMod 2) :
    PeriodicComplex n where
  carrier := functions n
  rep :=
    { toFun := fun h => (χ h : ℂ) • functionRep n h
      map_one' := by simp
      map_mul' := fun g h => by simp [smul_smul, mul_comm] }
  rational f := smul_mem_regularMaps hχ (isRationalRep_functionRep f)
  rep_smul h f x := by
    show (χ h : ℂ) • functionRep n h (f * x) = functionRep n h f * ((χ h : ℂ) • functionRep n h x)
    rw [functionRep_mul, mul_smul_comm]
  sign :=
    { toFun := fun m => (-1 : ℂ) ^ δ.val • m
      map_add' := smul_add _
      map_smul' := fun f m => smul_comm _ f m }
  sign_sign m := by
    show (-1 : ℂ) ^ δ.val • (-1 : ℂ) ^ δ.val • m = m
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  sign_rep h m := (map_smul ((χ h : ℂ) • functionRep n h) _ m).symm
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

variable (f : functions n) (h₀ : (fun h => (χ₀ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
  (h₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
  (hf : ∀ h p, (χ₁ h : ℂ) * f.1 (h • p) = (h.2.2.2 : ℂ) * (χ₀ h : ℂ) * f.1 p)

/-- The even part of a Koszul complex. -/
def evenLine : characterLine h₀ 0 ⟶ koszulComplex f h₀ h₁ hf where
  linear := LinearMap.inl (functions n) (functions n) (functions n)
  map_rep h _ := Prod.ext rfl (map_zero ((χ₁ h : ℂ) • functionRep n h)).symm
  map_sign m := Prod.ext (one_smul ℂ (m : functions n)) neg_zero.symm
  map_differential _ := Prod.ext (mul_zero f).symm rfl

/-- The odd part of a Koszul complex. -/
def oddLine : koszulComplex f h₀ h₁ hf ⟶ characterLine h₁ 1 where
  linear := LinearMap.snd (functions n) (functions n) (functions n)
  map_rep _ _ := rfl
  map_sign m := by
    show -m.2 = (-1 : ℂ) ^ 1 • m.2
    rw [pow_one, neg_one_smul]
  map_differential _ := rfl

theorem isShortExact_koszulComplex :
    IsShortExact (evenLine f h₀ h₁ hf) (oddLine f h₀ h₁ hf) where
  injective _ _ e := congrArg Prod.fst e
  exact y := ⟨fun h => ⟨y.1, Prod.ext rfl h.symm⟩, fun ⟨_, e⟩ => e ▸ rfl⟩
  surjective y := ⟨(0, y), rfl⟩

end Lines

/-! ### Lines on two strands -/

theorem weightCharacter_eq (a b k : ℤ) (h : EquivGroup Unit 2 1) : weightCharacter a b k h =
    h.2.2.1 ^ a * h.2.2.2 ^ b * (diagonalFactor 1 h / diagonalFactor 0 h) ^ k := by
  rw [diagonalFactor_apply, diagonalFactor_apply, mul_div_mul_left_eq_div, div_eq_mul_inv]
  exact weightCharacter_apply a b k h

/-- The translates of a power of the last coordinate of the vector. -/
theorem functionRep_vecEntry_pow_mul (k : ℕ) (h : EquivGroup Unit 2 1) (g : functions 2) :
    functionRep 2 h (vecEntry 1 ^ k * g) =
      ((diagonalFactor 1 h ^ (-k : ℤ) : ℂˣ) : ℂ) • (vecEntry 1 ^ k * functionRep 2 h g) :=
  Subtype.ext (funext fun p => by
    have hv : (h⁻¹ • p).v 1 = ((diagonalFactor 1 h)⁻¹ : ℂˣ) * p.v 1 := by
      rw [v_smul_last, diagonalFactor_apply]
      congr 2
      simp [mul_comm]
    show (h⁻¹ • p).v 1 ^ k * g.1 (h⁻¹ • p) = _ * (p.v 1 ^ k * g.1 (h⁻¹ • p))
    rw [hv, mul_pow, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, mul_assoc])

/-- The multiplication with a power of the last coordinate of the vector. -/
def vecMul (k : ℕ) : functions 2 →ₗ[functions 2] functions 2 :=
  LinearMap.mulLeft _ (vecEntry 1 ^ k)

/-- The line bundle of a degree that is not positive, as functions with another character. -/
def lineBundleMap (k : ℕ) : StatementNotions.FreeHilbertTwo.lineBundle (-k) ⟶
    characterLine (weightCharacter_mem 0 0 k) 0 where
  linear := vecMul k
  map_rep h := fun (m : functions 2) => by
    show (vecEntry 1 ^ k : functions 2) *
      ((diagonalFactor 0 h : ℂ) ^ (-k : ℤ) • functionRep 2 h m) =
        (weightCharacter 0 0 k h : ℂ) • functionRep 2 h (vecEntry 1 ^ k * m)
    rw [functionRep_vecEntry_pow_mul, smul_smul, weightCharacter_eq, mul_smul_comm,
      ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
    congr 2
    rw [zpow_zero, zpow_zero, one_mul, one_mul, div_zpow, zpow_neg, zpow_neg, div_eq_mul_inv,
      mul_comm, inv_mul_cancel_left]
  map_sign _ := (one_smul ℂ (_ : functions 2)).symm
  map_differential _ := mul_zero (_ : functions 2)

theorem evalAt_vecEntry_pow {p : FreeTriple 2} (hp : p ∈ stableLocus 2) (k : ℕ) :
    FreeTriple.evalAt p (vecEntry 1 ^ k) ≠ 0 := by
  rw [map_pow]
  exact pow_ne_zero k (v_last_ne_zero hp)

theorem stableQuasiIsos_lineBundleMap (k : ℕ) : stableQuasiIsos 2 (lineBundleMap k) :=
  stableQuasiIsos_of_function (lineBundleMap k) (fun _ hp => evalAt_vecEntry_pow hp k)
    (LinearMap.id : functions 2 →ₗ[functions 2] functions 2) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl

theorem isScaling_characterLine (a b k : ℤ) (δ : ZMod 2) :
    IsScaling (P := characterLine (weightCharacter_mem 0 0 k) 0)
      (Q := characterLine (weightCharacter_mem a b k) δ)
      (LinearEquiv.refl (functions 2) (functions 2)) (-a) (-b) δ where
  differential _ := rfl
  sign := fun (x : functions 2) => by
    show (1 : ℂ) • x = (-1 : ℂ) ^ δ.val • (-1 : ℂ) ^ δ.val • x
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  rep h := fun (x : functions 2) => by
    show (weightCharacter 0 0 k h : ℂ) • functionRep 2 h x =
      ((h.2.2.1 : ℂ) ^ (-a) * (h.2.2.2 : ℂ) ^ (-b)) •
        (weightCharacter a b k h : ℂ) • functionRep 2 h x
    rw [smul_smul, weightCharacter_eq, weightCharacter_eq, ← Units.val_zpow_eq_zpow_val,
      ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← Units.val_mul]
    congr 2
    rw [zpow_zero, zpow_zero, one_mul, one_mul, ← mul_assoc, mul_mul_mul_comm, ← zpow_add,
      ← zpow_add, neg_add_cancel, neg_add_cancel, zpow_zero, zpow_zero, one_mul, one_mul]

/-- The hypercohomology of the functions with another character. -/
theorem nonempty_characterLine (a b : ℤ) (k : ℕ) (δ : ZMod 2) (q t : ℤ) (ε : ZMod 2) :
    Nonempty ((characterLine (weightCharacter_mem a b k) δ).Hypercohomology q t ε ≃ₗ[ℂ]
      (StatementNotions.FreeHilbertTwo.lineBundle (-k)).Hypercohomology (q + a) (t + b) (ε + δ)) := by
  obtain ⟨e⟩ := (isScaling_characterLine a b k δ).nonempty_hypercohomology_equiv (q + a) (t + b)
    (ε + δ)
  have hδ : δ + δ = 0 := CharTwo.add_self_eq_zero δ
  rw [add_neg_cancel_right, add_neg_cancel_right, add_assoc, hδ, add_zero] at e
  exact ⟨((LinearEquiv.ofBijective _ (bijective_hypercohomologyMap (stableQuasiIsos_lineBundleMap k)
    _ _ _)).trans e).symm⟩

/-! ### Dimensions -/

/-- The number of monomials of degree `d` in two variables, for `q = 2 - 2 d`, `t = 0` and even
parity. -/
def planeDim (q t : ℤ) (ε : ZMod 2) : ℕ :=
  if ε = 0 ∧ t = 0 ∧ Even q ∧ q ≤ 2 then ((2 - q) / 2).toNat + 1 else 0

theorem finite_and_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (_ : Subsingleton V) : Module.Finite ℂ V ∧ Module.finrank ℂ V = 0 :=
  ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

theorem finite_of_finrank_eq_succ {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (h : Module.finrank ℂ V = d + 1) : Module.Finite ℂ V :=
  Module.finite_of_finrank_pos (h ▸ d.succ_pos)

/-- The hypercohomology of `P` is finite-dimensional, with `r` times the dimensions of the
polynomials in two variables. -/
structure HasPlaneHomology (P : PeriodicComplex 2) (r : ℕ) : Prop where
  finite (q t : ℤ) (ε : ZMod 2) : Module.Finite ℂ (P.Hypercohomology q t ε)
  finrank (q t : ℤ) (ε : ZMod 2) : Module.finrank ℂ (P.Hypercohomology q t ε) = r * planeDim q t ε

namespace HasPlaneHomology

variable {P Q R : PeriodicComplex 2} {r r' : ℕ}

theorem of_equiv (h : HasPlaneHomology Q r)
    (e : ∀ q t ε, Nonempty (P.Hypercohomology q t ε ≃ₗ[ℂ] Q.Hypercohomology q t ε)) :
    HasPlaneHomology P r where
  finite q t ε := by
    have := h.finite q t ε
    exact Module.Finite.equiv (e q t ε).some.symm
  finrank q t ε := (e q t ε).some.finrank_eq.trans (h.finrank q t ε)

theorem subsingleton (h : HasPlaneHomology P r) (q t : ℤ) :
    Subsingleton (P.Hypercohomology q t 1) := by
  have := h.finite q t 1
  refine Module.finrank_zero_iff.1 ((h.finrank q t 1).trans ?_)
  rw [planeDim, if_neg fun h => one_ne_zero h.1, mul_zero]

theorem of_isShortExact {i : P ⟶ Q} {p : Q ⟶ R} (hip : IsShortExact i p)
    (hP : HasPlaneHomology P r) (hR : HasPlaneHomology R r') : HasPlaneHomology Q (r + r') := by
  have e := fun q t ε => hip.nonempty_hypercohomology_equiv q t ε hP.subsingleton hR.subsingleton
  refine ⟨fun q t ε => ?_, fun q t ε => ?_⟩
  all_goals
    have := hP.finite q t ε
    have := hR.finite q t ε
  · exact Module.Finite.equiv (e q t ε).some.symm
  · rw [(e q t ε).some.finrank_eq, Module.finrank_prod, hP.finrank, hR.finrank, add_mul]

theorem of_subsingleton (h : ∀ q t ε, Subsingleton (P.Hypercohomology q t ε)) :
    HasPlaneHomology P 0 where
  finite q t ε := (finite_and_finrank_eq_zero (h q t ε)).1
  finrank q t ε := (finite_and_finrank_eq_zero (h q t ε)).2.trans (zero_mul _).symm

theorem of_finrank (h : ∀ d : ℕ, Module.finrank ℂ (P.Hypercohomology (2 - 2 * d) 0 0) = d + 1)
    (h' : ∀ q t ε, ¬(ε = 0 ∧ t = 0 ∧ ∃ d : ℕ, q = 2 - 2 * (d : ℤ)) →
      Subsingleton (P.Hypercohomology q t ε)) : HasPlaneHomology P 1 := by
  have key : ∀ q t ε, Module.Finite ℂ (P.Hypercohomology q t ε) ∧
      Module.finrank ℂ (P.Hypercohomology q t ε) = planeDim q t ε := fun q t ε => by
    by_cases hd : ε = 0 ∧ t = 0 ∧ ∃ d : ℕ, q = 2 - 2 * (d : ℤ)
    · obtain ⟨rfl, rfl, d, rfl⟩ := hd
      refine ⟨finite_of_finrank_eq_succ (h d), (h d).trans ?_⟩
      rw [planeDim, if_pos ⟨rfl, rfl, by grind, by omega⟩]
      omega
    · refine ⟨(finite_and_finrank_eq_zero (h' q t ε hd)).1,
        (finite_and_finrank_eq_zero (h' q t ε hd)).2.trans (if_neg ?_).symm⟩
      rintro ⟨h1, h2, ⟨c, rfl⟩, h3⟩
      exact hd ⟨h1, h2, (1 - c).toNat, by omega⟩
  exact ⟨fun q t ε => (key q t ε).1, fun q t ε => (key q t ε).2.trans (one_mul _).symm⟩

end HasPlaneHomology

theorem finrank_congr (P : PeriodicComplex 2) {q q' t t' : ℤ} {ε ε' : ZMod 2} (hq : q = q')
    (ht : t = t') (hε : ε = ε') : Module.finrank ℂ (P.Hypercohomology q t ε) =
      Module.finrank ℂ (P.Hypercohomology q' t' ε') := by
  rw [hq, ht, hε]

/-- The functions have sections. -/
theorem hasPlaneHomology_sections :
    HasPlaneHomology (characterLine (weightCharacter_mem (-2) 0 (0 : ℕ)) 0) 1 := by
  refine .of_finrank (fun d => ?_) fun q t ε h => ?_
  · exact (nonempty_characterLine (-2) 0 0 0 _ _ _).some.finrank_eq.trans
      ((finrank_congr _ (by simp; ring) (by simp) (add_zero 0)).trans
        (StatementNotions.FreeHilbertTwo.finrank_sections (k := 0) d le_rfl (by simp)))
  · have := StatementNotions.FreeHilbertTwo.subsingleton_of_degree (m := -(0 : ℕ)) (q := q + -2)
      (t := t + 0) (ε := ε + 0) (by
        rintro ⟨k, d, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
        · exact h ⟨by simpa using h2, by omega, d, by omega⟩
        · omega)
    exact (nonempty_characterLine (-2) 0 0 0 q t ε).some.toEquiv.subsingleton

/-- The line bundle of degree `-1` has no cohomology. -/
theorem hasPlaneHomology_none (a b : ℤ) (δ : ZMod 2) :
    HasPlaneHomology (characterLine (weightCharacter_mem a b (1 : ℕ)) δ) 0 :=
  .of_subsingleton fun q t ε => by
    have := StatementNotions.FreeHilbertTwo.subsingleton_of_degree (m := -(1 : ℕ)) (q := q + a)
      (t := t + b) (ε := ε + δ) (by
        rintro ⟨k, d, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ <;> omega)
    exact (nonempty_characterLine a b 1 δ q t ε).some.toEquiv.subsingleton

/-- The line bundle of degree `-2` has first cohomology. -/
theorem hasPlaneHomology_first :
    HasPlaneHomology (characterLine (weightCharacter_mem (-2) (-1) (2 : ℕ)) 1) 1 := by
  refine .of_finrank (fun d => ?_) fun q t ε h => ?_
  · exact (nonempty_characterLine (-2) (-1) 2 1 _ _ _).some.finrank_eq.trans
      ((finrank_congr _ (by simp; ring) (by simp) (zero_add 1)).trans
        (StatementNotions.FreeHilbertTwo.finrank_first (k := -1) d (by simp) (by simp)))
  · have := StatementNotions.FreeHilbertTwo.subsingleton_of_degree (m := -(2 : ℕ)) (q := q + -2)
      (t := t + -1) (ε := ε + 1) (by
        rintro ⟨k, d, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
        · omega
        · exact h ⟨by simpa using h2, by omega, d, by omega⟩)
    exact (nonempty_characterLine (-2) (-1) 2 1 q t ε).some.toEquiv.subsingleton

/-! ### The unlink -/

theorem commutatorEntry_smul (k : ℤ) (h : EquivGroup Unit 2 1) (p : FreeTriple 2) :
    (weightCharacter (-2) (-1) (k + 1) h : ℂ) * commutatorEntry.1 (h • p) =
      (h.2.2.2 : ℂ) * (weightCharacter (-2) 0 k h : ℂ) * commutatorEntry.1 p := by
  have e : commutatorEntry.1 (h • p) * ((weightCharacter (-2) (-1) 1 h : ℂ) * 1) = (h.2.2.2 : ℂ) *
      ((weightCharacter (-2) 0 0 h : ℂ) * (commutatorEntry.1 (h⁻¹ • h • p) * 1)) :=
    congrArg (fun m : functions 2 × functions 2 => m.1.1 (h • p))
      (commutatorComplex.differential_rep h ((0 : functions 2), (1 : functions 2)))
  rw [inv_smul_smul] at e
  have h1 : weightCharacter (-2) (-1) (k + 1) h =
      weightCharacter (-2) (-1) 1 h * (diagonalFactor 1 h / diagonalFactor 0 h) ^ k := by
    rw [weightCharacter_eq, weightCharacter_eq, add_comm k, zpow_add, ← mul_assoc]
  have h2 : weightCharacter (-2) 0 k h =
      weightCharacter (-2) 0 0 h * (diagonalFactor 1 h / diagonalFactor 0 h) ^ k := by
    rw [weightCharacter_eq, weightCharacter_eq, zpow_zero (_ / _), mul_one]
  rw [h1, h2, Units.val_mul, Units.val_mul]
  linear_combination (((diagonalFactor 1 h / diagonalFactor 0 h) ^ k : ℂˣ) : ℂ) * e

/-- The Koszul complex of the commutator of `X` and `Y`, twisted by the character
`(b₂₂ / b₁₁) ^ k`. -/
def commutatorTwist (k : ℕ) : PeriodicComplex 2 :=
  koszulComplex commutatorEntry (weightCharacter_mem (-2) 0 k)
    (weightCharacter_mem (-2) (-1) (k + 1 : ℕ)) (commutatorEntry_smul k)

theorem hasPlaneHomology_commutatorTwist_zero : HasPlaneHomology (commutatorTwist 0) 1 :=
  .of_isShortExact (isShortExact_koszulComplex _ _ _ _) hasPlaneHomology_sections
    (hasPlaneHomology_none _ _ _)

theorem hasPlaneHomology_commutatorTwist_one : HasPlaneHomology (commutatorTwist 1) 1 :=
  .of_isShortExact (isShortExact_koszulComplex _ _ _ _) (hasPlaneHomology_none _ _ _)
    hasPlaneHomology_first

theorem weightCharacter_smul_vecEntry (a b k k' : ℤ) (j : ℕ) (h : EquivGroup Unit 2 1)
    (g : functions 2) :
    (weightCharacter a b k' h : ℂ) • functionRep 2 h (vecEntry 1 ^ j * g) =
      (((diagonalFactor 1 h / diagonalFactor 0 h) ^ (k' - k) * diagonalFactor 1 h ^ (-j : ℤ) : ℂˣ) :
        ℂ) • (vecEntry 1 ^ j * (weightCharacter a b k h : ℂ) • functionRep 2 h g) := by
  rw [functionRep_vecEntry_pow_mul, mul_smul_comm, smul_smul, smul_smul, ← Units.val_mul,
    ← Units.val_mul, weightCharacter_eq, weightCharacter_eq, zpow_sub]
  congr 2
  rw [mul_comm _ ((_ / _) ^ k), mul_mul_mul_comm, inv_mul_cancel_right, mul_comm _ ((_ / _) ^ k'),
    mul_assoc, mul_comm (diagonalFactor 1 h ^ _)]

section Product

variable {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ (EquivGroup Unit 2 1) U)
  (hρ : IsRationalRep unitFunctions ρ)

/-- The product with a line is another twist. -/
theorem nonempty_commutatorTwist_iso (t : U →ₗ[ℂ] ℂ) {u₀ : U} (h₁ : t u₀ = 1)
    (h₀ : ∀ u, t u • u₀ = u) (k k' j : ℕ)
    (ht : ∀ h u, t (ρ h u) = (((diagonalFactor 1 h / diagonalFactor 0 h) ^ (k' - k : ℤ) *
      diagonalFactor 1 h ^ (-j : ℤ) : ℂˣ) : ℂ) * t u) :
    Nonempty ((stableQuasiIsos 2).Q.obj ((commutatorTwist k).tensorRep ρ hρ) ≅
      (stableQuasiIsos 2).Q.obj (commutatorTwist k')) := by
  let M : functions 2 × functions 2 →ₗ[functions 2] functions 2 × functions 2 :=
    LinearMap.prodMap (vecMul j) (vecMul j)
  let s : (commutatorTwist k).carrier →ₗ[functions 2] (commutatorTwist k').carrier := M
  let s' : (commutatorTwist k').carrier →ₗ[functions 2] (commutatorTwist k).carrier :=
    (LinearMap.id : functions 2 × functions 2 →ₗ[functions 2] functions 2 × functions 2)
  exact nonempty_line_iso ρ hρ t h₁ h₀ s _ ht
    (fun h m => Prod.ext (weightCharacter_smul_vecEntry _ _ _ _ j h m.1)
      (by
        have e := weightCharacter_smul_vecEntry (-2) (-1) (k + 1 : ℕ) (k' + 1 : ℕ) j h m.2
        rwa [Nat.cast_succ, Nat.cast_succ, add_sub_add_right_eq_sub] at e))
    (fun m => Prod.ext rfl (mul_neg (vecEntry 1 ^ j) m.2))
    (fun m => Prod.ext (mul_left_comm (vecEntry 1 ^ j) commutatorEntry m.2) (mul_zero _))
    (fun _ hp => evalAt_vecEntry_pow hp j) s' (fun _ => rfl) (fun _ => rfl) fun _ => rfl

end Product

theorem nonempty_lastLine_iso : Nonempty ((stableQuasiIsos 2).Q.obj ((commutatorTwist 0).tensorRep
    (characterRep (diagonalFactor 1)⁻¹) (isRationalRep_characterRep (inv_diagonalFactor_mem 1))) ≅
      (stableQuasiIsos 2).Q.obj (commutatorTwist 0)) :=
  nonempty_commutatorTwist_iso _ _ LinearMap.id (u₀ := 1) rfl (fun u => mul_one u) 0 0 1
    fun h u => by
      simp [characterRep]

theorem nonempty_firstLine_iso : Nonempty ((stableQuasiIsos 2).Q.obj ((commutatorTwist 0).tensorRep
    (characterRep (diagonalFactor 0)⁻¹) (isRationalRep_characterRep (inv_diagonalFactor_mem 0))) ≅
      (stableQuasiIsos 2).Q.obj (commutatorTwist 1)) :=
  nonempty_commutatorTwist_iso _ _ LinearMap.id (u₀ := 1) rfl (fun u => mul_one u) 0 1 1
    fun h u => by
      show (((diagonalFactor 0 h)⁻¹ : ℂˣ) : ℂ) * u = _ * u
      congr 2
      simp [div_eq_mul_inv]

theorem nonempty_trivial_iso : Nonempty ((stableQuasiIsos 2).Q.obj
    ((commutatorTwist 0).tensorExteriorDual 0) ≅ (stableQuasiIsos 2).Q.obj (commutatorTwist 0)) :=
  nonempty_commutatorTwist_iso _ _ (exteriorPower.zeroEquiv ℂ _).toLinearMap
    (u₀ := (exteriorPower.zeroEquiv ℂ _).symm 1) (LinearEquiv.apply_symm_apply _ _)
    (fun u => (exteriorPower.zeroEquiv ℂ _).injective (by simp)) 0 0 0 fun h u =>
      (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality ((tautologicalRep 2).dual h))
        u).trans (by simp)

theorem nonempty_determinant_iso : Nonempty ((stableQuasiIsos 2).Q.obj
    ((commutatorTwist 0).tensorExteriorDual 2) ≅ (stableQuasiIsos 2).Q.obj (commutatorTwist 1)) :=
  nonempty_commutatorTwist_iso _ _ (topValue 2) topValue_volumeForm topValue_smul_volumeForm 0 1 2
    fun h u => by
      have h0 : (FreeTriple.matrixPart h).val 1 0 = 0 :=
        FreeTriple.blockTriangular_matrixPart h (by decide)
      have hm : ∀ l x y : ℂ, l ^ 2 * (x * y) = l * x * (l * y) := fun l x y => by ring
      have hd : (h.2.2.1 : ℂ) ^ 2 * (FreeTriple.matrixPart h).val.det =
          (diagonalFactor 0 h * diagonalFactor 1 h : ℂˣ) := by
        rw [Matrix.det_fin_two, h0, mul_zero, sub_zero]
        exact hm _ _ _
      rw [topValue_exteriorDualRep, hd, ← Units.val_inv_eq_inv_val]
      congr 2
      rw [Nat.cast_one, Nat.cast_zero, sub_zero, zpow_one, zpow_neg, zpow_natCast, sq, mul_inv,
        mul_inv, div_eq_mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

theorem subsingleton_hypercohomology {n : ℕ} (P : PeriodicComplex n) [Subsingleton P.carrier]
    (q t : ℤ) (ε : ZMod 2) : Subsingleton (P.Hypercohomology q t ε) := by
  have h : ∀ J, Subsingleton (P.Local J) := fun J => ⟨fun x y => by
    induction x, y using LocalizedModule.induction_on₂ with
    | h m m' s s' =>
      rw [Subsingleton.elim m 0, Subsingleton.elim m' 0, LocalizedModule.zero_mk,
        LocalizedModule.zero_mk]⟩
  have : Subsingleton (P.hyperCycles q t ε) := ⟨fun x y => Subtype.ext (funext fun J =>
    funext fun T => (h J).elim _ _)⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- The hypercohomology with coefficients in the exterior powers. -/
theorem hasPlaneHomology_tensorExteriorDual (m : ℕ) :
    HasPlaneHomology (commutatorComplex.tensorExteriorDual m) (Nat.choose 2 m) := by
  rcases m with _ | _ | _ | m
  · exact hasPlaneHomology_commutatorTwist_zero.of_equiv
      (nonempty_hypercohomology_iso nonempty_trivial_iso.some)
  · exact .of_isShortExact (isShortExact_dualBundle _)
      (hasPlaneHomology_commutatorTwist_zero.of_equiv
        (nonempty_hypercohomology_iso nonempty_lastLine_iso.some))
      (hasPlaneHomology_commutatorTwist_one.of_equiv
        (nonempty_hypercohomology_iso nonempty_firstLine_iso.some))
  · exact hasPlaneHomology_commutatorTwist_one.of_equiv
      (nonempty_hypercohomology_iso nonempty_determinant_iso.some)
  · have hm : Nat.choose 2 (m + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have : Subsingleton (⋀[ℂ]^(m + 3) (Module.Dual ℂ (Fin 2 → ℂ))) := Module.finrank_zero_iff.1 (by
      rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun, hm])
    have : Subsingleton (commutatorComplex.tensorExteriorDual (m + 3)).carrier :=
      inferInstanceAs (Subsingleton (commutatorComplex.carrier ⊗[ℂ] _))
    exact hm ▸ .of_subsingleton (subsingleton_hypercohomology _)

/-- The vectors of a weight in the homology of two straight strands. -/
theorem nonempty_unlink_equiv (m : ℕ) (ε : ZMod 2) (i j : ℤ) :
    Nonempty (FurtherTheory.unshiftedHypercohomology (1 : Braid.BraidGroup 2) m ε (i, j) ≃ₗ[ℂ]
      (commutatorComplex.tensorExteriorDual m).Hypercohomology (2 - i) (m - j) ε) := by
  obtain ⟨a⟩ := nonempty_weight_equiv (1 : Braid.BraidGroup 2) m ε i j
  obtain ⟨b⟩ := nonempty_wordFactorization_congr (w' := [])
    (exists_braidWord (1 : Braid.BraidGroup 2)).choose_spec
  obtain ⟨u⟩ := nonempty_braidComplex_iso (1 : Braid.BraidGroup 2)
  obtain ⟨v⟩ := nonempty_closureComplex_iso b
  obtain ⟨c⟩ := nonempty_hypercohomology_of_iso (u ≪≫ v ≪≫ nonempty_closure_unit.some) m (2 - i)
    (m - j) ε
  rw [map_one, toAdd_one, add_zero, add_zero,
    show ((2 : ℕ) : ℤ) * ((2 : ℕ) - 1) - i = 2 - i by norm_num] at a
  exact ⟨a.trans c⟩

/-- **The homology of two straight strands.**  In the `m`-th hypercohomology the vectors of weight
`q^(2 d) t^m` have the dimension of the polynomials of degree `d` in two variables, times the
dimension of the `m`-th exterior power of a plane. -/
theorem finrank_unlink (m d : ℕ) : Module.finrank ℂ
    (FurtherTheory.unshiftedHypercohomology (1 : Braid.BraidGroup 2) m 0 (2 * d, m)) =
      Nat.choose 2 m * (d + 1) := by
  rw [(nonempty_unlink_equiv m 0 (2 * d) m).some.finrank_eq,
    (hasPlaneHomology_tensorExteriorDual m).finrank, planeDim,
    if_pos ⟨rfl, sub_self _, by grind, by omega⟩]
  congr 2
  omega

/-- There are no other weights, and no odd part. -/
theorem subsingleton_unlink {m : ℕ} {ε : ZMod 2} {i j : ℤ}
    (h : ¬(ε = 0 ∧ j = m ∧ ∃ d : ℕ, i = 2 * d)) : Subsingleton
      (FurtherTheory.unshiftedHypercohomology (1 : Braid.BraidGroup 2) m ε (i, j)) := by
  have := (hasPlaneHomology_tensorExteriorDual m).finite (2 - i) (m - j) ε
  have : Subsingleton
      ((commutatorComplex.tensorExteriorDual m).Hypercohomology (2 - i) (m - j) ε) :=
    Module.finrank_zero_iff.1 (((hasPlaneHomology_tensorExteriorDual m).finrank _ _ _).trans (by
      rw [planeDim, if_neg, mul_zero]
      rintro ⟨h1, h2, ⟨c, h3⟩, h4⟩
      exact h ⟨h1, by omega, (1 - c).toNat, by omega⟩))
  exact (nonempty_unlink_equiv m ε i j).some.toEquiv.subsingleton

end FurtherNotions.OblomkovRozansky

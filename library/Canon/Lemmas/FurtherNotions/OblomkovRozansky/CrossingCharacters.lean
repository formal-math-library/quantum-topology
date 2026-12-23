/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.LocusCharacters
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandWord

/-!
# The twists of a crossing

On the zeros of the equations of a crossing of the strands `i` and `i + 1` the diagonal entries of
`u = g₁⁻¹ g₂` off these strands and the `2 × 2` minor at them are invertible functions, on which the
group acts by characters.  So the crossing stays the same, up to homotopy, under the twists by these
characters.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_twist_unitMatrixFactorization`: the twists of the unit.
* `FurtherNotions.OblomkovRozansky.nonempty_twist_letterFactorization`: the twists of a crossing.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky FurtherTheory
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- A subgroup that contains the products over the initial segments that do not separate the
neighbours `p < q` contains all products of powers with the same exponent at `p` and `q`. -/
theorem prod_zpow_mem_of_segments {M : Type*} [CommGroup M] {H : Subgroup M} {f : Fin n → M}
    {p q : Fin n} (hpq : p ⋖ q) (h : ∀ I : Finset (Fin n), (∀ k ∉ I, ∀ l ∈ I, l < k) →
      (p ∈ I → q ∈ I) → ∏ k ∈ I, f k ∈ H) {a : Fin n → ℤ} (ha : a p = a q) :
    ∏ k, f k ^ a k ∈ H := by
  have hlt (r : Fin n) (hr : r ≠ q) : ∏ k with k < r, f k ∈ H :=
    h _ (fun k hk l hl => (Finset.mem_filter.1 hl).2.trans_le (by simpa using hk)) fun hp =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne
        (not_lt.1 fun hr' => hpq.2 (Finset.mem_filter.1 hp).2 hr') hr.symm⟩
  have hle (r : Fin n) (hr : r ≠ p) : ∏ k with k ≤ r, f k ∈ H :=
    h _ (fun k hk l hl => (Finset.mem_filter.1 hl).2.trans_lt (by simpa using hk)) fun hp =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 fun hr' =>
        hpq.2 (lt_of_le_of_ne (Finset.mem_filter.1 hp).2 hr.symm) hr'⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ← Finset.mul_prod_erase _ _
    (Finset.mem_erase.2 ⟨hpq.lt.ne', Finset.mem_univ q⟩), ← mul_assoc, ha, ← mul_zpow]
  refine mul_mem (zpow_mem ?_ _) (prod_mem fun k hk => zpow_mem ?_ _)
  · refine (Subgroup.mul_mem_cancel_left _ (hlt p hpq.lt.ne)).1 ?_
    rw [← mul_assoc, ← prod_le_eq_mul, show ∏ k with k ≤ p, f k = ∏ k with k < q, f k from
      Finset.prod_congr (by ext k; simp [hpq.lt_iff_le_left]) fun _ _ => rfl, ← prod_le_eq_mul]
    exact hle q hpq.lt.ne'
  · refine (Subgroup.mul_mem_cancel_left _ (hlt k (Finset.ne_of_mem_erase hk))).1 ?_
    rw [← prod_le_eq_mul]
    exact hle k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))

/-- The diagonal entries of `u` off the two strands of a crossing are invertible on the zeros of its
equations, and so is the minor of the two strands. -/
theorem prod_zpow_diagonalCharacter_mem (i : Fin (n - 1)) {a : Fin n → ℤ}
    (ha : a (leftStrand i) = a (rightStrand i)) :
    ∏ k, diagonalCharacter k ^ a k ∈ locusCharacters (crossingLocus i) :=
  prod_zpow_mem_of_segments (leftStrand_covBy_rightStrand i) (fun _ hI h =>
    prod_diagonalCharacter_mem (Z := crossingLocus i) hI fun _ hz k hk l hl =>
      (forall_crossingRow_eq_zero_iff.1 hz).2.1 k l (hI k hk l hl) fun e => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact hk (h hl)) ha

/-- A twist by `⟨∑ a_k χ_k, -∑ a_k χ_k⟩` is one by a product of the characters of the diagonal
entries of `u`. -/
theorem twist_eq_characterTwist {a : Fin n → ℤ}
    {ξ : TwistCharacter (regularFunctions (Fin n) ℂ) n 2}
    (h : ∀ g, ξ.char g = ∏ k, (copyEntry _ 0 k g * (copyEntry _ 1 k g)⁻¹) ^ a k)
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    ∃ hψ : ∏ k, diagonalCharacter k ^ a k ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2,
      X.twist ξ = (characterTwist ((∏ k, diagonalCharacter k ^ a k).comp (strongProj _ n 2))
        hψ.2.1).obj X :=
  ⟨prod_mem fun k _ => zpow_mem (diagonalCharacter_mem k) _, (characterTwist_eq X _ fun g => by
    simp only [h, diagonalCharacter, MonoidHom.comp_apply, MonoidHom.finsetProd_apply,
      MonoidHom.zpow_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, torusEntry_apply]
    rfl).symm⟩

/-- The unit keeps its class under all twists by `⟨∑ a_k χ_k, -∑ a_k χ_k⟩`. -/
theorem nonempty_twist_unitMatrixFactorization {a : Fin n → ℤ}
    {ξ : TwistCharacter (regularFunctions (Fin n) ℂ) n 2}
    (h : ∀ g, ξ.char g = ∏ k, (copyEntry _ 0 k g * (copyEntry _ 1 k g)⁻¹) ^ a k) :
    Nonempty ((homotopyClass n).obj ((unitMatrixFactorization n).twist ξ) ≅
      (homotopyClass n).obj (unitMatrixFactorization n)) := by
  obtain ⟨hψ, e⟩ := twist_eq_characterTwist h (unitMatrixFactorization n)
  have hX : IsKoszulStabilisation unitRow unitRowWeight (fun s => unitBottomCharacter n s)
      (lowerCount n) (unitMatrixFactorization n) := by
    rw [coe_unitBottomCharacter]
    exact isUnitFactorization_unitMatrixFactorization n
  rw [e]
  exact nonempty_iso_of_unitRow unitBottomCharacter_mem.1 hψ.1
    (prod_mem fun k _ => zpow_mem (diagonalCharacter_mem_unitLocus k) _) hX
      (isKoszulStabilisation_characterTwist hψ hX)

/-- **A crossing keeps its class under twists.** The twist of the crossing of the strands `i` and
`i + 1` by `⟨∑ a_k χ_k, -∑ a_k χ_k⟩` is the crossing, up to homotopy, if `a_i = a_{i+1}`. -/
theorem nonempty_twist_letterFactorization (i : Fin (n - 1)) (s : Bool) {a : Fin n → ℤ}
    (ha : a (leftStrand i) = a (rightStrand i))
    {ξ : TwistCharacter (regularFunctions (Fin n) ℂ) n 2}
    (h : ∀ g, ξ.char g = ∏ k, (copyEntry _ 0 k g * (copyEntry _ 1 k g)⁻¹) ^ a k) :
    Nonempty ((homotopyClass n).obj ((letterFactorization (i, s)).twist ξ) ≅
      (homotopyClass n).obj (letterFactorization (i, s))) := by
  obtain ⟨hψ, e⟩ := twist_eq_characterTwist h (letterFactorization (i, s))
  rw [e]
  cases s with
  | true =>
    have hX : IsKoszulStabilisation (crossingRow i) (crossingRowWeight i)
        (fun s => positiveBottomCharacter i s) (lowerCount n + 1)
          (positiveCrossingFactorization i) := by
      rw [coe_positiveBottomCharacter]
      exact isPositiveCrossing_positiveCrossingFactorization i
    exact nonempty_iso_of_crossingRow positiveBottomCharacter_mem.1 hψ.1
      (prod_zpow_diagonalCharacter_mem i ha) hX (isKoszulStabilisation_characterTwist hψ hX)
  | false =>
    have hX : IsKoszulStabilisation (crossingRow i) (crossingRowWeight i)
        (fun s => crossingBottomCharacter i s) (lowerCount n + 1)
          (negativeCrossingFactorization i) := by
      rw [coe_crossingBottomCharacter]
      exact isNegativeCrossing_negativeCrossingFactorization i
    exact nonempty_iso_of_crossingRow (crossingBottomCharacter_mem i).1 hψ.1
      (prod_zpow_diagonalCharacter_mem i ha) hX (isKoszulStabilisation_characterTwist hψ hX)

/-- The same for the crossing as the value of the inclusion functor. -/
theorem nonempty_twist_strandCrossing (i : Fin (n - 1)) (s : Bool) {a : Fin n → ℤ}
    (ha : a (leftStrand i) = a (rightStrand i))
    {χ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} (hχ)
    (h : ∀ g, χ g = ∏ k, (copyEntry _ 0 k g * (copyEntry _ 1 k g)⁻¹) ^ a k) :
    Nonempty ((homotopyClass n).obj ((characterTwist χ hχ).obj (strandCrossing i s)) ≅
      (homotopyClass n).obj (strandCrossing i s)) := by
  obtain ⟨f⟩ := nonempty_strandCrossing_iso (i, s)
  obtain ⟨k⟩ := nonempty_twist_letterFactorization i s ha (ξ := twistCharacter χ hχ) h
  exact ⟨(characterTwistHomotopy _ hχ).mapIso f ≪≫ k ≪≫ f.symm⟩

end FurtherNotions.OblomkovRozansky

end

/-
Artin's generators commute with the double bracket and the based cobracket.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.Natural

/-!
# Artin's generators

The automorphism that sends a generator `g` to `g h g⁻¹` and the next generator `h` to `g`, fixing
the others, commutes with the double bracket and the based cobracket: by the product rules this is
a check on pairs of generators.

## Main result

* `GoldmanTuraev.Gap.isEquivariant_artin`.
-/

open FreeGroup (of)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K]

/-- The four terms of the double bracket of two generators on different rays. -/
def generatorTerm (x y : FreeGroup (Fin n)) : Pairs K n :=
  -Finsupp.single (x, y) 1 + Finsupp.single (x * y, 1) 1 + Finsupp.single (1, y * x) 1 -
    Finsupp.single (y, x) 1

theorem doubleBracket_inv_right (a c : FreeGroup (Fin n)) :
    doubleBracket K a c⁻¹ = -push K (inR c⁻¹ ∘ inL c⁻¹) (doubleBracket K a c) := by
  rw [doubleBracket_swap c⁻¹, doubleBracket_inv_left, doubleBracket_swap c a, map_neg, map_neg,
    push_push, push_push]
  congr 3

theorem generatorTerm_map (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (x y : FreeGroup (Fin n)) :
    push K (Prod.map φ φ) (generatorTerm x y) = generatorTerm (φ x) (φ y) := by
  simp [generatorTerm, map_add, map_sub, map_neg]

theorem doubleBracket_conj_fixed {i j o : Fin n} (hio : i ≠ o) (hjo : j ≠ o)
    (h : halfSign K ((o : ℤ) - i) = halfSign K ((o : ℤ) - j)) :
    doubleBracket K (of i * of j * (of i)⁻¹) (of o) =
      halfSign K ((o : ℤ) - i) • generatorTerm (of i * of j * (of i)⁻¹) (of o) := by
  simp only [doubleBracket_mul_left, doubleBracket_inv_left, doubleBracket_of_ne hio,
    doubleBracket_of_ne hjo, h, generatorTerm, map_add, map_sub, map_neg, map_smul, push_single,
    outL, outR, Function.comp_apply, mul_assoc, inv_mul_cancel_left,
    mul_inv_cancel, inv_mul_cancel, one_mul, mul_one]
  module

theorem doubleBracket_conj_self {i j : Fin n} (hij : i ≠ j)
    (h : halfSign K ((j : ℤ) - i) = 1 / 2) :
    doubleBracket K (of i * of j * (of i)⁻¹) (of i) =
      (1 / 2 : K) • generatorTerm (of i * of j * (of i)⁻¹) (of i) := by
  have h' : halfSign K ((i : ℤ) - j) = -(1 / 2) := by rw [← neg_sub, halfSign_neg, h]
  simp only [doubleBracket_mul_left, doubleBracket_inv_left, doubleBracket_of_self,
    doubleBracket_of_ne hij.symm, h', generatorTerm, map_add, map_sub, map_neg, map_smul,
    push_single, outL, outR, Function.comp_apply, mul_assoc,
    inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, one_mul, mul_one]
  module

theorem doubleBracket_conj_conj {i j : Fin n} (hij : i ≠ j)
    (h : halfSign K ((j : ℤ) - i) = 1 / 2) :
    doubleBracket K (of i * of j * (of i)⁻¹) (of i * of j * (of i)⁻¹) = (1 / 2 : K) •
      (-Finsupp.single (of i * of j * (of i)⁻¹ * (of i * of j * (of i)⁻¹), 1) 1 +
        Finsupp.single (1, of i * of j * (of i)⁻¹ * (of i * of j * (of i)⁻¹)) 1) := by
  have h' : halfSign K ((i : ℤ) - j) = -(1 / 2) := by rw [← neg_sub, halfSign_neg, h]
  simp only [doubleBracket_mul_left, doubleBracket_inv_left, doubleBracket_mul_right,
    doubleBracket_inv_right, doubleBracket_of_self, doubleBracket_of_ne hij,
    doubleBracket_of_ne hij.symm, h, h', map_add, map_sub, map_neg, map_smul, push_single, outL,
    outR, inL, inR, Function.comp_apply, mul_assoc, inv_mul_cancel_left,
    mul_inv_cancel, inv_mul_cancel, one_mul, mul_one]
  module

theorem conjClasses_mk_conj (a b : FreeGroup (Fin n)) :
    ConjClasses.mk (a * (b * a⁻¹)) = ConjClasses.mk b :=
  ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨a⁻¹, by group⟩)

theorem basedCobracket_conj {i j : Fin n} (hij : i ≠ j)
    (h : halfSign K ((j : ℤ) - i) = 1 / 2) :
    basedCobracket K (of i * of j * (of i)⁻¹) = (1 / 2 : K) •
      (Finsupp.single (ConjClasses.mk (of j), 1) 1 -
        Finsupp.single (ConjClasses.mk 1, of i * of j * (of i)⁻¹) 1) := by
  have h' : halfSign K ((i : ℤ) - j) = -(1 / 2) := by rw [← neg_sub, halfSign_neg, h]
  simp only [basedCobracket_mul, basedCobracket_inv, basedCobracket_of, doubleBracket_mul_right,
    doubleBracket_inv_right, doubleBracket_of_self, doubleBracket_of_ne hij,
    doubleBracket_of_ne hij.symm, h, h', map_add, map_sub, map_neg, map_smul, push_single,
    inL, inR, loopL, loopR, splitLoop, Function.comp_apply, mul_assoc,
    inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, one_mul, mul_one,
    conjClasses_mk_mul_comm (of i)⁻¹ (of j)]
  module

/-- **Artin's generator is equivariant.** -/
theorem isEquivariant_artin {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)} {i j : Fin n}
    (hj : (j : ℕ) = i + 1) (hi : φ (of i) = of i * of j * (of i)⁻¹) (hij : φ (of j) = of i)
    (ho : ∀ k, k ≠ i → k ≠ j → φ (of k) = of k) : IsEquivariant K φ := by
  have hne : i ≠ j := fun h => by rw [← h] at hj; omega
  have hc : halfSign K ((j : ℤ) - i) = 1 / 2 := halfSign_of_pos (by omega)
  have hout : ∀ {o : Fin n}, o ≠ i → o ≠ j →
      halfSign K ((o : ℤ) - i) = halfSign K ((o : ℤ) - j) := fun {o} h₁ h₂ => by
    rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne h₁) with h | h
    · rw [halfSign_of_neg (by omega), halfSign_of_neg (by omega)]
    · have := Fin.val_injective.ne h₂
      rw [halfSign_of_pos (by omega), halfSign_of_pos (by omega)]
  have hgen : ∀ {k l : Fin n}, k ≠ l → push K (Prod.map φ φ) (doubleBracket K (of k) (of l)) =
      halfSign K ((l : ℤ) - k) • generatorTerm (φ (of k)) (φ (of l)) := fun h => by
    rw [doubleBracket_of_ne h, map_smul, ← generatorTerm, generatorTerm_map]
  have hswap : ∀ {k l : Fin n}, doubleBracket K (φ (of k)) (φ (of l)) =
      push K (Prod.map φ φ) (doubleBracket K (of k) (of l)) →
      doubleBracket K (φ (of l)) (φ (of k)) =
        push K (Prod.map φ φ) (doubleBracket K (of l) (of k)) := fun {k l} h => by
    rw [doubleBracket_swap (φ (of k)), doubleBracket_swap (of k), h, map_neg, push_swap_map]
  have hself : ∀ k : Fin n, push K (Prod.map φ φ) (doubleBracket K (of k) (of k)) = (1 / 2 : K) •
      (-Finsupp.single (φ (of k) * φ (of k), 1) 1 +
        Finsupp.single (1, φ (of k) * φ (of k)) 1) := fun k => by
    simp [doubleBracket_of_self, map_neg, map_add]
  have hii : doubleBracket K (φ (of i)) (φ (of i)) =
      push K (Prod.map φ φ) (doubleBracket K (of i) (of i)) := by
    rw [hself, hi, doubleBracket_conj_conj hne hc]
  have hjj : doubleBracket K (φ (of j)) (φ (of j)) =
      push K (Prod.map φ φ) (doubleBracket K (of j) (of j)) := by
    rw [hself, hij, doubleBracket_of_self]
  have hijc : doubleBracket K (φ (of i)) (φ (of j)) =
      push K (Prod.map φ φ) (doubleBracket K (of i) (of j)) := by
    rw [hgen hne, hi, hij, hc, doubleBracket_conj_self hne hc]
  have hio : ∀ {o}, o ≠ i → o ≠ j → doubleBracket K (φ (of i)) (φ (of o)) =
      push K (Prod.map φ φ) (doubleBracket K (of i) (of o)) := fun h₁ h₂ => by
    rw [hgen (Ne.symm h₁), hi, ho _ h₁ h₂,
      doubleBracket_conj_fixed (Ne.symm h₁) (Ne.symm h₂) (hout h₁ h₂)]
  have hjo : ∀ {o}, o ≠ i → o ≠ j → doubleBracket K (φ (of j)) (φ (of o)) =
      push K (Prod.map φ φ) (doubleBracket K (of j) (of o)) := fun h₁ h₂ => by
    rw [hgen (Ne.symm h₂), hij, ho _ h₁ h₂, doubleBracket_of_ne (Ne.symm h₁), hout h₁ h₂,
      generatorTerm]
  refine isEquivariant_of_generators (fun k l => ?_) fun k => ?_
  · by_cases hk : k = i
    · subst hk
      by_cases hl : l = k
      · subst hl; exact hii
      by_cases hl' : l = j
      · subst hl'; exact hijc
      exact hio hl hl'
    by_cases hk' : k = j
    · subst hk'
      by_cases hl : l = i
      · subst hl; exact hswap hijc
      by_cases hl' : l = k
      · subst hl'; exact hjj
      exact hjo hl hl'
    by_cases hl : l = i
    · subst hl; exact hswap (hio hk hk')
    by_cases hl' : l = j
    · subst hl'; exact hswap (hjo hk hk')
    rw [ho k hk hk', ho l hl hl']
    by_cases hkl : k = l
    · subst hkl
      rw [hself, ho k hk hk', doubleBracket_of_self]
    · rw [hgen hkl, ho k hk hk', ho l hl hl', doubleBracket_of_ne hkl, generatorTerm]
  · have himage : push K (Prod.map (ConjClasses.map φ) φ) (basedCobracket K (of k)) = (1 / 2 : K) •
        (Finsupp.single (ConjClasses.mk (φ (of k)), 1) 1 -
          Finsupp.single (ConjClasses.mk 1, φ (of k)) 1) := by
      rw [basedCobracket_of, map_smul, map_sub, push_single, push_single]
      simp [Prod.map, ConjClasses.map, ConjClasses.mk, map_one]
    rw [himage]
    by_cases hk : k = i
    · subst hk
      rw [hi, basedCobracket_conj hne hc, mul_assoc, conjClasses_mk_conj]
    by_cases hk' : k = j
    · subst hk'
      rw [hij, basedCobracket_of]
    rw [ho k hk hk', basedCobracket_of]

end GoldmanTuraev.Gap

end

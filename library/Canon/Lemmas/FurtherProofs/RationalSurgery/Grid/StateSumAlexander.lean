/-
The state sum of a grid diagram and the Alexander determinant of its braid.
-/
import Canon.Lemmas.Burau.Laurent
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.StateSumDet

/-!
# The state sum of a grid diagram and the Alexander determinant of its braid

The state sum `Z` of a grid diagram of grid number `n` with `l` components, whose braid has `m`
strands and exponent sum `e`, is a unit times `(t⁻¹ - 1) ^ (n - 1)` times the Alexander
determinant `Δ` of the braid, with the parameters `t` and `1`.  In the variable `T = t^(1/2)`:
`Z(T²) = (-1) ^ (l - 1) T ^ (l - n + m - 1 - e) (T - T⁻¹) ^ (n - 1) Δ(T²)`.

## Main statements

* `Burau.alex_tUnit_zpow_neg_two`: the Alexander determinant with the parameters `T⁻²`, `1`.
* `Grid.Diagram.mapDomain_stateSum`: the determinant identity.
-/

open Finset Equiv LaurentPolynomial

namespace FurtherProofs.RationalSurgery.Grid

open _root_.Grid
open FurtherProofs.RationalSurgery

namespace Diagram

variable {n : ℕ}

/-- The Alexander determinant of a braid with the parameters `T⁻²` and `1`, in terms of the
Alexander determinant `Δ` with the parameters `t` and `1`: it is `(-T²) ^ (m - 1 - e) Δ(T²)`,
where `m` is the number of strands and `e` the exponent sum of the braid. -/
theorem _root_.FurtherProofs.RationalSurgery.Burau.alex_tUnit_zpow_neg_two {m : ℕ}
    (β : Braid.BraidGroup m) :
    Burau.alex (Burau.tUnit ^ (-2 : ℤ)) 1 β =
      AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i)
        ((((-Burau.tUnit) ^ (((m - 1 : ℕ) : ℤ) -
          Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
            Burau.alex Burau.tUnit 1 β) := by
  rw [← Burau.invert_alex β]
  have h1 := Burau.alex_map ((LaurentPolynomial.invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] _) :
    ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) Burau.tUnit 1 β
  have hinv : Units.map (((LaurentPolynomial.invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] _) :
      ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* _) Burau.tUnit = Burau.tUnit⁻¹ := by
    apply Units.ext
    rw [Units.coe_map, Burau.tUnit_inv_val]
    exact LaurentPolynomial.invert_T 1
  rw [hinv, map_one] at h1
  have h2 := Burau.alex_map (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)))
    Burau.tUnit⁻¹ 1 β
  have hdbl : Units.map ((AddMonoidAlgebra.mapDomainRingHom ℤ
      (AddMonoidHom.mulLeft (2 : ℤ)) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* _)
      Burau.tUnit⁻¹ = Burau.tUnit ^ (-2 : ℤ) := by
    apply Units.ext
    rw [Units.coe_map, Burau.tUnit_inv_val, Burau.tUnit_zpow_val]
    exact mapDomain_two_mul_T (-1)
  rw [hdbl, map_one] at h2
  rw [← h2, ← h1]
  rfl

/-- **The determinant identity.**  For a grid diagram of grid number `n ≥ 1` with `l`
components, whose braid has `m` strands and exponent sum `e`, the state sum `Z` satisfies
`Z(T²) = (-1) ^ (l - 1) T ^ (l - n + m - 1 - e) (T - T⁻¹) ^ (n - 1) Δ(T²)`, where `Δ` is the
Alexander determinant, with parameters `t` and `1`, of the braid of the diagram. -/
theorem mapDomain_stateSum (G : Diagram n) (hn : 0 < n) :
    AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) G.stateSum =
      (-1) ^ (Fintype.card G.Component - 1) *
        T ((Fintype.card G.Component : ℤ) - n + G.braidStrands - 1 -
          Multiplicative.toAdd (Braid.BraidGroup.exponentSum G.braidStrands
            (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)))) *
        (T 1 - T (-1)) ^ (n - 1) *
        AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i)
          (Burau.alex Burau.tUnit 1
            (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm := G.braidStrands_pos hn
  have hl : 0 < Fintype.card G.Component := Fintype.card_pos_iff.mpr ⟨G.comp 0⟩
  have he := G.toAdd_exponentSum_braidWord
  have hc := G.pairCount_sub_pairCount_add_rankBefore
  have hpar := G.even_pairCount_add_pairCount_add
  have hdet := G.det_submatrix_jumpMatrix (Burau.tUnit ^ (-2 : ℤ))
  rw [Burau.tUnit_zpow_val, Burau.alex_tUnit_zpow_neg_two] at hdet
  rw [G.mapDomain_stateSum_eq_det, hdet]
  generalize Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord) = β at *
  generalize hE : Multiplicative.toAdd (Braid.BraidGroup.exponentSum G.braidStrands β) = e
    at *
  generalize hA : Burau.alex Burau.tUnit 1 β = A
  -- the exponents
  have hz : (((G.braidStrands - 1 : ℕ) : ℤ)) - e = (G.braidStrands : ℤ) - 1 - e := by
    rw [Nat.cast_sub hm]
    simp
  have hexp : G.stateSumExponent - 2 * ∑ i : Fin (k + 1), (G.rankBefore (i + 1) (G.O i) : ℤ) =
      (Fintype.card G.Component : ℤ) - G.braidStrands + e := by
    unfold stateSumExponent
    rw [Finset.sum_sub_distrib] at he
    push_cast at hc ⊢
    linarith
  have hprod : ∏ i : Fin (k + 1), (T (-2) : ℤ[T;T⁻¹]) ^ G.rankBefore (i + 1) (G.O i) =
      T (-2 * ∑ i : Fin (k + 1), (G.rankBefore (i + 1) (G.O i) : ℤ)) := by
    rw [Finset.prod_pow_eq_pow_sum, T_pow]
    congr 1
    push_cast
    ring
  have hfac : (T (-2) - 1 : ℤ[T;T⁻¹]) ^ k = (-1) ^ k * T (-(k : ℤ)) * (T 1 - T (-1)) ^ k := by
    have h1 : (T (-2) - 1 : ℤ[T;T⁻¹]) = -1 * T (-1) * (T 1 - T (-1)) := by
      have h2 : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; rfl
      have h3 : (T (-1) : ℤ[T;T⁻¹]) * T (-1) = T (-2) := by rw [← T_add]; rfl
      linear_combination h2 - h3
    rw [h1, mul_pow, mul_pow, T_pow]
    congr 3
    ring
  have hsq : ((Perm.sign G.O : ℤˣ) : ℤ) * ((Perm.sign G.O : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  -- the sign
  have hsign : ((((-Burau.tUnit) ^ (((G.braidStrands - 1 : ℕ) : ℤ) - e) : (ℤ[T;T⁻¹])ˣ) :
      ℤ[T;T⁻¹])) = (-1) ^ (Fintype.card G.Component - 1) *
        T ((G.braidStrands : ℤ) - 1 - e) := by
    rw [hz]
    obtain ⟨q, hq⟩ := hpar
    rw [Finset.sum_sub_distrib] at he
    push_cast at hc
    rcases Int.even_or_odd ((G.braidStrands : ℤ) - 1 - e) with hev | hodd
    · have hl' : Even (Fintype.card G.Component - 1) := by
        obtain ⟨r, hr⟩ := hev
        rw [Nat.even_iff]
        omega
      rw [hev.neg_zpow, Burau.tUnit_zpow_val, hl'.neg_one_pow, one_mul]
    · have hl' : Odd (Fintype.card G.Component - 1) := by
        obtain ⟨r, hr⟩ := hodd
        rw [Nat.odd_iff]
        omega
      rw [hodd.neg_zpow, Units.val_neg, Burau.tUnit_zpow_val, hl'.neg_one_pow, neg_one_mul]
  have hdbl : AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i)
      ((((-Burau.tUnit) ^ (((G.braidStrands - 1 : ℕ) : ℤ) - e) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) * A) =
      (-1) ^ (Fintype.card G.Component - 1) * T (2 * ((G.braidStrands : ℤ) - 1 - e)) *
        AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) A := by
    rw [hsign, ← mapDomainRingHom_mulLeft_two_apply, map_mul, map_mul, map_pow, map_neg,
      map_one, mapDomainRingHom_mulLeft_two_apply, mapDomainRingHom_mulLeft_two_apply,
      mapDomain_two_mul_T]
  have hT : (T G.stateSumExponent : ℤ[T;T⁻¹]) * T (-(k : ℤ)) *
      T (-2 * ∑ i : Fin (k + 1), (G.rankBefore (i + 1) (G.O i) : ℤ)) *
      T (2 * ((G.braidStrands : ℤ) - 1 - e)) =
      T ((Fintype.card G.Component : ℤ) - ((k : ℤ) + 1) + G.braidStrands - 1 - e) := by
    rw [← T_add, ← T_add, ← T_add]
    congr 1
    linarith
  have hkk : ((-1 : ℤ[T;T⁻¹]) ^ k * (-1) ^ k) * (((Perm.sign G.O : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) *
      (((Perm.sign G.O : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, ← Int.cast_mul, hsq, Int.cast_one]
  rw [hdbl, hprod, hfac, Nat.add_sub_cancel, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  linear_combination ((-1) ^ (Fintype.card G.Component - 1) * (T 1 - T (-1)) ^ k *
      AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) A * ((-1 : ℤ[T;T⁻¹]) ^ k * (-1) ^ k) *
      (((Perm.sign G.O : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) * (((Perm.sign G.O : ℤˣ) : ℤ) : ℤ[T;T⁻¹])) * hT +
    ((-1) ^ (Fintype.card G.Component - 1) *
      T ((Fintype.card G.Component : ℤ) - ((k : ℤ) + 1) + G.braidStrands - 1 - e) *
      (T 1 - T (-1)) ^ k * AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) A) * hkk

end Diagram

end FurtherProofs.RationalSurgery.Grid

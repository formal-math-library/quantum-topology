/-
Identities between Kauffman brackets give equalities between Jones state sums.
-/
import Canon.Lemmas.LinkPoly.JonesBridge

/-!
# Transfer of bracket identities to the Jones state sum

The Jones polynomial of an oriented diagram is `δ⁻¹ * (-A ^ 3) ^ (-w) * ⟨D⟩` in the variable
`t ^ (1 / 2) = A ^ (-2)`.  Hence, if the Kauffman brackets of two oriented diagrams with at least
one component differ by the factor `(-A ^ 3) ^ k`, where `k` is the difference of their writhes,
then the two diagrams have the same Jones state sum.  This is how the behaviour of the bracket
under the Reidemeister moves becomes the invariance of the Jones polynomial.

As in `Canon.Lemmas.LinkPoly.JonesBridge` the Jones state sum is written out in the statements,
as the sum that `LinkPoly.jonesAt` unfolds to, so that this file does not depend on the file that
defines the Jones polynomial.

* `LinkPoly.jonesSum_eq_of_kauffmanBracket`: the general statement, for Laurent polynomials.
* `LinkPoly.jonesSum_eq_of_kauffmanBracket_eq`: equal brackets and equal writhes.
* `LinkPoly.jonesSum_eq_of_kauffmanBracket_eq_neg_T_three_mul`,
  `LinkPoly.jonesSum_eq_of_kauffmanBracket_eq_neg_T_neg_three_mul`: the brackets differ by the
  factor `-A ^ 3`, or `-A ^ (-3)`, and the writhes by `1`, or `-1`.
* `LinkPoly.jonesSum_eq_of_jonesSum_laurent_eq`: an equality of Jones state sums as Laurent
  polynomials holds at every unit of every commutative ring.
-/

open Diagram LaurentPolynomial

namespace LinkPoly

/-- The substitution `T ↦ T ^ (-2)` of Laurent polynomials. -/
private noncomputable def sqInv : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (-2 : ℤ))

private theorem sqInv_injective : Function.Injective sqInv := by
  have h : Function.Injective (AddMonoidHom.mulLeft (-2 : ℤ)) := by
    intro a b hab
    simpa using hab
  exact AddMonoidAlgebra.mapDomain_injective h

private theorem sqInv_T (n : ℤ) : sqInv (T n) = T (-2 * n) := by
  change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft (-2 : ℤ)) (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single (-2 * n) 1
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem map_sqInv_unit_T :
    Units.map (sqInv : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T 1).unit = ((isUnit_T 1).unit⁻¹) ^ 2 := by
  apply Units.ext
  rw [unit_T_inv]
  simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, Units.val_pow_eq_pow_val,
    sqInv_T, T_pow]
  norm_num

/-- The Laurent polynomial `-T ^ 2 - T ^ (-2)` is not zero. -/
theorem neg_sq_unit_T_sub_ne_zero :
    -(((isUnit_T 1).unit : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 2 -
      (((isUnit_T 1).unit⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 2 ≠ 0 := by
  rw [unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow]
  intro h
  have h2 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 2) h
  simp at h2

/-- **Transfer from the bracket to the Jones polynomial.**  Let `D` and `D₂` be oriented diagrams
with at least one component each, with writhes `w` and `w₂`.  If `⟨D₂⟩ = (-A ^ 3) ^ (w₂ - w) * ⟨D⟩`
for their Kauffman brackets, then the Jones state sums of `D₂` and `D`, as Laurent polynomials in
`t ^ (1 / 2)`, are equal. -/
theorem jonesSum_eq_of_kauffmanBracket {D D2 : PD} (o : D.Orientation) (o2 : D2.Orientation)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) (hD2 : 0 < D2.numCrossings ∨ 0 < D2.loops)
    (hB : kauffmanBracket D2 =
      (((-(isUnit_T (R := ℤ) 1).unit ^ 3) ^ (D2.writhe o2 - D.writhe o) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        kauffmanBracket D) :
    (-1) ^ D2.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D2.sign o2 c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D2.sign o2 c = -1).card) *
        ∑ s : D2.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D2.numCircles s - 1) =
      (-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1) := by
  apply sqInv_injective
  rw [map_jonesSum sqInv, map_jonesSum sqInv, map_sqInv_unit_T]
  refine mul_left_cancel₀ neg_sq_unit_T_sub_ne_zero ?_
  rw [delta_mul_jonesSum (isUnit_T (R := ℤ) 1).unit _ rfl D2 o2 hD2,
    delta_mul_jonesSum (isUnit_T (R := ℤ) 1).unit _ rfl D o hD]
  change _ * kauffmanBracket D2 = _ * kauffmanBracket D
  rw [hB, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- **Equal brackets, equal writhes.**  Two oriented diagrams with at least one component each,
with the same Kauffman bracket and the same writhe, have the same Jones state sum. -/
theorem jonesSum_eq_of_kauffmanBracket_eq {D D2 : PD} (o : D.Orientation) (o2 : D2.Orientation)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) (hD2 : 0 < D2.numCrossings ∨ 0 < D2.loops)
    (hw : D2.writhe o2 = D.writhe o) (hB : kauffmanBracket D2 = kauffmanBracket D) :
    (-1) ^ D2.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D2.sign o2 c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D2.sign o2 c = -1).card) *
        ∑ s : D2.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D2.numCircles s - 1) =
      (-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1) := by
  refine jonesSum_eq_of_kauffmanBracket o o2 hD hD2 ?_
  rw [hw, sub_self, zpow_zero, Units.val_one, one_mul, hB]

/-- **A positive curl.**  If `⟨D₂⟩ = -A ^ 3 * ⟨D⟩` and the writhe of `D₂` is one more than the
writhe of `D`, the two oriented diagrams, with at least one component each, have the same Jones
state sum. -/
theorem jonesSum_eq_of_kauffmanBracket_eq_neg_T_three_mul {D D2 : PD} (o : D.Orientation)
    (o2 : D2.Orientation) (hD : 0 < D.numCrossings ∨ 0 < D.loops)
    (hD2 : 0 < D2.numCrossings ∨ 0 < D2.loops) (hw : D2.writhe o2 = D.writhe o + 1)
    (hB : kauffmanBracket D2 = -T 3 * kauffmanBracket D) :
    (-1) ^ D2.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D2.sign o2 c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D2.sign o2 c = -1).card) *
        ∑ s : D2.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D2.numCircles s - 1) =
      (-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1) := by
  refine jonesSum_eq_of_kauffmanBracket o o2 hD hD2 ?_
  rw [hw, add_sub_cancel_left, val_neg_unit_T_pow_three_zpow, hB]
  norm_num

/-- **A negative curl.**  If `⟨D₂⟩ = -A ^ (-3) * ⟨D⟩` and the writhe of `D₂` is one less than the
writhe of `D`, the two oriented diagrams, with at least one component each, have the same Jones
state sum. -/
theorem jonesSum_eq_of_kauffmanBracket_eq_neg_T_neg_three_mul {D D2 : PD} (o : D.Orientation)
    (o2 : D2.Orientation) (hD : 0 < D.numCrossings ∨ 0 < D.loops)
    (hD2 : 0 < D2.numCrossings ∨ 0 < D2.loops) (hw : D2.writhe o2 = D.writhe o - 1)
    (hB : kauffmanBracket D2 = -T (-3) * kauffmanBracket D) :
    (-1) ^ D2.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D2.sign o2 c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D2.sign o2 c = -1).card) *
        ∑ s : D2.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D2.numCircles s - 1) =
      (-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1) := by
  refine jonesSum_eq_of_kauffmanBracket o o2 hD hD2 ?_
  have hk : D.writhe o - 1 - D.writhe o = -1 := by ring
  rw [hw, hk, val_neg_unit_T_pow_three_zpow, hB]
  norm_num

/-- **From Laurent polynomials to any ring.**  If two oriented diagrams have the same Jones state
sum as Laurent polynomials in `t ^ (1 / 2)`, they have the same Jones state sum at every unit `x`
of every commutative ring. -/
theorem jonesSum_eq_of_jonesSum_laurent_eq {R : Type*} [CommRing R] (x : Rˣ) {D D2 : PD}
    (o : D.Orientation) (o2 : D2.Orientation)
    (h : (-1) ^ D2.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D2.sign o2 c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D2.sign o2 c = -1).card) *
        ∑ s : D2.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D2.numCircles s - 1) =
      (-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1)) :
    (-1) ^ D2.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D2.sign o2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D2.sign o2 c = -1).card) *
        ∑ s : D2.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D2.numCircles s - 1) =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) := by
  have h' := congrArg (eval₂ (Int.castRingHom R) x) h
  rw [eval₂_jonesSum, eval₂_jonesSum] at h'
  exact h'

end LinkPoly

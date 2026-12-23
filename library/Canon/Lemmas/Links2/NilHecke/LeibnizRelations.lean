import Canon.Lemmas.Links2.NilHecke.StrandRelations
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Module

/-!
# Derivations and the relations of the nilHecke algebra

Two dots `x`, `y` and the crossing `d` between them satisfy `d x = y d + 1`, `x d = d y + 1` and
`d² = 0`.  With `D x = x²`, `D y = y²` and `D d = a - (a + 1) x d + (a - 1) y d` the two sides of
every defining relation of the nilHecke algebra have the same value under the Leibniz rule.
-/

namespace NilHecke.Leibniz

open DualNumber

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] (a : k)

/-- The value `a - (a + 1) x d + (a - 1) y d` of a derivation on a crossing. -/
abbrev value (x y d : A) : A :=
  algebraMap k A a - (a + 1) • (x * d) + (a - 1) • (y * d)

variable {a} in
/-- An element that commutes with the crossing and with its two dots commutes with the value. -/
theorem commute_value {x y d z : A} (hx : z * x = x * z) (hy : z * y = y * z)
    (hd : z * d = d * z) : z * value a x y d = value a x y d * z :=
  ((Algebra.commute_algebraMap_right a z).sub_right
    ((Commute.mul_right hx hd).smul_right _)).add_right ((Commute.mul_right hy hd).smul_right _)

section TwoStrands

variable {x y d : A} (hdx : d * x = y * d + 1) (hxd : x * d = d * y + 1) (hdd : d * d = 0)
  (hxy : x * y = y * x)

include hdx hxd hdd in
/-- The relation `d² = 0`. -/
theorem sq : d * value a x y d + value a x y d * d = 0 := by
  have h1 : d * (x * d) = d := by rw [← mul_assoc, hdx, add_mul, mul_assoc, hdd]; simp
  have h2 : d * (y * d) = -d := by
    rw [← mul_assoc, eq_sub_of_add_eq hxd.symm, sub_mul, mul_assoc, hdd]; simp
  simp only [value, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    h1, h2, hdd, Algebra.algebraMap_eq_smul_one, mul_one, one_mul, mul_zero]
  module

include hdx hxy in
/-- The relation `d x = y d + 1`. -/
theorem crossing_dot : d * x ^ 2 + value a x y d * x = y * value a x y d + y ^ 2 * d := by
  have h1 : d * (x * x) = y * (y * d) + y + x := by
    rw [← mul_assoc, hdx, add_mul, mul_assoc, hdx, mul_add, mul_one, one_mul]
  have h2 : ∀ z, x * (y * z) = y * (x * z) := fun z => by rw [← mul_assoc, hxy, mul_assoc]
  simp only [value, pow_two, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc, h1, hdx, Algebra.algebraMap_eq_smul_one, mul_one, one_mul, h2]
  module

include hxd hxy in
/-- The relation `x d = d y + 1`. -/
theorem dot_crossing : x * value a x y d + x ^ 2 * d = d * y ^ 2 + value a x y d * y := by
  have hdy : d * y = x * d - 1 := eq_sub_of_add_eq hxd.symm
  have h1 : d * (y * y) = x * (x * d) - x - y := by
    rw [← mul_assoc, hdy, sub_mul, mul_assoc, hdy, mul_sub, mul_one, one_mul]
  have h2 : ∀ z, x * (y * z) = y * (x * z) := fun z => by rw [← mul_assoc, hxy, mul_assoc]
  simp only [value, pow_two, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc, h1, hdy, Algebra.algebraMap_eq_smul_one, mul_one, one_mul, h2]
  module

end TwoStrands

/-- The braid relation. -/
theorem braid {x y z d e : A} (hdx : d * x = y * d + 1) (hxd : x * d = d * y + 1)
    (hey : e * y = z * e + 1) (hye : y * e = e * z + 1) (hdz : d * z = z * d) (hex : e * x = x * e)
    (hdd : d * d = 0) (hee : e * e = 0) (hde : d * e * d = e * d * e) :
    d * e * value a x y d + (d * value a y z e + value a x y d * e) * d =
      e * d * value a y z e + (e * value a x y d + value a y z e * d) * e := by
  have hdy : d * y = x * d - 1 := eq_sub_of_add_eq hxd.symm
  have hez : e * z = y * e - 1 := eq_sub_of_add_eq hye.symm
  have dx : ∀ w, d * (x * w) = y * (d * w) + w := fun w => by
    rw [← mul_assoc, hdx, add_mul, mul_assoc, one_mul]
  have dy : ∀ w, d * (y * w) = x * (d * w) - w := fun w => by
    rw [← mul_assoc, hdy, sub_mul, mul_assoc, one_mul]
  have dz : ∀ w, d * (z * w) = z * (d * w) := fun w => by rw [← mul_assoc, hdz, mul_assoc]
  have ex : ∀ w, e * (x * w) = x * (e * w) := fun w => by rw [← mul_assoc, hex, mul_assoc]
  have ey : ∀ w, e * (y * w) = z * (e * w) + w := fun w => by
    rw [← mul_assoc, hey, add_mul, mul_assoc, one_mul]
  have ez : ∀ w, e * (z * w) = y * (e * w) - w := fun w => by
    rw [← mul_assoc, hez, sub_mul, mul_assoc, one_mul]
  have ded : d * (e * d) = e * (d * e) := by rw [← mul_assoc, hde, mul_assoc]
  simp only [value, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    Algebra.algebraMap_eq_smul_one, mul_one, one_mul, dx, dy, dz, ex, ey, ez, hdd, hee,
    ded]
  module

/-- In the dual numbers over the nilHecke algebra the elements `g + V g ε`, for `g` a dot or a
crossing and `V g` its value under a derivation, satisfy the relations of the nilHecke algebra. -/
theorem lift_eq_lift_of_rel {n : ℕ} {V : Fin n ⊕ Fin (n - 1) → StrandAlgebra k n}
    (hx : ∀ i, V (.inl i) = dot k i ^ 2)
    (hd : ∀ j, V (.inr j) =
      value a (dot k (leftStrand j)) (dot k (rightStrand j)) (crossing k j))
    {u v : FreeAlgebra k (Fin n ⊕ Fin (n - 1))} (h : StrandRel k n u v) :
    (FreeAlgebra.lift k fun g =>
        (.inl (Sum.elim (dot k) (crossing k) g) + .inr (V g) : (StrandAlgebra k n)[ε])) u =
      (FreeAlgebra.lift k fun g =>
        (.inl (Sum.elim (dot k) (crossing k) g) + .inr (V g) : (StrandAlgebra k n)[ε])) v := by
  cases h <;>
    simp only [map_mul, map_add, map_one, map_zero, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
      Sum.elim_inr, hx, hd] <;>
    refine TrivSqZeroExt.ext ?_ ?_ <;>
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.snd_zero, snd_mul, add_zero, zero_add]
  case dot_comm.refine_1 i i' => exact dot_mul_dot k i i'
  case dot_comm.refine_2 i i' =>
    have h : Commute (dot k i) (dot k i') := dot_mul_dot k i i'
    rw [(h.pow_right 2).eq, (h.pow_left 2).eq, add_comm]
  case crossing_sq.refine_1 j => exact crossing_mul_self k j
  case crossing_sq.refine_2 j =>
    exact sq a (crossing_mul_dot_left k j) (dot_left_mul_crossing k j)
      (crossing_mul_self k j)
  case crossing_comm.refine_1 j j' h => exact crossing_mul_crossing k h
  case crossing_comm.refine_2 j j' h =>
    have hd := crossing_mul_crossing k h
    have h1 : crossing k j * _ = _ := commute_value (a := a) (x := dot k (leftStrand j')) (y := dot k (rightStrand j'))
      (crossing_mul_dot k (by simp [leftStrand, Fin.ext_iff]; omega)
        (by simp [leftStrand, rightStrand, Fin.ext_iff]; omega))
      (crossing_mul_dot k (by simp [leftStrand, rightStrand, Fin.ext_iff]; omega)
        (by simp [rightStrand, Fin.ext_iff]; omega)) hd
    have h2 : crossing k j' * _ = _ := commute_value (a := a) (x := dot k (leftStrand j)) (y := dot k (rightStrand j))
      (crossing_mul_dot k (by simp [leftStrand, Fin.ext_iff]; omega)
        (by simp [leftStrand, rightStrand, Fin.ext_iff]; omega))
      (crossing_mul_dot k (by simp [leftStrand, rightStrand, Fin.ext_iff]; omega)
        (by simp [rightStrand, Fin.ext_iff]; omega)) hd.symm
    exact (congrArg₂ (· + ·) h1 h2.symm).trans (add_comm _ _)
  case crossing_braid.refine_1 j j' h => exact crossing_braid k h
  case crossing_braid.refine_2 j j' h =>
    have hm : leftStrand j' = rightStrand j := by simp [leftStrand, rightStrand, h]
    rw [hm]
    exact braid a (crossing_mul_dot_left k j) (dot_left_mul_crossing k j)
      (hm ▸ crossing_mul_dot_left k j') (hm ▸ dot_left_mul_crossing k j')
      (crossing_mul_dot k (by simp [leftStrand, rightStrand, Fin.ext_iff, h]; omega)
        (by simp [rightStrand, Fin.ext_iff, h]))
      (crossing_mul_dot k (by simp [leftStrand, Fin.ext_iff, h])
        (by simp [leftStrand, rightStrand, Fin.ext_iff, h]; omega))
      (crossing_mul_self k j) (crossing_mul_self k j') (crossing_braid k h)
  case crossing_dot_comm.refine_1 j i hl hr => exact crossing_mul_dot k hl hr
  case crossing_dot_comm.refine_2 j i hl hr =>
    have h : Commute (crossing k j) (dot k i) := crossing_mul_dot k hl hr
    rw [(h.pow_right 2).eq, add_comm]
    exact congrArg (· + _) (commute_value (dot_mul_dot k _ _) (dot_mul_dot k _ _) h.eq.symm).symm
  case crossing_dot.refine_1 j => exact crossing_mul_dot_left k j
  case crossing_dot.refine_2 j =>
    exact crossing_dot a (crossing_mul_dot_left k j) (dot_mul_dot k _ _)
  case dot_crossing.refine_1 j => exact dot_left_mul_crossing k j
  case dot_crossing.refine_2 j =>
    exact dot_crossing a (dot_left_mul_crossing k j) (dot_mul_dot k _ _)

end NilHecke.Leibniz

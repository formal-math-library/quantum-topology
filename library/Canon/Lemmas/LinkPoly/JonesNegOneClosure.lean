/-
The absolute value at `t = -1` of the Jones polynomial of the closure diagram of a braid word.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.Burau.ConwaySkein
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.SkeinModels

/-!
# The Jones polynomial at `t = -1` of a closed braid

At a square root `x` of `-1`, standing for `t ^ (1 / 2)`, the skein relation of the Jones state sum
is Conway's relation with `z = -2 x`.  On the closure diagram of a braid word it is therefore, up
to a factor of absolute value `1`, the Alexander determinant of the braid at `-1`.

* `LinkPoly.isHomflyPT_jonesAt_of_sq_eq_neg_one`: Conway's relations for the state sum.
* `LinkPoly.norm_jonesAt_closureDiagram_of_sq_eq_neg_one`: the absolute value on a closed braid.

The consequences for links with several diagrams are in `Canon.Lemmas.LinkPoly.JonesNegOne`.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The value at a unit `u` of a Laurent polynomial with all exponents doubled is the value of
the Laurent polynomial at `u ^ 2`. -/
theorem eval₂_mapDomain_two_mul (u : Rˣ) (p : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom R) u (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p) =
      eval₂ (Int.castRingHom R) (u ^ 2) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [mapDomain_two_mul_C_mul_T, eval₂_C_mul_T, eval₂_C_mul_T, ← zpow_natCast, ← zpow_mul]
    norm_num

/-- The value of an integral Laurent polynomial at the unit `-1` of a commutative ring is the
image of its value at the integer `-1`. -/
theorem eval₂_intCast_neg_one (p : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom R) (-1) p = ((eval₂ (RingHom.id ℤ) (-1) p : ℤ) : R) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Int.cast_add]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T]
    rcases Int.even_or_odd n with hn | hn
    · rw [hn.neg_one_zpow, hn.neg_one_zpow]
      simp
    · rw [hn.neg_one_zpow, hn.neg_one_zpow]
      simp

end LaurentPolynomial

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- At a square root `x` of `-1`, standing for `t ^ (1 / 2)`, the Jones state sum satisfies
Conway's relations, the HOMFLY-PT relations with `a = 1`, with `z = -2 x`. -/
theorem isHomflyPT_jonesAt_of_sq_eq_neg_one (x : Rˣ) (hx : (x : R) ^ 2 = -1) :
    IsHomflyPT (1 : Rˣ) (-(2 * (x : R)))
      (fun X : Σ D : PD, D.Orientation => jonesAt x X.1 X.2) := by
  have h := isHomflyPT_jonesAt x
  have hx2 : x ^ 2 = -1 := Units.ext (by simpa using hx)
  have hinv : ((x⁻¹ : Rˣ) : R) = -(x : R) := by
    have h1 : x * (-x) = 1 := by rw [mul_neg, ← sq, hx2, neg_neg]
    rw [inv_eq_of_mul_eq_one_right h1, Units.val_neg]
  refine ⟨h.invariant, h.unknot, fun Dp Dm D0 hp hs => ?_⟩
  have h1 := h.skein Dp Dm D0 hp hs
  rw [hx2, inv_neg, inv_one, inv_neg, inv_one, hinv] at h1
  simp only [Units.val_neg, Units.val_one, inv_one] at h1 ⊢
  linear_combination -h1

/-- **The Jones polynomial at `t = -1` of a closed braid.**  At a square root `x` of `-1`,
standing for `t ^ (1 / 2)`, the Jones state sum of the closure diagram of a braid word on
`n + 1` strands has the absolute value of the Alexander determinant of the braid at `t = -1`:
the determinant of `1 - B` without its first row and column, for the Burau matrix `B` of the
braid at `-1`. -/
theorem norm_jonesAt_closureDiagram_of_sq_eq_neg_one {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool))
    (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    ‖jonesAt x (Braid.closureDiagram w) (Braid.closureOrientation w)‖ =
      ((Burau.alex (-1 : ℤˣ) 1
        (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))).natAbs : ℝ) := by
  obtain ⟨F, hF⟩ := exists_isHomflyPT (1 : (Polynomial ℤ)ˣ) Polynomial.X 0 (by simp)
  have hJ := isHomflyPT_jonesAt_of_sq_eq_neg_one x hx
  have hC : IsHomflyPT (1 : ℂˣ) (-(2 * (x : ℂ)))
      (fun X => Polynomial.eval₂ (Int.castRingHom ℂ) (-(2 * (x : ℂ))) (F X)) := by
    have h := hF.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (-(2 * (x : ℂ))))
    simpa using h
  have hz : IsLeftRegular (-(2 * (x : ℂ))) :=
    (IsRegular.of_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero x.ne_zero))).left
  have hne : 0 < (Braid.closureDiagram w).numCrossings + (Braid.closureDiagram w).loops := by
    rcases w with _ | ⟨a, w⟩
    · have h : (Braid.closureDiagram ([] : List (Fin (n + 1 - 1) × Bool))).loops = n + 1 := by
        change (Finset.univ.filter fun p : Fin (n + 1) =>
          ∀ a ∈ ([] : List (Fin (n + 1 - 1) × Bool)), p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card
          = _
        simp
      omega
    · have h : (Braid.closureDiagram (a :: w)).numCrossings = w.length + 1 := rfl
      omega
  have h1 := IsHomflyPT.eq_of_isPlanar hz hJ hC _ (Braid.closureOrientation w)
    (Braid.isPlanar_closureDiagram w) hne
  simp only at h1
  rw [h1, hF.apply_closureDiagram_eq_conwayPolynomial w]
  -- Conway's change of variable at `T = -x`
  have hx2 : (-x) ^ 2 = (-1 : ℂˣ) := Units.ext (by simpa using hx)
  have hinv : (((-x)⁻¹ : ℂˣ) : ℂ) = (x : ℂ) := by
    have h1 : -x * x = 1 := by
      rw [neg_mul, ← sq]
      exact Units.ext (by simp [hx])
    rw [inv_eq_of_mul_eq_one_right h1]
  have hnx : ‖(x : ℂ)‖ = 1 := by
    have h := congrArg norm hx
    rw [norm_pow, norm_neg, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  set β := Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w) with hβ
  have h := congrArg (eval₂ (Int.castRingHom ℂ) (-x)) (Burau.aeval_conwayPolynomial β)
  rw [map_mul, eval₂_mapDomain_two_mul, hx2, eval₂_intCast_neg_one, Polynomial.aeval_def,
    Polynomial.hom_eval₂, Burau.eval₂_alexander] at h
  have h2 : Polynomial.eval₂ (Int.castRingHom ℂ) (-(2 * (x : ℂ))) (Burau.conwayPolynomial β) =
      Polynomial.eval₂ ((eval₂ (Int.castRingHom ℂ) (-x)).comp (algebraMap ℤ ℤ[T;T⁻¹]))
        (eval₂ (Int.castRingHom ℂ) (-x) (T 1 - T (-1))) (Burau.conwayPolynomial β) := by
    congr 1
    · exact RingHom.ext_int _ _
    · rw [map_sub, eval₂_T, eval₂_T, zpow_one, zpow_neg_one, hinv, Units.val_neg]
      ring
  rw [h2, h, norm_mul, Int.cast_mul, norm_mul]
  have h3 : ‖eval₂ (Int.castRingHom ℂ) (-x)
      (if Even (((n + 1 - 1 : ℕ) : ℤ) -
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β))
        then 1 else -T 1)‖ = 1 := by
    split_ifs
    · rw [map_one, norm_one]
    · rw [map_neg, eval₂_T, zpow_one, Units.val_neg, neg_neg, hnx]
  have h4 : ∀ k : ℤ, ‖(((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ)) : ℂ)‖ = 1 := by
    intro k
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;> rw [h] <;> simp
  rw [h3, h4, one_mul, one_mul]
  rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

end LinkPoly

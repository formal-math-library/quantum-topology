import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.LinkPoly.HomflyPolynomialLaws
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.SkeinModels

/-!
# The Jones polynomial is a specialisation of the HOMFLY-PT polynomial

The polynomial `LinkPoly.homflyPT` satisfies the HOMFLY-PT relations, the Jones state sum
satisfies them at `a = t⁻¹`, `z = t ^ (1 / 2) - t ^ (-1 / 2)`, and the relations determine the
value on every diagram with a component when `z` is regular.  Hence:

* `LinkPoly.eval₂_homflyPT_eq_eval₂_jones`: for a unit `x` of a commutative ring such that
  `x - x⁻¹` is a unit `z`, the value of `homflyPT` at `a = x⁻²`, `z` is the value of the Jones
  polynomial at `t ^ (1 / 2) = x`.
* `LinkPoly.exists_unit_eval₂_homflyPT_eq_eval₂_jones`: in a subfield `F` of `ℂ` that contains
  `a₀ = t⁻¹` and a unit `z₀ = s - s⁻¹` with `s ^ 2 = t`, the number `s` lies in `F`, and the value
  of `homflyPT` at `(a₀, z₀)` is the value of the Jones polynomial at `t ^ (1 / 2) = s`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **The Jones polynomial is a specialisation of the polynomial `homflyPT`.**  Let `x` be a unit
of a commutative ring, standing for `t ^ (1 / 2)`, such that `x - x⁻¹` is a unit `z`.  On every
diagram with a crossing or a component without crossings, the substitution `a = x⁻² = t⁻¹`,
`z = t ^ (1 / 2) - t ^ (-1 / 2)` turns the polynomial `homflyPT` into the Jones polynomial at
`t ^ (1 / 2) = x`. -/
theorem eval₂_homflyPT_eq_eval₂_jones {K : Type*} [CommRing K] (x z : Kˣ)
    (hz : (z : K) = x - ((x⁻¹ : Kˣ) : K)) (D : PD) (o : D.Orientation)
    (hne : 0 < D.numCrossings + D.loops) :
    eval₂ (eval₂ (Int.castRingHom K) (x ^ 2)⁻¹) z (homflyPT D o) =
      eval₂ (Int.castRingHom K) x (jones D o) := by
  have hu : C (T 1 : LaurentPolynomial ℤ) * C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]
    simp
  have hu' : C (T (-1) : LaurentPolynomial ℤ) * C (T 1) = 1 := by
    rw [← map_mul, ← T_add]
    simp
  have h1 := (isHomflyPT_homflyPT (a := ⟨C (T 1), C (T (-1)), hu, hu'⟩) rfl).map
    (eval₂ (eval₂ (Int.castRingHom K) (x ^ 2)⁻¹) z)
  have ea : Units.map ((eval₂ (eval₂ (Int.castRingHom K) (x ^ 2)⁻¹) z :
      LaurentPolynomial (LaurentPolynomial ℤ) →+* K) :
        LaurentPolynomial (LaurentPolynomial ℤ) →* K) ⟨C (T 1), C (T (-1)), hu, hu'⟩ =
      (x ^ 2)⁻¹ := by
    ext
    simp
  have ez : eval₂ (eval₂ (Int.castRingHom K) (x ^ 2)⁻¹) z
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) = x - ((x⁻¹ : Kˣ) : K) := by
    rw [← hz]
    simp
  rw [ea, ez] at h1
  have hreg : IsLeftRegular ((x : K) - ((x⁻¹ : Kˣ) : K)) := by
    rw [← hz]
    exact z.isUnit.isRegular.left
  have ej : eval₂ (Int.castRingHom K) x (jones D o) = jonesAt x D o := by
    rw [jones, map_jonesAt]
    congr 1
    ext
    simp
  rw [ej]
  exact IsHomflyPT.eq_of_isPlanar hreg h1 (isHomflyPT_jonesAt x) D o D.isPlanar hne

/-- **The evaluation point of the HOMFLY-PT polynomial in a subfield of the complex numbers.**
Let `a₀` and `z₀` be units of a subfield `F` of `ℂ` with `a₀ = t⁻¹` and `z₀ = s - s⁻¹` for complex
numbers with `s ^ 2 = t ≠ 0`.  Then `s = (t - 1) / z₀` is a unit of `F`, and on every diagram
with at least one component the value of the polynomial `homflyPT` at `(a₀, z₀)` is the value of
the Jones polynomial at `t ^ (1 / 2) = s`. -/
theorem exists_unit_eval₂_homflyPT_eq_eval₂_jones {F : Subfield ℂ} (a₀ z₀ : Fˣ) (t s : ℂ)
    (ht : t ≠ 0) (hs : s ^ 2 = t) (ha : ((a₀ : F) : ℂ) = t⁻¹) (hz : ((z₀ : F) : ℂ) = s - s⁻¹) :
    ∃ σ : Fˣ, ((σ : F) : ℂ) = s ∧ ∀ (D : PD) (o : D.Orientation), 0 < D.numComponentsB →
      eval₂ (eval₂ (Int.castRingHom F) a₀) z₀ (homflyPT D o) =
        eval₂ (Int.castRingHom F) σ (jones D o) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ht (by rw [← hs]; simp)
  have hz0 : ((z₀ : F) : ℂ) ≠ 0 := fun h => z₀.ne_zero (Subtype.ext h)
  -- `s = (t - 1) / z₀` lies in `F`
  have hsF : s = ((a₀⁻¹ : Fˣ) : F) * ((z₀⁻¹ : Fˣ) : F) - ((z₀⁻¹ : Fˣ) : F) := by
    have ha' : (((a₀⁻¹ : Fˣ) : F) : ℂ) = t := by
      rw [Units.val_inv_eq_inv_val, Subfield.coe_inv, ha, inv_inv]
    have hz' : (((z₀⁻¹ : Fˣ) : F) : ℂ) = (s - s⁻¹)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, Subfield.coe_inv, hz]
    rw [hz] at hz0
    rw [ha', hz', ← hs, ← sub_one_mul, eq_mul_inv_iff_mul_eq₀ hz0, mul_sub,
      mul_inv_cancel₀ hs0, sq]
  let σ₀ : F := ((a₀⁻¹ : Fˣ) : F) * ((z₀⁻¹ : Fˣ) : F) - ((z₀⁻¹ : Fˣ) : F)
  have hσ₀ : ((σ₀ : F) : ℂ) = s := by
    rw [hsF]
    simp [σ₀]
  have hσ₀ne : σ₀ ≠ 0 := by
    intro h
    apply hs0
    rw [← hσ₀, h]
    rfl
  refine ⟨Units.mk0 σ₀ hσ₀ne, hσ₀, fun D o hD => ?_⟩
  have hne : 0 < D.numCrossings + D.loops := by
    by_contra h
    have h' : D.numCrossings = 0 ∧ D.loops = 0 := by omega
    exact absurd (D.numComponents_eq_zero_iff.2 h') hD.ne'
  have hz₀ : (z₀ : F) = Units.mk0 σ₀ hσ₀ne - (((Units.mk0 σ₀ hσ₀ne)⁻¹ : Fˣ) : F) := by
    apply Subtype.ext
    rw [Subfield.coe_sub, Units.val_inv_eq_inv_val, Subfield.coe_inv, Units.val_mk0, hσ₀, hz]
  have ha₀ : a₀ = (Units.mk0 σ₀ hσ₀ne ^ 2)⁻¹ := by
    apply Units.ext
    apply Subtype.ext
    rw [Units.val_inv_eq_inv_val, Subfield.coe_inv, Units.val_pow_eq_pow_val,
      SubmonoidClass.coe_pow, Units.val_mk0, hσ₀, ha, hs]
  rw [ha₀]
  exact eval₂_homflyPT_eq_eval₂_jones _ z₀ hz₀ D o hne

end LinkPoly

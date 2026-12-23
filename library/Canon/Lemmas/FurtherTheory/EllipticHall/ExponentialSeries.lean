/-
The differential equation of the exponential series in the relations of the elliptic Hall algebra.
-/
import Canon.Lemmas.SkeinStructure.Deformation.ExpCoeff
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The exponential series in a non-commutative algebra

The series `∑ θ_d z^d = exp (∑ α_r u_(r p) z^r)` satisfies `z θ'(z) = (∑ r α_r u_(r p) z^r) θ(z)` in
every algebra where the `u_(r p)` commute with each other.

## Main results

* `FurtherTheory.succ_smul_map_expCoeff`: the equation, coefficient by coefficient.
* `FurtherTheory.exists_exponentialSeries`: the series in the elliptic Hall algebra, with the
  commutators that it gives.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall SymmetricFunction

open scoped IsMulCommutative

/-- **The differential equation of the exponential.** -/
theorem succ_smul_map_expCoeff {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (F : FreeAlgebra K Index →ₐ[K] A) (q t : K) (p : Index)
    (hF : ∀ (i j : ℕ) (hi : 0 < i) (hj : 0 < j),
      F (gen (scale p i hi)) * F (gen (scale p j hj)) =
        F (gen (scale p j hj)) * F (gen (scale p i hi))) (d : ℕ) :
    ((d : K) + 1) • F (expCoeff q t p (d + 1)) =
      ∑ r ∈ Finset.range (d + 1), (((r : K) + 1) * alpha q t (r + 1)) •
        (F (gen (scale p (r + 1) r.succ_pos)) * F (expCoeff q t p (d - r))) := by
  classical
  let s : Set A := {a | ∃ i hi, a = F (gen (scale p i hi))}
  have hs : IsMulCommutative (Algebra.adjoin K s) := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact hF _ _ _ _)
  let _ : Algebra ℚ (Algebra.adjoin K s) := Algebra.compHom _ (algebraMap ℚ K)
  let g : Index → Algebra.adjoin K s := fun x =>
    if h : F (gen x) ∈ Algebra.adjoin K s then ⟨F (gen x), h⟩ else 0
  let ψ : FreeAlgebra K Index →ₐ[K] Algebra.adjoin K s := FreeAlgebra.lift K g
  have hψ : ∀ i (hi : 0 < i), (ψ (gen (scale p i hi)) : A) = F (gen (scale p i hi)) := by
    intro i hi
    have h : F (gen (scale p i hi)) ∈ Algebra.adjoin K s := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    rw [show ψ (gen (scale p i hi)) = g (scale p i hi) from FreeAlgebra.lift_ι_apply _ _]
    exact congrArg Subtype.val (dif_pos h)
  have hexp : ∀ e, (ψ (expCoeff q t p e) : A) = F (expCoeff q t p e) := fun e => by
    show (Algebra.adjoin K s).val.comp ψ _ = _
    simp only [expCoeff, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def]
    simp [hψ]
  let a : ℕ → Algebra.adjoin K s := fun i => if hi : 0 < i then ψ (gen (scale p i hi)) else 0
  have ha : ∀ i (hi : 0 < i), ψ (gen (scale p i hi)) = a i := fun i hi => by
    simp only [a, dif_pos hi]
  have h := fun d => SkeinStructure.Deformation.algHom_expCoeff q t p ψ a ha d
  have key := succ_mul_completeOfPowerSum
    (fun i => (i : Algebra.adjoin K s) * (alpha q t i • a i)) d
  simp only [← h, ← ha _ (Nat.succ_pos _)] at key
  have key' := congrArg (Algebra.adjoin K s).val key
  simp only [map_mul, map_sum, map_add, map_natCast, map_one, map_smul, Subalgebra.coe_val, hexp,
    hψ] at key'
  rw [Algebra.smul_def, map_add, map_natCast, map_one, key']
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul, ← smul_mul_assoc, ← smul_mul_assoc, Algebra.smul_def ((r : K) + 1), map_add,
    map_natCast, map_one, Nat.cast_succ]

section HallAlgebra

variable {K : Type*} [Field K] (q t : K)

/-- The map of the free algebra onto the elliptic Hall algebra. -/
def hallMap : FreeAlgebra K Index →ₐ[K] HallAlgebra q t :=
  RingQuot.mkAlgHom K (IsHallRelation (hallTerm q t))

/-- The value of the map on a generator. -/
theorem hallMap_gen (x : Index) : hallMap q t (gen x) = HallAlgebra.u q t x :=
  rfl

/-- The generators on one line commute. -/
theorem u_mul_comm (x y : Index) (h : det (x : ℤ × ℤ) y = 0) :
    HallAlgebra.u q t x * HallAlgebra.u q t y = HallAlgebra.u q t y * HallAlgebra.u q t x := by
  have h1 : hallMap q t _ = hallMap q t _ :=
    RingQuot.mkAlgHom_rel K (IsHallRelation.collinear (T := hallTerm q t) x y h)
  rwa [map_mul, map_mul] at h1

/-- The commutator of an empty triangle. -/
theorem u_commutator (x y z : Index) (hx : deg (x : ℤ × ℤ) = 1) (h : IsEmptyTriangle x y)
    (hz : (z : ℤ × ℤ) = x + y) :
    HallAlgebra.u q t y * HallAlgebra.u q t x - HallAlgebra.u q t x * HallAlgebra.u q t y =
      (Int.sign (det x y) : K) • hallMap q t (hallTerm q t z) := by
  have h1 : hallMap q t _ = hallMap q t _ :=
    RingQuot.mkAlgHom_rel K (IsHallRelation.triangle (T := hallTerm q t) x y z hx h hz)
  rwa [map_sub, map_mul, map_mul, map_smul] at h1

/-- On the ray of a primitive vector the commutators `α₁ [u_y, u_x]` of empty triangles are, up to
sign, the coefficients of a series that satisfies the differential equation of the exponential. -/
theorem exists_exponentialSeries [CharZero K] (p : Index) (hp : deg (p : ℤ × ℤ) = 1) :
    ∃ θ : ℕ → HallAlgebra q t, θ 0 = 1 ∧
      (∀ d : ℕ, ((d : K) + 1) • θ (d + 1) = ∑ r ∈ Finset.range (d + 1),
        ((1 - q ^ (r + 1)) * (1 - t⁻¹ ^ (r + 1)) * (1 - (q⁻¹ * t) ^ (r + 1))) •
          (HallAlgebra.u q t (scale p (r + 1) r.succ_pos) * θ (d - r))) ∧
      ∀ (x y : Index) (d : ℕ), deg (x : ℤ × ℤ) = 1 → IsEmptyTriangle x y →
        (x : ℤ × ℤ) + y = (d : ℤ) • (p : ℤ × ℤ) →
          ((1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t)) •
              (HallAlgebra.u q t y * HallAlgebra.u q t x -
                HallAlgebra.u q t x * HallAlgebra.u q t y) =
            (Int.sign (det x y) : K) • θ d := by
  have hα : ∀ r : ℕ, ((r : K) + 1) * alpha q t (r + 1) =
      (1 - q ^ (r + 1)) * (1 - t⁻¹ ^ (r + 1)) * (1 - (q⁻¹ * t) ^ (r + 1)) := fun r => by
    rw [alpha, Nat.cast_succ, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero r)]
  have hθ := succ_smul_map_expCoeff (hallMap q t) q t p fun i j hi hj =>
      u_mul_comm q t _ _ (by simp [det, scale]; ring)
  simp only [hα, hallMap_gen] at hθ
  refine ⟨fun d => hallMap q t (expCoeff q t p d), ?_, hθ, fun x y d hx he hd => ?_⟩
  · have : Subsingleton (Composition 0) :=
      Fintype.card_le_one_iff_subsingleton.1 (by rw [composition_card]; norm_num)
    show hallMap q t (expCoeff q t p 0) = 1
    rw [expCoeff, Fintype.sum_subsingleton _ (Composition.ones 0)]
    simp
  have hz0 : (x : ℤ × ℤ) + y ≠ 0 := fun h => he.1 (by
    rw [← neg_eq_of_add_eq_zero_right h]
    simp only [det, Prod.fst_neg, Prod.snd_neg]
    ring)
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hz0 (by rw [hd, h, Nat.cast_zero, zero_smul])
  have hdeg : deg ((x : ℤ × ℤ) + y) = d := by
    rw [hd]
    exact (Int.gcd_mul_left ..).trans (by
      rw [Int.natAbs_natCast]
      exact (congrArg (d * ·) hp).trans (mul_one d))
  have hprim : primitiveIndex ⟨(x : ℤ × ℤ) + y, hz0⟩ = p := Subtype.ext <|
    smul_right_injective (ℤ × ℤ) (r := (d : ℤ)) (by exact_mod_cast hd0.ne') <| by
      show (d : ℤ) • primitivePart ((x : ℤ × ℤ) + y) = (d : ℤ) • (p : ℤ × ℤ)
      rw [← hd, ← hdeg, deg_zsmul_primitivePart]
  rw [u_commutator q t x y ⟨(x : ℤ × ℤ) + y, hz0⟩ hx he rfl, smul_comm]
  refine congrArg _ ?_
  have h1 : alpha q t 1 = (1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t) := by simp [alpha]
  rw [← h1]
  by_cases h : alpha q t 1 = 0
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hd0
    rw [zero_add] at *
    have h0 := hθ e
    rw [Finset.sum_eq_zero fun r _ => ?_, smul_eq_zero] at h0
    · rw [h, zero_smul]
      exact (h0.resolve_left (Nat.cast_add_one_ne_zero e)).symm
    · rw [h1, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at h
      obtain (h | h) | h := h <;> simp [← h]
  · rw [hallTerm_of_ne q t h, map_smul, smul_smul, mul_inv_cancel₀ h, one_smul, theta, hprim]
    exact congrArg (fun e => hallMap q t (expCoeff q t p e)) hdeg

end HallAlgebra

end FurtherTheory

end

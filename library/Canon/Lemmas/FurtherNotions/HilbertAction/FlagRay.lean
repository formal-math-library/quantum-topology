/-
The rays of the elliptic Hall algebra in its representations.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.Generators
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation

/-!
# Rays in a representation of half of the elliptic Hall algebra

In a representation of the subalgebra `E^≥` the commutators of the generators that span an empty
triangle over a multiple of a primitive vector are the coefficients of an exponential series.

## Main definitions

* `FurtherNotions.HilbertAction.hallImage A x`: the image of `u_x` under a representation `A`.

## Main results

* `FurtherNotions.HilbertAction.exists_raySeries`: the series.
* `FurtherNotions.HilbertAction.hallImage_add`: the image of the generator of a sum of two vectors.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open EllipticHall EllipticHall.HallAlgebra FurtherTheory

variable {K : Type*} [Field K] {q t : K} {E : Type*} [Ring E] [Algebra K E]

/-- The image of the generator `u_x` of a vector `x` in the half plane, and `0` for the other
vectors. -/
def hallImage (A : nonnegative q t →ₐ[K] E) (x : ℤ × ℤ) : E :=
  if h : x ≠ 0 ∧ 0 ≤ x.1 then A (nonnegativeU q t ⟨x, h.1⟩ h.2) else 0

theorem hallImage_coe (A : nonnegative q t →ₐ[K] E) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) :
    hallImage A x = A (nonnegativeU q t x hx) :=
  dif_pos ⟨x.2, hx⟩

/-- The images of generators on one line commute. -/
theorem hallImage_mul_comm (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (A : nonnegative q t →ₐ[K] E)
    {x y : ℤ × ℤ} (h : det x y = 0) :
    hallImage A x * hallImage A y = hallImage A y * hallImage A x := by
  unfold hallImage
  split_ifs with hx hy hy
  · rw [← map_mul, ← map_mul]
    refine congrArg A (Subtype.ext ?_)
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_nonnegativeU hq, coe_nonnegativeU hq]
    exact u_mul_comm q t _ _ h
  all_goals simp

variable [CharZero K]

/-- The exponential series of a ray in a representation of `E^≥`. -/
theorem exists_raySeries (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (A : nonnegative q t →ₐ[K] E)
    {p : ℤ × ℤ} (hp : deg p = 1) (hp0 : 0 ≤ p.1) :
    ∃ θ : ℕ → E, θ 0 = 1 ∧
      (∀ d : ℕ, ((d : K) + 1) • θ (d + 1) = ∑ r ∈ Finset.range (d + 1),
        ((1 - q ^ (r + 1)) * (1 - t⁻¹ ^ (r + 1)) * (1 - (q⁻¹ * t) ^ (r + 1))) •
          (hallImage A (((r + 1 : ℕ) : ℤ) • p) * θ (d - r))) ∧
      ∀ (x y : ℤ × ℤ) (d : ℕ), 0 ≤ x.1 → 0 ≤ y.1 → deg x = 1 → IsEmptyTriangle x y →
        x + y = (d : ℤ) • p →
          ((1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t)) •
              (hallImage A y * hallImage A x - hallImage A x * hallImage A y) =
            (Int.sign (det x y) : K) • θ d := by
  have hne : ∀ {x : ℤ × ℤ}, deg x = 1 → x ≠ 0 := fun h e => by
    rw [e] at h
    exact absurd h (by decide)
  obtain ⟨θ, h0, h1, h2⟩ := exists_exponentialSeries q t ⟨p, hne hp⟩ hp
  have hu : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), u q t x ∈ nonnegative q t := fun x hx =>
    coe_nonnegativeU hq x hx ▸ (nonnegativeU q t x hx).2
  have hs : ∀ r : ℕ, 0 ≤ (scale ⟨p, hne hp⟩ (r + 1) r.succ_pos : ℤ × ℤ).1 := fun r =>
    mul_nonneg (by positivity) hp0
  have hmem : ∀ d, θ d ∈ nonnegative q t := fun d => by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    cases d with
    | zero => rw [h0]; exact one_mem _
    | succ d =>
      refine ((nonnegative q t).toSubmodule.smul_mem_iff
        (Nat.cast_add_one_ne_zero (R := K) d)).1 ?_
      rw [h1]
      exact Subalgebra.sum_mem _ fun r _ => Subalgebra.smul_mem _ (mul_mem (hu _ (hs r))
        (ih _ (by omega))) _
  refine ⟨fun d => A ⟨θ d, hmem d⟩, ?_, fun d => ?_, fun x y d hx hy hdeg he hxy => ?_⟩
  · rw [← map_one A]
    exact congrArg A (Subtype.ext h0)
  · have h3 : ∀ r : ℕ, hallImage A (((r + 1 : ℕ) : ℤ) • p) =
        A (nonnegativeU q t (scale ⟨p, hne hp⟩ (r + 1) r.succ_pos) (hs r)) := fun r =>
      hallImage_coe A (scale ⟨p, hne hp⟩ (r + 1) r.succ_pos) (hs r)
    simp only [h3, ← map_mul, ← map_smul, ← map_sum]
    refine congrArg A (Subtype.ext ?_)
    simp only [Subalgebra.coe_smul, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
      coe_nonnegativeU hq]
    exact h1 d
  · have hy0 : y ≠ 0 := fun e => he.1 (by simp [det, e])
    rw [show hallImage A x = _ from hallImage_coe A ⟨x, hne hdeg⟩ hx,
      show hallImage A y = _ from hallImage_coe A ⟨y, hy0⟩ hy]
    simp only [← map_mul, ← map_sub, ← map_smul]
    refine congrArg A (Subtype.ext ?_)
    simp only [Subalgebra.coe_smul, Subalgebra.coe_sub, Subalgebra.coe_mul, coe_nonnegativeU hq]
    exact h2 ⟨x, hne hdeg⟩ ⟨y, hy0⟩ d hdeg he hxy

/-- The image of the generator of a sum of two vectors of determinant `1`. -/
theorem hallImage_add (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (ht : t ≠ 1) (hqt : q ≠ t)
    (A : nonnegative q t →ₐ[K] E) {x y : ℤ × ℤ} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (h : det x y = 1) :
    hallImage A (x + y) = hallImage A y * hallImage A x - hallImage A x * hallImage A y := by
  have h1 : det (x + y) y = 1 := by
    rw [← h]
    simp only [det, Prod.fst_add, Prod.snd_add]
    ring
  obtain ⟨θ, h2, h3, h4⟩ := exists_raySeries hq A (deg_eq_one_of_natAbs_det (by rw [h1]; rfl))
    (add_nonneg hx hy)
  have h5 := h3 0
  have h6 := h4 x y 1 hx hy (deg_eq_one_of_natAbs_det (by rw [h]; rfl))
    (isEmptyTriangle_of_natAbs_det (by rw [h]; rfl)) (by simp)
  have hα : (1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 ?_)) (sub_ne_zero.2 ?_)
    · exact fun e => hq 1 one_pos (by rw [pow_one, ← e])
    · exact fun e => ht (inv_eq_one.1 e.symm)
    · rcases eq_or_ne q 0 with rfl | h0
      · simp
      · exact fun e => hqt (by field_simp at e; exact e)
  simp only [h, Int.sign_one, Int.cast_one, one_smul] at h6
  simp only [zero_add, Finset.sum_range_one, pow_one, Nat.cast_one, Nat.cast_zero, one_smul,
    Nat.sub_zero, h2, mul_one] at h5
  exact (IsUnit.mk0 _ hα).smul_left_cancel.1 (h5.symm.trans h6.symm)

end FurtherNotions.HilbertAction

end

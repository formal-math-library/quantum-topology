/-
The generators of the elliptic Hall algebra at the sum of a basis of the lattice.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.Generators
import Canon.Lemmas.FurtherTheory.EllipticHall.RepresentationExists

/-!
# Bases of the lattice

The generator of the sum of a basis of the lattice is a commutator, and every primitive vector of
the half plane is reached from the unit vectors by such sums.

## Main results

* `FurtherTheory.primitive_induction`: induction on the primitive vectors.
* `FurtherTheory.u_add`, `FurtherTheory.apply_add`: the commutator, and its operator.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall EllipticHall.HallAlgebra MvPolynomial

/-- Induction on the primitive vectors with non-negative first entry: from the unit vectors one
reaches all of them by adding the two vectors of a basis. -/
theorem primitive_induction {P : ℤ × ℤ → Prop} (h01 : P (0, 1)) (h01' : P (0, -1)) (h10 : P (1, 0))
    (hadd : ∀ x y : ℤ × ℤ, 0 ≤ x.1 → 0 ≤ y.1 → det x y = 1 → P x → P y → P (x + y)) (n : ℕ) (m : ℤ)
    (h : IsCoprime (n : ℤ) m) : P ((n : ℤ), m) := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · rw [Nat.cast_zero, isCoprime_zero_left, Int.isUnit_iff] at h
    obtain rfl | rfl := h
    · exact h01
    · exact h01'
  · rw [Nat.cast_one]
    induction m using Int.induction_on with
    | zero => exact h10
    | succ k ih' =>
      have := hadd (1, k) (0, 1) zero_le_one le_rfl (by simp [det]) (ih' isCoprime_one_left) h01
      simpa using this
    | pred k ih' =>
      have := hadd (0, -1) (1, -k) le_rfl zero_le_one (by simp [det]) h01' (ih' isCoprime_one_left)
      simpa [sub_eq_neg_add] using this
  · obtain ⟨a, b, hab⟩ := h
    have hn' : (0 : ℤ) < n := by omega
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg b hn'.ne')
    set k := -(a + b / n * m)
    have hd : (l : ℤ) * m - k * n = 1 := by
      have := Int.emod_add_mul_ediv b n
      rw [← hl]
      linear_combination m * this + hab
    have hln : l < n := by
      have := Int.emod_lt_of_pos b hn'
      omega
    have hl0 : l ≠ 0 := fun h0 => by
      rw [h0, Nat.cast_zero, zero_mul, zero_sub, ← neg_mul] at hd
      have := Int.eq_one_or_neg_one_of_mul_eq_one' hd
      omega
    have h1 := ih l hln k ⟨m, -n, by linear_combination hd⟩
    have h2 := ih (n - l) (by omega) (m - k) ⟨-k, l, by
      rw [Nat.cast_sub hln.le]
      linear_combination hd⟩
    rw [Nat.cast_sub hln.le] at h2
    have := hadd _ _ (Int.natCast_nonneg l) (by simp [hln.le]) (by
      simp only [det]
      linear_combination hd) h1 h2
    simpa using this

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The generator of the sum of a basis of the lattice is a commutator. -/
theorem u_add (hα : alpha q t 1 ≠ 0) {x y z : Index} (hd : det (x : ℤ × ℤ) y = 1)
    (hxy : (z : ℤ × ℤ) = x + y) :
    HallAlgebra.u q t z = HallAlgebra.u q t y * HallAlgebra.u q t x -
      HallAlgebra.u q t x * HallAlgebra.u q t y := by
  have hd' : (det (x : ℤ × ℤ) y).natAbs = 1 := by rw [hd]; rfl
  have hzd : deg (z : ℤ × ℤ) = 1 := deg_eq_one_of_natAbs_det (y := (y : ℤ × ℤ)) (by
    rw [← hd', hxy]
    congr 1
    simp only [det, Prod.fst_add, Prod.snd_add]
    ring)
  obtain ⟨θ, h0, hθ, hc⟩ := exists_exponentialSeries q t z hzd
  have e := hc x y 1 (deg_eq_one_of_natAbs_det hd') (isEmptyTriangle_of_natAbs_det hd')
    (by rw [← hxy, Nat.cast_one, one_smul])
  have e1 := hθ 0
  have hα' : (1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t) ≠ 0 := by simpa [alpha] using hα
  have hz : scale z 1 one_pos = z := Subtype.ext (one_smul ℤ _)
  simp only [Nat.cast_zero, zero_add, one_smul, Finset.range_one, Finset.sum_singleton, pow_one,
    h0, mul_one, hz] at e1
  rw [hd, Int.sign_one, Int.cast_one, one_smul, e1] at e
  exact (smul_right_injective _ hα' e).symm

variable {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- The operator of the sum of a basis of the lattice is a commutator. -/
theorem apply_add (hqt : AlgebraicIndependent ℚ ![q, t]) (h : IsMacdonaldRepresentation q⁻¹ t ρ)
    {x y z : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hy : 0 ≤ (y : ℤ × ℤ).1) (hz : 0 ≤ (z : ℤ × ℤ).1)
    (hd : det (x : ℤ × ℤ) y = 1) (hxy : (z : ℤ × ℤ) = x + y) (f : MvPolynomial ℕ K) :
    ρ (nonnegativeU q⁻¹ t z hz) f =
      ρ (nonnegativeU q⁻¹ t y hy) (ρ (nonnegativeU q⁻¹ t x hx) f) -
        ρ (nonnegativeU q⁻¹ t x hx) (ρ (nonnegativeU q⁻¹ t y hy) f) := by
  have e := u_add (alpha_ne_zero (algebraicIndependent_inv_left hqt) 1 one_pos) hd hxy
  rw [show nonnegativeU q⁻¹ t z hz = nonnegativeU q⁻¹ t y hy * nonnegativeU q⁻¹ t x hx -
      nonnegativeU q⁻¹ t x hx * nonnegativeU q⁻¹ t y hy from Subtype.ext <| by
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, HallAlgebra.coe_nonnegativeU h.not_root, e]]
  simp

end FurtherTheory

end

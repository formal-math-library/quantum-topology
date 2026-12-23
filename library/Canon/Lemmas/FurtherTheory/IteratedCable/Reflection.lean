/-
Reflected families of operators with the bracket at the inverse parameter.
-/
import Canon.Lemmas.EllipticHall.QuantumTorus
import Canon.Lemmas.SkeinStructure.EllipticHall.DegreeTwist
import Canon.Lemmas.SkeinStructure.Deformation.PrincipalPowerSum
import Canon.Lemmas.SkeinStructure.TorusSkein.Relations

/-!
# The reflection `(m, n) ↦ (m, -n)`

The reflection reverses the sign of the determinant, so it turns a family with the relations of
the triangles at `s⁻¹` into one with those at `s`; the principal specialisations at `(s², v⁻²)` and
at `(s⁻², v²)` differ by a monomial in each degree.

## Main definitions

* `FurtherTheory.IteratedCable.reflect`: the reflection of the lattice.

## Main results

* `FurtherTheory.IteratedCable.reflected_triangle`: the relations of the reflected family.
* `FurtherTheory.IteratedCable.principalSpecialization_inv`: the two specialisations.
-/

noncomputable section

namespace FurtherTheory.IteratedCable

open MvPolynomial EllipticHall SymmetricFunction SkeinStructure SkeinStructure.Deformation

/-- The reflection `(m, n) ↦ (m, -n)` of the lattice. -/
def reflect (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1, -x.2)

/-- The reflection is an involution. -/
@[simp]
theorem reflect_reflect (x : ℤ × ℤ) : reflect (reflect x) = x := by
  simp [reflect]

/-- The reflection is additive. -/
theorem reflect_add (x y : ℤ × ℤ) : reflect (x + y) = reflect x + reflect y := by
  simp [reflect]
  ring

/-- The reflection changes the sign of the determinant. -/
theorem det_reflect (x y : ℤ × ℤ) :
    EllipticHall.det (reflect x) (reflect y) = -EllipticHall.det x y := by
  simp [reflect, EllipticHall.det]
  ring

/-- The reflection keeps the degree. -/
@[simp]
theorem deg_reflect (x : ℤ × ℤ) : deg (reflect x) = deg x := by
  simp [reflect, deg]

/-- The reflection takes empty triangles to empty triangles. -/
theorem isEmptyTriangle_reflect {x y : ℤ × ℤ} (h : IsEmptyTriangle x y) :
    IsEmptyTriangle (reflect x) (reflect y) := by
  refine ⟨by rw [det_reflect]; exact neg_ne_zero.2 h.1, fun z hz => h.2 (reflect z) ?_⟩
  have h1 : EllipticHall.det (reflect z) (x + y) =
      -EllipticHall.det z (reflect x + reflect y) := by
    simp [reflect, EllipticHall.det]; ring
  have h2 : EllipticHall.det x (reflect z) = -EllipticHall.det (reflect x) z := by
    simp [reflect, EllipticHall.det]; ring
  rw [det_reflect] at hz
  obtain ⟨ha, hb, hc⟩ := hz
  rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

variable {K : Type*} [Field K]

/-- The balanced quantum integers do not change with the inversion of the parameter. -/
theorem qInt_inv (s : Kˣ) (n : ℕ) : QuantumGroup.qInt s⁻¹ n = QuantumGroup.qInt s n := by
  unfold QuantumGroup.qInt
  congr 1
  rw [Int.natAbs_natCast, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [inv_zpow']
  congr 2
  omega

/-- The difference at the inverse parameter. -/
theorem qDiff_inv (s : Kˣ) (n : ℤ) : qDiff s⁻¹ n = -qDiff s n := by
  simp [qDiff, inv_zpow']

/-- The reflected family `z ↦ -s^(2 z₁) U'_(reflect z)`: it has the relations of the triangles at
`s` when `U'` has them at `s⁻¹`. -/
theorem reflected_triangle {A : Type*} [Ring A] [Algebra K A] {s : Kˣ} {U' U : ℤ × ℤ → A}
    (hU : ∀ z, U z = (-((s ^ (2 * z.1) : Kˣ) : K)) • U' (reflect z))
    (htri : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 →
      U' y * U' x - U' x * U' y = ((Int.sign (EllipticHall.det x y) : K) *
        QuantumGroup.qInt s⁻¹ (deg (x + y) : ℤ) ^ 2) • U' (x + y))
    {x y : ℤ × ℤ} (hx : deg x = 1) (he : IsEmptyTriangle x y) (hx0 : 0 ≤ x.1) (hy0 : 0 ≤ y.1) :
    U y * U x - U x * U y = ((Int.sign (EllipticHall.det x y) : K) *
      QuantumGroup.qInt s (deg (x + y) : ℤ) ^ 2) • U (x + y) := by
  have h := htri (reflect x) (reflect y) (by rwa [deg_reflect]) (isEmptyTriangle_reflect he)
    hx0 hy0
  rw [det_reflect, ← reflect_add, deg_reflect, qInt_inv, Int.sign_neg] at h
  push_cast at h
  have hpow : ((s ^ (2 * (x + y).1) : Kˣ) : K) =
      ((s ^ (2 * x.1) : Kˣ) : K) * ((s ^ (2 * y.1) : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add, Prod.fst_add, mul_add]
  rw [hU, hU, hU, hpow, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (-((s ^ (2 * y.1) : Kˣ) : K)), neg_mul_neg, ← smul_sub, h, smul_smul, smul_smul]
  congr 1
  ring

variable [CharZero K]

/-- The principal specialisations at `(s², v⁻²)` and at `(s⁻², v²)` of a function of degree `d`
differ by the monomial `(v s)^(-2d)`. -/
theorem principalSpecialization_inv {s v : Kˣ} (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    {f : MvPolynomial ℕ K} {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d) :
    principalSpecialization ((((s⁻¹ : Kˣ) : K)) ^ 2)⁻¹ (((v⁻¹ : Kˣ) : K) ^ 2) f =
      ((((v * s)⁻¹ ^ 2) ^ d : Kˣ) : K) *
        principalSpecialization ((s : K) ^ 2)⁻¹ ((v : K) ^ 2) f := by
  have hpow : ∀ k, 0 < k → (s : K) ^ (2 * k) ≠ 1 := fun k hk e =>
    hs ((2 * k : ℕ) : ℤ) (by omega)
      (Units.ext (by rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one]; exact e))
  have ht : ∀ k, 0 < k → ((s : K) ^ 2)⁻¹ ^ k ≠ 1 := fun k hk e => hpow k hk (by
    rw [pow_mul]
    rwa [inv_pow, inv_eq_one] at e)
  have ht' : ∀ k, 0 < k → ((((s⁻¹ : Kˣ) : K)) ^ 2)⁻¹ ^ k ≠ 1 := fun k hk e => hpow k hk (by
    rw [pow_mul]
    simpa using e)
  have key : principalSpecialization ((((s⁻¹ : Kˣ) : K)) ^ 2)⁻¹ (((v⁻¹ : Kˣ) : K) ^ 2) =
      (principalSpecialization ((s : K) ^ 2)⁻¹ ((v : K) ^ 2)).comp
        (degreeTwist (((((v * s)⁻¹ ^ 2 : Kˣ)) : K))) := algHom_ext_powerSum fun k hk => by
    rw [AlgHom.comp_apply, degreeTwist_powerSum, map_smul, smul_eq_mul,
      principalSpecialization_powerSum _ _ ht k hk, principalSpecialization_powerSum _ _ ht' k hk]
    have hs0 := pow_ne_zero (2 * k) s.ne_zero
    have hv0 := pow_ne_zero (2 * k) v.ne_zero
    have h1 := hpow k hk
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul, mul_inv,
      mul_pow, inv_pow, inv_inv, ← pow_mul]
    field_simp [sub_ne_zero.2 h1, sub_ne_zero.2 (Ne.symm h1)]
    ring
  rw [key, AlgHom.comp_apply, degreeTwist_of_isWeightedHomogeneous _ hf, map_smul, smul_eq_mul,
    Units.val_pow_eq_pow_val ((v * s)⁻¹ ^ 2) d]

end FurtherTheory.IteratedCable

end

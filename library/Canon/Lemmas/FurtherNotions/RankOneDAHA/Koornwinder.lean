/-
Relations of Koornwinder's type in an algebra with a reflection and a Hecke operator.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Koornwinder's relations

An algebra with an involution `s`, a unit `X` with `s X = X⁻¹ s` and an element `T` with
`T² = τ T + 1` and `T X = q⁻² X⁻¹ T + τ X + q⁻¹ κ` has, between two copies of `e = (1 + s) / 2`, the
relations of the rank-one spherical algebra with parameters `τ = t₁ - t₁⁻¹`, `κ = t₂ - t₂⁻¹`.

## Main results

* `FurtherNotions.RankOneDAHA.koornwinder_relations`: the relations for the element `w`.
* `FurtherNotions.RankOneDAHA.koornwinder_presentation`: the relations in Koornwinder's form.
-/

namespace FurtherNotions.RankOneDAHA

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- `(1 + s) / 2` is idempotent, and `s` fixes it from both sides. -/
theorem idempotent_of_involution {h : R} (hh : h + h = 1) {s e : A} (hss : s * s = 1)
    (he : e = h • (1 + s)) : s * e = e ∧ e * s = e ∧ e * e = e := by
  have hse : s * e = e := by rw [he, mul_smul_comm, mul_add, hss, mul_one, add_comm]
  refine ⟨hse, by rw [he, smul_mul_assoc, add_mul, hss, one_mul, add_comm], ?_⟩
  nth_rw 1 [he]
  rw [smul_mul_assoc, add_mul, one_mul, hse, ← two_smul R, smul_smul, mul_two, hh, one_smul]

/-- `X + X⁻¹` commutes with `(1 + s) / 2`. -/
theorem commute_of_reflection {h : R} {s X Xi e : A} (hsX : s * X = Xi * s) (hsXi : s * Xi = X * s)
    (he : e = h • (1 + s)) : (X + Xi) * e = e * (X + Xi) := by
  rw [he, mul_smul_comm, smul_mul_assoc, mul_add, mul_one, add_mul, add_mul 1 s, one_mul,
    mul_add s, hsX, hsXi, add_comm (X * s)]

/-- The reflection inverts `X⁻¹` as well. -/
theorem reflection_mul_inverse {s X Xi : A} (hss : s * s = 1) (hsX : s * X = Xi * s) :
    s * Xi = X * s := by
  have h1 := congrArg (fun z => s * z * s) hsX
  simp only [← mul_assoc, hss, one_mul] at h1
  rw [mul_assoc (s * Xi), hss, mul_one] at h1
  exact h1.symm

/-- Between two copies of `(1 + s) / 2` the elements `X` and `X⁻¹` agree. -/
theorem add_inverse_mul_eq {h : R} (hh : h + h = 1) {s X Xi e : A} (hss : s * s = 1)
    (hsX : s * X = Xi * s) (he : e = h • (1 + s)) :
    e * X * e = e * Xi * e ∧ (X + Xi) * e = (2 : R) • (e * Xi * e) := by
  obtain ⟨hse, hes, hee⟩ := idempotent_of_involution hh hss he
  have hXe : e * X * e = e * Xi * e := by
    have h1 : e * (s * X) * e = e * (Xi * s) * e := by rw [hsX]
    rwa [← mul_assoc, hes, ← mul_assoc, mul_assoc (e * Xi), hse] at h1
  refine ⟨hXe, ?_⟩
  nth_rw 1 [← hee]
  rw [← mul_assoc, commute_of_reflection hsX (reflection_mul_inverse hss hsX) he, mul_add, add_mul,
    hXe, two_smul]

/-- The four relations between `x = (X + X⁻¹) e`, `y = 2 e T e - τ e` and `w = 2 q⁻¹ e X⁻¹ T e`. -/
theorem koornwinder_relations (q : Rˣ) {h τ κ : R} (hh : h + h = 1) {s X Xi T : A} (hss : s * s = 1)
    (hX : X * Xi = 1) (hXi : Xi * X = 1) (hsX : s * X = Xi * s) (hTT : T * T = τ • T + 1)
    (hTX : T * X = ((q⁻¹ : Rˣ) : R) ^ 2 • (Xi * T) + τ • X + (((q⁻¹ : Rˣ) : R) * κ) • (1 : A))
    {e x y w : A} (he : e = h • (1 + s)) (hx : x = (X + Xi) * e)
    (hy : y = (2 : R) • (e * T * e) - τ • e)
    (hw : w = (2 * ((q⁻¹ : Rˣ) : R)) • (e * (Xi * T) * e)) :
    (q : R) • (x * y) - ((q⁻¹ : Rˣ) : R) • (y * x) =
        ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • w + (2 * κ * (1 - ((q⁻¹ : Rˣ) : R) ^ 2)) • e ∧
      (q : R) • (y * w) - ((q⁻¹ : Rˣ) : R) • (w * y) =
        ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • x -
          (κ * ((q : R) - ((q⁻¹ : Rˣ) : R))) • (y + τ • e) ∧
      (q : R) • (w * x) - ((q⁻¹ : Rˣ) : R) • (x * w) =
        ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • y -
          (κ * ((q : R) - ((q⁻¹ : Rˣ) : R))) • x -
            (τ * ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ 2) • e ∧
      (q : R) ^ 2 • (x * x) + ((q⁻¹ : Rˣ) : R) ^ 2 • (y * y) + (q : R) ^ 2 • (w * w) -
          (q : R) • (x * (y * w)) =
        (2 * (q : R) ^ 2 + 2 * ((q⁻¹ : Rˣ) : R) ^ 2 + τ ^ 2) • e +
          ((1 - ((q⁻¹ : Rˣ) : R) ^ 2) * τ) • y + ((q : R) * κ * τ) • x +
            ((q : R) * κ) • (x * y) - ((1 + (q : R) ^ 2) * κ) • w := by
  have hQP : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  generalize (q : R) = Q at *
  generalize ((q⁻¹ : Rˣ) : R) = P at *
  have hsXi := reflection_mul_inverse hss hsX
  obtain ⟨hse, hes, hee⟩ := idempotent_of_involution hh hss he
  -- the product `T X⁻¹`
  have hTXi : T * Xi = Q ^ 2 • (X * T) - (Q ^ 2 * τ) • X - (Q * κ) • (1 : A) := by
    have h1 := congrArg (fun z => X * z * Xi) hTX
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hX] at h1
    rw [← mul_assoc X Xi, hX, one_mul, mul_assoc X (T * X), mul_assoc T, hX, mul_one, mul_assoc X X,
      hX, mul_one] at h1
    rw [h1]
    match_scalars
    · linear_combination -(Q * P + 1) * hQP
    · ring
    · linear_combination - Q * κ * hQP
  -- `X + X⁻¹` and `L = s T + T s - τ s` commute with `e`
  obtain ⟨L, hL⟩ : ∃ L, L = s * T + T * s - τ • s := ⟨_, rfl⟩
  have hp := commute_of_reflection hsX hsXi he
  have hLe : L * e = e * L := by
    rw [he, hL, mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      hss, ← mul_assoc, smul_add]
    rw [mul_assoc T, hss, mul_one]
    abel
  have hyL : y = L * e := by
    have h1 : e * L * e = L * e := by rw [← hLe, mul_assoc, hee]
    rw [← h1, hy, hL]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hes]
    rw [mul_assoc (e * T), hse, hee, two_smul]
  have hc : ∀ {u z : A}, u * e = e * u → u * e * (e * z * e) = e * (u * z) * e ∧
      e * z * e * (u * e) = e * (z * u) * e := fun {u z} hu => by
    constructor
    · rw [mul_assoc e z, ← mul_assoc (u * e), mul_assoc u, hee, hu]
      simp only [mul_assoc]
    · rw [hu, ← mul_assoc, mul_assoc (e * z), hee, mul_assoc (e * z), ← hu]
      simp only [mul_assoc]
  -- the products between two copies of `e`
  have hex : e * ((X + Xi) * e) = (X + Xi) * e := by rw [← mul_assoc, ← hp, mul_assoc, hee]
  obtain ⟨hXe, hx2⟩ := add_inverse_mul_eq hh hss hsX he
  rw [← hx] at hx2
  have hxy : x * y = (2 : R) • (e * ((X + Xi) * T) * e) - τ • x := by
    rw [hy, mul_sub, mul_smul_comm, mul_smul_comm, hx, (hc hp).1, mul_assoc _ e e, hee]
  have hyw : y * w = (2 * P) • (e * (L * (Xi * T)) * e) := by
    rw [hyL, hw, mul_smul_comm, (hc hLe).1]
  have hLXT : L * (Xi * T) = Q ^ 2 • (Xi * s) - (Q * κ) • (s * T) + P ^ 2 • (Xi * T * s * T) +
      (P * κ) • (s * T) := by
    have h5 : s * T * (Xi * T) = Q ^ 2 • (Xi * s) - (Q * κ) • (s * T) := by
      rw [mul_assoc, ← mul_assoc T, hTXi]
      simp only [sub_mul, smul_mul_assoc, mul_assoc, hTT, mul_add, mul_smul_comm, mul_one, one_mul,
        mul_sub, ← hsX]
      match_scalars <;> ring
    have h6 : T * s * (Xi * T) = P ^ 2 • (Xi * T * s * T) + τ • (X * s * T) +
        (P * κ) • (s * T) := by
      rw [mul_assoc, ← mul_assoc s, hsXi, mul_assoc X, ← mul_assoc, hTX]
      simp only [add_mul, smul_mul_assoc, one_mul, ← mul_assoc]
    rw [hL, sub_mul, add_mul, h5, h6, smul_mul_assoc, ← mul_assoc s, hsXi]
    abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 : y * x = (2 : R) • (e * (T * (X + Xi)) * e) - τ • x := by
      rw [hy, sub_mul, smul_mul_assoc, smul_mul_assoc, hx, (hc hp).2, hex]
    rw [hxy, h2, hw, hx2, mul_add T, hTX, hTXi]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hXe, hee]
    match_scalars
    · linear_combination -2 * Q * hQP
    · linear_combination -2 * Q * hQP
    · linear_combination 2 * τ * Q * hQP
    · linear_combination 2 * κ * hQP
  · have h2 : w * y = (2 * P) • (e * (Xi * T * L) * e) := by
      rw [hyL, hw, smul_mul_assoc, (hc hLe).2]
    have h4 : Xi * T * L = Xi * T * s * T + Xi * s := by
      rw [hL, mul_sub, mul_add, ← mul_assoc (Xi * T) T, mul_assoc Xi T T, hTT, mul_smul_comm]
      simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
      abel
    rw [hyw, h2, hLXT, h4, hx2, hy]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hes]
    rw [mul_assoc (e * Xi) s e, hse]
    match_scalars
    · linear_combination 2 * Q ^ 2 * hQP
    · linear_combination -2 * κ * (Q - P) * hQP
    · linear_combination 2 * P ^ 2 * hQP
    · ring
  · have h1 : w * x = (2 * P) • (e * (Xi * T * (X + Xi)) * e) := by
      rw [hx, hw, smul_mul_assoc, (hc hp).2]
    have h2 : x * w = (2 * P) • (e * ((X + Xi) * (Xi * T)) * e) := by
      rw [hx, hw, mul_smul_comm, (hc hp).1]
    rw [h1, h2, mul_assoc Xi T, mul_add T, hTX, hTXi, add_mul X, ← mul_assoc X, hX, one_mul, hx2,
      hy]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hXi,
      mul_one, one_mul, hee]
    match_scalars
    · linear_combination 2 * P ^ 2 * hQP
    · linear_combination -2 * Q ^ 2 * τ * hQP
    · linear_combination -2 * κ * (Q - P) * hQP
    · linear_combination 2 * Q ^ 2 * hQP
  · have h1 : x * x = (2 : R) • (e * ((X + Xi) * Xi) * e) := by
      nth_rw 2 [hx2]
      rw [mul_smul_comm, hx, (hc hp).1]
    have h2 : y * y = (2 : R) • (e * (L * T) * e) - τ • y := by
      nth_rw 2 [hy]
      rw [mul_sub, mul_smul_comm, mul_smul_comm, hyL, (hc hLe).1, mul_assoc L, hee]
    have h3 : L * T = s + T * s * T := by
      rw [hL, sub_mul, add_mul, mul_assoc s T, hTT, mul_add, mul_smul_comm, smul_mul_assoc, mul_one]
      abel
    have h4 : w * w = (2 * P ^ 2) • (e * (Xi * T * (Xi * T)) * e +
        e * (Xi * T * s * (Xi * T)) * e) := by
      have h5 : ∀ u v : A, u * e * v = h • (u * v + u * s * v) := fun u v => by
        rw [he, mul_smul_comm, smul_mul_assoc, mul_add, mul_one, add_mul]
      have h6 : e * (Xi * T) * e * (e * (Xi * T) * e) =
          h • (e * (Xi * T * (Xi * T)) * e + e * (Xi * T * s * (Xi * T)) * e) := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc _ e e, hee, h5, smul_mul_assoc, add_mul]
        simp only [mul_assoc]
      rw [hw, smul_mul_smul_comm, h6, smul_smul]
      congr 1
      linear_combination 2 * P ^ 2 * hh
    have h6 : Xi * T * (Xi * T) = Q ^ 2 • (1 : A) - (Q * κ) • (Xi * T) := by
      rw [mul_assoc, ← mul_assoc T, hTXi]
      simp only [sub_mul, smul_mul_assoc, mul_assoc, hTT, mul_add, mul_smul_comm, mul_one, one_mul,
        mul_sub, ← mul_assoc Xi X, hXi]
      match_scalars <;> ring
    have h7 : Xi * T * s * (Xi * T) =
        P ^ 2 • (Xi * Xi * T * s * T) + τ • (s * T) + (P * κ) • (Xi * s * T) := by
      rw [mul_assoc (Xi * T), ← mul_assoc s, hsXi, mul_assoc X, ← mul_assoc, mul_assoc Xi T, hTX]
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, ← mul_assoc, hXi,
        one_mul]
    have h8 : x * (y * w) = (2 * P) • (e * ((X + Xi) * (L * (Xi * T))) * e) := by
      rw [hyw, mul_smul_comm, hx, (hc hp).1]
    have hXs : e * X * s = e * Xi := by rw [mul_assoc, ← hsXi, ← mul_assoc, hes]
    have hXis : e * Xi * s = e * X := by rw [mul_assoc, ← hsX, ← mul_assoc, hes]
    rw [h1, h2, h4, h8, hxy, h3, h6, h7, hLXT, hx2, hy, hw]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hes,
      hXs, hXis, hX, mul_one, hee]
    rw [mul_assoc (e * Xi * Xi) s e, hse]
    match_scalars
    · linear_combination 2 * P * Q ^ 3 * hQP
    · linear_combination -2 * Q ^ 2 * hQP
    · linear_combination -2 * P ^ 2 * hQP
    · linear_combination 2 * τ * (Q * P + 1) * hQP
    · linear_combination (-2 * Q * κ * (Q * P - 1) - 2 * P * κ) * hQP
    · linear_combination 2 * Q * P ^ 3 * hQP
    · linear_combination (2 * Q * P ^ 2 * κ + 2 * Q * κ) * hQP
    · ring

/-- **Koornwinder's presentation.** For `(q + q⁻¹) B = κ (q - q⁻¹)` and `z = w + (κ - B) e` the
elements `x`, `y`, `z` satisfy the four relations of the spherical algebra, with
`D₀ = τ (q - q⁻¹)`, `D₁ = τ κ` and `Q₀ = 2 (q² + q⁻²) + τ² + κ² + B²`. -/
theorem koornwinder_presentation (q : Rˣ) {h τ κ B : R} (hh : h + h = 1) {s X Xi T : A}
    (hss : s * s = 1) (hX : X * Xi = 1) (hXi : Xi * X = 1) (hsX : s * X = Xi * s)
    (hTT : T * T = τ • T + 1)
    (hTX : T * X = ((q⁻¹ : Rˣ) : R) ^ 2 • (Xi * T) + τ • X + (((q⁻¹ : Rˣ) : R) * κ) • (1 : A))
    (hB : ((q : R) + ((q⁻¹ : Rˣ) : R)) * B = κ * ((q : R) - ((q⁻¹ : Rˣ) : R)))
    {e x y z : A} (he : e = h • (1 + s)) (hx : x = (X + Xi) * e)
    (hy : y = (2 : R) • (e * T * e) - τ • e)
    (hz : z = (2 * ((q⁻¹ : Rˣ) : R)) • (e * (Xi * T) * e) + (κ - B) • e) :
    (q : R) • (x * y) - ((q⁻¹ : Rˣ) : R) • (y * x) =
        ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • z ∧
      (q : R) • (y * z) - ((q⁻¹ : Rˣ) : R) • (z * y) =
        ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • x - (((q : R) - ((q⁻¹ : Rˣ) : R)) * B) • y -
          (((q : R) - ((q⁻¹ : Rˣ) : R)) * (τ * κ)) • e ∧
      (q : R) • (z * x) - ((q⁻¹ : Rˣ) : R) • (x * z) =
        ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • y - (((q : R) - ((q⁻¹ : Rˣ) : R)) * B) • x -
          (((q : R) - ((q⁻¹ : Rˣ) : R)) * (τ * ((q : R) - ((q⁻¹ : Rˣ) : R)))) • e ∧
      (q : R) ^ 2 • (x * x) + ((q⁻¹ : Rˣ) : R) ^ 2 • (y * y) + (q : R) ^ 2 • (z * z) -
          (q : R) • (x * (y * z)) =
        (2 * ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2) + τ ^ 2 + κ ^ 2 + B ^ 2) • e +
          ((q : R) * (τ * κ)) • x +
          (((q⁻¹ : Rˣ) : R) * (τ * ((q : R) - ((q⁻¹ : Rˣ) : R)))) • y +
            ((q : R) * B) • (x * y - ((q : R) - ((q⁻¹ : Rˣ) : R)) • z) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (2 * ((q⁻¹ : Rˣ) : R)) • (e * (Xi * T) * e) := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := koornwinder_relations q hh hss hX hXi hsX hTT hTX he hx hy hw
  obtain ⟨-, -, hee⟩ := idempotent_of_involution hh hss he
  have hye : y * e = y ∧ e * y = y := by
    rw [hy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      mul_assoc (e * T), hee, ← mul_assoc e (e * T), ← mul_assoc e e, hee]
    exact ⟨rfl, rfl⟩
  have hwe : w * e = w ∧ e * w = w := by
    rw [hw, smul_mul_assoc, mul_smul_comm, mul_assoc (e * _), hee, ← mul_assoc e (e * _),
      ← mul_assoc e e, hee]
    exact ⟨rfl, rfl⟩
  have hxe : x * e = x ∧ e * x = x := by
    rw [hx, mul_assoc, hee, ← mul_assoc,
      ← commute_of_reflection hsX (reflection_mul_inverse hss hsX) he, mul_assoc, hee]
    exact ⟨rfl, rfl⟩
  rw [← hw] at hz
  have hQP : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  generalize (q : R) = Q at *
  generalize ((q⁻¹ : Rˣ) : R) = P at *
  have hyz : y * z = y * w + (κ - B) • y := by rw [hz, mul_add, mul_smul_comm, hye.1]
  have hzy : z * y = w * y + (κ - B) • y := by rw [hz, add_mul, smul_mul_assoc, hye.2]
  have hzx : z * x = w * x + (κ - B) • x := by rw [hz, add_mul, smul_mul_assoc, hxe.2]
  have hxz : x * z = x * w + (κ - B) • x := by rw [hz, mul_add, mul_smul_comm, hxe.1]
  have hzz : z * z = w * w + (2 * (κ - B)) • w + (κ - B) ^ 2 • e := by
    rw [hz, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, hwe.1, hwe.2, hee]
    module
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hz, smul_add, smul_smul]
    congr 2
    linear_combination (Q - P) * hB - 2 * κ * hQP
  · rw [hyz, hzy]
    linear_combination (norm := module) h2
  · rw [hzx, hxz]
    linear_combination (norm := module) h3
  · rw [hzz, hyz, mul_add, mul_smul_comm]
    have h5 := congrArg (· + ((2 * Q ^ 2 * (κ - B)) • w + (Q ^ 2 * (κ - B) ^ 2) • e -
      (Q * (κ - B)) • (x * y))) h4
    refine Eq.trans ?_ (h5.trans ?_)
    · module
    rw [hz]
    match_scalars
    · linear_combination -κ * Q * hB + (κ ^ 2 + B ^ 2) * hQP
    · linear_combination -τ * hQP
    · ring
    · ring
    · linear_combination -Q * hB + κ * hQP

end FurtherNotions.RankOneDAHA

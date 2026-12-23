/-
Representations of the localised quantum Weyl algebra of rank one.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Representations of the localised quantum Weyl algebra of rank one

Let `d x = q² x d + q` on a finite-dimensional space with `1 + (q - q⁻¹) x d` invertible, for a
primitive root of unity `q` of odd order `ℓ`.  Then the powers of `x` or of `d` take an eigenvector
of this operator to eigenvectors for `ℓ` different eigenvalues.
-/

namespace FurtherTheory.QuiverAzumaya

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The eigenvalues of the images of an eigenvector under the powers of an operator that commutes
up to a scalar. -/
theorem apply_pow_apply {ω : k} {x y : Module.End k V} (hxy : y * x = ω • (x * y)) {v : V} {r : k}
    (hv : y v = r • v) (i : ℕ) : y ((x ^ i) v) = (r * ω ^ i) • (x ^ i) v := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply, hxy, LinearMap.smul_apply,
      Module.End.mul_apply, ih, map_smul, smul_smul, pow_succ]
    congr 1
    ring

/-- If the images are not zero for the exponents below the order of the scalar, the dimension is at
least this order. -/
theorem le_finrank_of_pow_apply_ne_zero [FiniteDimensional k V] {ω : k} {ℓ : ℕ}
    (hω : IsPrimitiveRoot ω ℓ) {x y : Module.End k V} (hxy : y * x = ω • (x * y)) {v : V} {r : k}
    (hr : r ≠ 0) (hv : y v = r • v) (hx : ∀ i < ℓ, (x ^ i) v ≠ 0) : ℓ ≤ Module.finrank k V := by
  have hinj : Function.Injective fun i : Fin ℓ => r * ω ^ (i : ℕ) := fun i j hij =>
    Fin.ext (hω.pow_inj i.2 j.2 (mul_left_cancel₀ hr hij))
  have h := Module.End.eigenvectors_linearIndependent' y _ hinj (fun i : Fin ℓ => (x ^ (i : ℕ)) v)
    fun i => ⟨Module.End.mem_eigenspace_iff.2 (apply_pow_apply hxy hv i), hx i i.2⟩
  simpa using h.fintype_card_le_finrank

/-- **Representations of the localised quantum Weyl algebra of rank one** have dimension at least
the order of the root of unity. -/
theorem le_finrank_of_rankOne [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V] {q : kˣ}
    {ℓ : ℕ} (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) {x d : Module.End k V}
    (h : (↑q⁻¹ : k) • (d * x) = (q : k) • (x * d) + 1)
    (hu : IsUnit (1 + ((q : k) - ↑q⁻¹) • (x * d))) : ℓ ≤ Module.finrank k V := by
  set ω : k := (q : k) ^ 2 with hω
  have hωℓ : IsPrimitiveRoot ω ℓ := hq.pow_of_coprime 2 hℓ.coprime_two_left
  have hω0 : ω ≠ 0 := pow_ne_zero 2 q.ne_zero
  set c : k := (q : k) - ↑q⁻¹ with hc
  have hcq : c * q = ω - 1 := by rw [hc, sub_mul, Units.inv_mul, hω]; ring
  have hdx : d * x = ω • (x * d) + (q : k) • 1 := by
    have e := congrArg ((q : k) • ·) h
    simp only [smul_smul, Units.mul_inv, one_smul, smul_add] at e
    rw [e, hω, sq]
  set y : Module.End k V := 1 + c • (x * d) with hy
  have hyx : y * x = ω • (x * y) := by
    rw [hy, add_mul, one_mul, smul_mul_assoc, mul_assoc, hdx, mul_add, mul_add, mul_one,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
    linear_combination (norm := module) hcq • x
  have hyd : y * d = ω⁻¹ • (d * y) := by
    have e : d * y = ω • (y * d) := by
      rw [hy, mul_add, mul_one, mul_smul_comm, ← mul_assoc, hdx, add_mul, add_mul, one_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul]
      linear_combination (norm := module) hcq • d
    rw [e, smul_smul, inv_mul_cancel₀ hω0, one_smul]
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue y
  obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
  have hinj : Function.Injective y := ((Module.End.isUnit_iff y).1 hu).injective
  have hr0 : r ≠ 0 := by
    rintro rfl
    refine hv.2 (hinj ?_)
    rw [hv.apply_eq_smul, zero_smul, map_zero]
  by_cases hx : ∀ i < ℓ, (x ^ i) v ≠ 0
  · exact le_finrank_of_pow_apply_ne_zero hωℓ hyx hr0 hv.apply_eq_smul hx
  push Not at hx
  obtain ⟨w, hw, hxw⟩ : ∃ w, w ≠ 0 ∧ x w = 0 := by
    obtain ⟨i, -, hi⟩ := hx
    induction i with
    | zero => exact absurd hi hv.2
    | succ i ih =>
      by_cases h0 : (x ^ i) v = 0
      · exact ih h0
      · exact ⟨_, h0, by rw [← Module.End.mul_apply, ← pow_succ', hi]⟩
  have hyw : y w = ω⁻¹ • w := by
    have e := LinearMap.congr_fun hdx w
    rw [Module.End.mul_apply, hxw, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Module.End.one_apply] at e
    have e' : ω • y w = w := by
      rw [hy, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
      linear_combination (norm := module) (-c) • e - hcq • w
    rw [← e', smul_smul, inv_mul_cancel₀ hω0, one_smul, e']
  refine le_finrank_of_pow_apply_ne_zero hωℓ.inv hyd (inv_ne_zero hω0) hyw fun i hi => ?_
  induction i with
  | zero => exact hw
  | succ i ih =>
    intro h0
    have h1 := apply_pow_apply hyd hyw i
    have h2 : y ((d ^ i) w) = (d ^ i) w := by
      rw [hy, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply,
        ← Module.End.mul_apply d, ← pow_succ', h0, map_zero, smul_zero, add_zero]
    have h3 : (ω⁻¹ * ω⁻¹ ^ i - 1) • (d ^ i) w = 0 := by rw [sub_smul, one_smul, ← h1, h2, sub_self]
    rw [← pow_succ'] at h3
    exact hωℓ.inv.pow_ne_one_of_pos_of_lt i.succ_ne_zero hi
      (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (ih (by omega))))

end FurtherTheory.QuiverAzumaya

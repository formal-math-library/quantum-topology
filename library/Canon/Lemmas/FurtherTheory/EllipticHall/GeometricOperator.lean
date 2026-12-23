/-
The elliptic Hall algebra on the K-theory of the Hilbert schemes and the exchange of the axes.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.FixedPointSymmetry
import Canon.Lemmas.FurtherTheory.EllipticHall.LatticeBasis

/-!
# The operators on the K-theory of the Hilbert schemes

The operators of the vectors of the half plane, conjugated by the plethysm, are diagonal on the
modified Macdonald functions for the vertical vectors.  Those of the primitive vectors are symmetric
in the two characters of the torus up to a monomial.

## Main definitions

* `FurtherTheory.geometricOperator ρ x`: the conjugate of the generator of `x`.

## Main results

* `FurtherTheory.geometricOperator_vertical`: the eigenvalues of the vertical operators.
* `FurtherTheory.geometricOperator_symm`: the exchange of `q` and `t`.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall EllipticHall.HallAlgebra MvPolynomial SkeinStructure SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}
  {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- The operator `φ u_x φ⁻¹` of a representation, where `φ` is `p_k ↦ p_k / (1 - t^(-k))`. -/
def geometricOperator (ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)) (x : Index)
    (hx : 0 ≤ (x : ℤ × ℤ).1) : Module.End K (MvPolynomial ℕ K) :=
  (powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹).toLinearMap ∘ₗ ρ (nonnegativeU q⁻¹ t x hx) ∘ₗ
    (powerSumScaling fun k => 1 - t⁻¹ ^ k).toLinearMap

/-- The conjugate on the image of the plethysm. -/
theorem geometricOperator_apply (hqt : AlgebraicIndependent ℚ ![q, t]) (x : Index)
    (hx : 0 ≤ (x : ℤ × ℤ).1) (f : MvPolynomial ℕ K) :
    geometricOperator ρ x hx (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) f) =
      powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (ρ (nonnegativeU q⁻¹ t x hx) f) := by
  rw [geometricOperator, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, powerSumScaling_inverse fun k hk =>
      mul_inv_cancel₀ (one_sub_inv_pow_ne_zero hqt k hk)]

/-- The conjugate of the generator of the sum of a basis is a commutator. -/
theorem geometricOperator_add (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {x y z : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hy : 0 ≤ (y : ℤ × ℤ).1) (hz : 0 ≤ (z : ℤ × ℤ).1) (hd : det (x : ℤ × ℤ) y = 1)
    (hxy : (z : ℤ × ℤ) = x + y) :
    geometricOperator ρ z hz = geometricOperator ρ y hy * geometricOperator ρ x hx -
      geometricOperator ρ x hx * geometricOperator ρ y hy := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨f, rfl⟩ := (powerSumScaling_bijective hqt).2 f
  simp only [LinearMap.sub_apply, Module.End.mul_apply, geometricOperator_apply hqt,
    apply_add hqt h hx hy hz hd hxy, map_sub]

/-- The horizontal operator multiplies by a multiple of `p₁`. -/
theorem geometricOperator_horizontal (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hx1 : (x : ℤ × ℤ) = (1, 0)) (f : MvPolynomial ℕ K) :
    ((q - 1) * (1 - t⁻¹)) • geometricOperator ρ x hx f = powerSum K 1 * f := by
  obtain ⟨f, rfl⟩ := (powerSumScaling_bijective hqt).2 f
  have e := h.horizontal x hx hx1 f
  rw [inv_inv] at e
  have h1 : 1 - t⁻¹ ≠ 0 := by simpa using one_sub_inv_pow_ne_zero hqt 1 one_pos
  rw [geometricOperator_apply hqt, mul_comm, mul_smul, ← map_smul, e, map_mul,
    powerSumScaling_powerSum, zero_add, pow_one, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ h1, one_smul]

/-- The vertical operators are diagonal on the modified Macdonald functions. -/
theorem geometricOperator_vertical (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) {k : ℤ}
    (hxk : (x : ℤ × ℤ) = (0, k)) {μ : YoungDiagram} {H : MvPolynomial ℕ K}
    (hH : IsModifiedMacdonald q t μ H) :
    geometricOperator ρ x hx H =
      ((Int.sign k : K) * ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ k) • H := by
  obtain ⟨P, hP, rfl⟩ := hH
  have hP' : IsMacdonaldFunction q⁻¹ t μ P := by
    have := SkeinStructure.Macdonald.isMacdonaldFunction_inv (hqt.ne_zero 0)
      (inv_ne_zero (hqt.ne_zero 1)) hP
    rwa [inv_inv] at this
  rw [map_smul, geometricOperator_apply hqt, h.vertical k x hx hxk μ P hP', map_smul, smul_comm]
  simp [verticalEigenvalue]

/-- **The exchange of the axes**: the operators of a primitive vector for `(q, t)` and `(t, q)`
differ by a monomial. -/
theorem geometricOperator_symm (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ)
    {ρ' : nonnegative t⁻¹ q →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h' : IsMacdonaldRepresentation t⁻¹ q ρ') {n : ℕ} {m : ℤ} (hco : IsCoprime (n : ℤ) m)
    {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hxn : (x : ℤ × ℤ) = ((n : ℤ), m)) :
    q ^ n • geometricOperator ρ x hx = t ^ n • geometricOperator ρ' x hx := by
  have hqt' := algebraicIndependent_swap hqt
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  -- the vertical operators
  have hv : ∀ (k : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (0, k) →
      geometricOperator ρ x hx = geometricOperator ρ' x hx := fun k x hx hxk => by
    obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
    refine B.ext fun μ => ?_
    have hH := (hB μ _).2 rfl
    rw [geometricOperator_vertical hqt h hx hxk hH, geometricOperator_vertical hqt' h' hx hxk
      (isModifiedMacdonald_transpose hqt hH), cells_transpose, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      mul_comm (t ^ _)]
  have key : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = ((n : ℤ), m) →
      q ^ (n : ℤ) • geometricOperator ρ x hx = t ^ (n : ℤ) • geometricOperator ρ' x hx := by
    refine primitive_induction (P := fun v => ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1),
      (x : ℤ × ℤ) = v → q ^ v.1 • geometricOperator ρ x hx =
        t ^ v.1 • geometricOperator ρ' x hx) (fun x hx hx1 => ?_) (fun x hx hx1 => ?_)
      (fun x hx hx1 => ?_) (fun v w hv1 hw1 hd hv hw x hx hxe => ?_) n m hco
    · rw [zpow_zero, zpow_zero, one_smul, one_smul, hv 1 x hx hx1]
    · rw [zpow_zero, zpow_zero, one_smul, one_smul, hv (-1) x hx hx1]
    · refine LinearMap.ext fun f => ?_
      have e := geometricOperator_horizontal hqt h hx hx1 f
      have e' := geometricOperator_horizontal hqt' h' hx hx1 f
      have hc : (q - 1) * (1 - t⁻¹) * t = q * ((t - 1) * (1 - q⁻¹)) := by field
      have hc0 : (q - 1) * (1 - t⁻¹) ≠ 0 := by
        have h1 : 1 - q⁻¹ ≠ 0 := by simpa using one_sub_inv_pow_ne_zero hqt' 1 one_pos
        have h2 : 1 - t⁻¹ ≠ 0 := by simpa using one_sub_inv_pow_ne_zero hqt 1 one_pos
        exact mul_ne_zero (fun h0 => h1 (by rw [sub_eq_zero.1 h0, inv_one, sub_self])) h2
      refine smul_right_injective _ hc0 ?_
      show _ • (q ^ (1 : ℤ) • geometricOperator ρ x hx) f =
        _ • (t ^ (1 : ℤ) • geometricOperator ρ' x hx) f
      rw [LinearMap.smul_apply, LinearMap.smul_apply, zpow_one, zpow_one, smul_comm, e, smul_smul,
        hc, mul_smul, e']
    · have hv0 : v ≠ 0 := fun h0 => by simp [h0, det] at hd
      have hw0 : w ≠ 0 := fun h0 => by simp [h0, det] at hd
      have e1 := hv ⟨v, hv0⟩ hv1 rfl
      have e2 := hw ⟨w, hw0⟩ hw1 rfl
      have hs : ∀ (a b : K) (S T : Module.End K (MvPolynomial ℕ K)),
          (a * b) • (T * S - S * T) = b • T * a • S - a • S * b • T := fun a b S T => by
        rw [smul_sub, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b a]
      rw [geometricOperator_add hqt h (x := ⟨v, hv0⟩) (y := ⟨w, hw0⟩) hv1 hw1 hx hd hxe,
        geometricOperator_add hqt' h' (x := ⟨v, hv0⟩) (y := ⟨w, hw0⟩) hv1 hw1 hx hd hxe,
        Prod.fst_add, zpow_add₀ hq0, zpow_add₀ ht0, hs, hs, e1, e2]
  simpa only [zpow_natCast] using key x hx hxn

end FurtherTheory

end

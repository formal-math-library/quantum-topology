/-
Kuperberg's base-point move, for a lower circle with one crossing: the algebra.
-/
import Canon.Lemmas.Kuperberg.ReversalMove

/-!
# The base-point move for a circle with one crossing

In the proof that his invariant does not depend on the framed Heegaard diagram (Theorem 4.1),
Kuperberg treats the move "base point isotopy": the base point of a lower circle `c_l` passes
a crossing `p` with an upper circle `c_u`, at which the diagram has the identity. With
`n = θ(c_l) + 1/2`, the crossing then carries `T ^ (n - 1) S ^ (2 n)`, and the total rotation of
the upper circle decreases by one, so that the index of its twisted integral rises by one.

This file proves the identity behind the move when `p` is the only crossing of the two circles:
`μ_{m + 1} (S ^ (2 j) T ^ (j - 1) e_j) = μ_m (e_j)` in the indices of
`Kuperberg.twistedIntegral` and `Kuperberg.twistedCointegral`. The power `S ^ (2 j)` multiplies
the twisted co-integral `e_j` by `q ^ j`, with `q = α(a)`; the tilt fixes it; and right
multiplication by the phase element `a` divides it by `q ^ j`.

## Main results

* `Kuperberg.dualPhasePow_mul`, `Kuperberg.dualPhasePow_phaseElement`: the convolution power
  `α ^ m` of the dual phase element is multiplicative and takes the value `q ^ m` at the phase
  element.
* `Kuperberg.twistedCointegral_mul_phaseElement`: `e_m a = q ^ (-m) e_m`.
* `Kuperberg.twistedIntegral_add_one_twistedCointegral`: `μ_{m + 1} (e_j) = q ^ (-j) μ_m (e_j)`.
* `Kuperberg.twistedIntegral_crossingMap_basePoint`: the identity of the move.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

omit [Module.Finite k H] in
/-- The convolution product of two multiplicative linear forms is multiplicative. -/
theorem convMul_apply_mul {f g : H →ₗ[k] k} (hf : ∀ x y : H, f (x * y) = f x * f y)
    (hg : ∀ x y : H, g (x * y) = g x * g y) (x y : H) :
    (toConv f * toConv g) (x * y) = (toConv f * toConv g) x * (toConv f * toConv g) y := by
  show LinearMap.mul' k k (TensorProduct.map f g (comul (x * y))) =
    LinearMap.mul' k k (TensorProduct.map f g (comul x)) *
      LinearMap.mul' k k (TensorProduct.map f g (comul y))
  rw [Bialgebra.comul_mul]
  generalize comul (R := k) x = s
  generalize comul (R := k) y = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, hf, hg]
      ring
    | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht', map_add, map_add, mul_add]
  | add s s' hs hs' => rw [add_mul, map_add, map_add, hs, hs', map_add, map_add, add_mul]

/-- The integer convolution powers of the dual phase element are multiplicative. -/
theorem dualPhasePow_mul (P : IntegralPair k H) (m : ℤ) (x y : H) :
    dualPhasePow P m (x * y) = dualPhasePow P m x * dualPhasePow P m y := by
  have key : ∀ x y : H,
      ((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) (x * y) =
        ((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) x *
          ((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) y := by
    induction m using Int.induction_on with
    | zero =>
      intro x y
      show counit (R := k) (x * y) = counit (R := k) x * counit (R := k) y
      rw [Bialgebra.counit_mul]
    | succ i ih =>
      intro x y
      rw [zpow_add_one, Units.val_mul]
      exact convMul_apply_mul (f := ((dualPhaseUnit P ^ (i : ℤ) : (WithConv (H →ₗ[k] k))ˣ) :
        WithConv (H →ₗ[k] k)).ofConv) (g := dualPhase P) ih (dualPhase_mul P) x y
    | pred i ih =>
      intro x y
      rw [zpow_sub_one, Units.val_mul]
      exact convMul_apply_mul (f := ((dualPhaseUnit P ^ (-(i : ℤ)) : (WithConv (H →ₗ[k] k))ˣ) :
        WithConv (H →ₗ[k] k)).ofConv) (g := dualPhase P ∘ₗ antipode k) ih
        (dualPhase_antipode_mul P) x y
  have h := key x y
  rw [← toConv_dualPhasePow] at h
  exact h

/-- The convolution power `α ^ m` of the dual phase element takes the value `q ^ m` at the
phase element `a`, with `q = α(a)`. -/
theorem dualPhasePow_phaseElement (P : IntegralPair k H) (m : ℤ) :
    dualPhasePow P m (phaseElement P) = dualPhase P (phaseElement P) ^ m := by
  have ha := isGroupLikeElem_phaseElement P
  have hconv : ∀ f g : H →ₗ[k] k,
      (toConv f * toConv g) (phaseElement P) = f (phaseElement P) * g (phaseElement P) := by
    intro f g
    show LinearMap.mul' k k (TensorProduct.map f g (comul (phaseElement P))) = _
    rw [ha.comul_eq_tmul_self, TensorProduct.map_tmul, LinearMap.mul'_apply]
  have hinv : (dualPhase P ∘ₗ antipode k) (phaseElement P) =
      (dualPhase P (phaseElement P))⁻¹ := by
    have h1 := dualPhase_mul P (antipode k (phaseElement P)) (phaseElement P)
    rw [ha.antipode_mul_cancel, dualPhase_one] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  have key : ((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k))
      (phaseElement P) = dualPhase P (phaseElement P) ^ m := by
    induction m using Int.induction_on with
    | zero =>
      show counit (R := k) (phaseElement P) = _
      rw [ha.counit_eq_one, zpow_zero]
    | succ i ih =>
      rw [zpow_add_one, Units.val_mul]
      have h := hconv ((dualPhaseUnit P ^ (i : ℤ) : (WithConv (H →ₗ[k] k))ˣ) :
        WithConv (H →ₗ[k] k)).ofConv (dualPhase P)
      rw [zpow_add_one₀ (dualPhase_phaseElement_ne_zero P), ← ih]
      exact h
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul]
      have h := hconv ((dualPhaseUnit P ^ (-(i : ℤ)) : (WithConv (H →ₗ[k] k))ˣ) :
        WithConv (H →ₗ[k] k)).ofConv (dualPhase P ∘ₗ antipode k)
      rw [zpow_sub_one₀ (dualPhase_phaseElement_ne_zero P), ← ih, ← hinv]
      exact h
  rw [← key, ← toConv_dualPhasePow]

/-- Right multiplication by the phase element `a` divides the twisted co-integral of index `m`
by `q ^ m`, with `q = α(a)`: `e_m a = q ^ (-m) e_m`. -/
theorem twistedCointegral_mul_phaseElement (P : IntegralPair k H) (m : ℤ) :
    twistedCointegral P m * phaseElement P =
      (dualPhase P (phaseElement P) ^ m)⁻¹ • twistedCointegral P m := by
  have ha := isGroupLikeElem_phaseElement P
  have h1 := rid_lTensor_comul_mul (dualPhasePow_mul P m) P.cointegral (phaseElement P)
  have h2 : P.cointegral * phaseElement P = P.cointegral := by
    rw [P.isRightIntegral (phaseElement P), ha.counit_eq_one, one_smul]
  have h3 : TensorProduct.rid k H ((dualPhasePow P m).lTensor H (comul (phaseElement P))) =
      dualPhase P (phaseElement P) ^ m • phaseElement P := by
    rw [ha.comul_eq_tmul_self, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      dualPhasePow_phaseElement]
  rw [h2, h3, mul_smul_comm] at h1
  have h4 : twistedCointegral P m =
      dualPhase P (phaseElement P) ^ m • (twistedCointegral P m * phaseElement P) := h1
  have hq : dualPhase P (phaseElement P) ^ m ≠ 0 :=
    zpow_ne_zero m (dualPhase_phaseElement_ne_zero P)
  conv_rhs => rw [h4]
  rw [smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Raising the index of a twisted integral by one is right multiplication by the phase
element: `μ_{m + 1} (x) = μ_m (x a)`. -/
theorem twistedIntegral_add_one_apply (P : IntegralPair k H) (m : ℤ) (x : H) :
    twistedIntegral P (m + 1) x = twistedIntegral P m (x * phaseElement P) := by
  rw [twistedIntegral_apply, twistedIntegral_apply, phaseElementPow_eq_zpow,
    phaseElementPow_eq_zpow, add_comm, zpow_add, zpow_one, Units.val_mul, mul_assoc]
  rfl

/-- Raising the index of the twisted integral by one divides its value at the twisted
co-integral of index `j` by `q ^ j`: `μ_{m + 1} (e_j) = q ^ (-j) μ_m (e_j)`. -/
theorem twistedIntegral_add_one_twistedCointegral (P : IntegralPair k H) (m j : ℤ) :
    twistedIntegral P (m + 1) (twistedCointegral P j) =
      (dualPhase P (phaseElement P) ^ j)⁻¹ * twistedIntegral P m (twistedCointegral P j) := by
  rw [twistedIntegral_add_one_apply, twistedCointegral_mul_phaseElement, map_smul, smul_eq_mul]

/-- **The base-point move for one crossing.** When the base point of a lower circle with the
twisted co-integral of index `j` passes its one crossing, which carried the identity, the
crossing carries `S ^ (2 j) T ^ (j - 1)` and the index of the twisted integral of the upper
circle rises by one; the value is the same: `μ_{m + 1} (S ^ (2 j) T ^ (j - 1) e_j) = μ_m (e_j)`. -/
theorem twistedIntegral_crossingMap_basePoint (P : IntegralPair k H) (m j : ℤ) :
    twistedIntegral P (m + 1) (crossingMap P (2 * j) (j - 1) (twistedCointegral P j)) =
      twistedIntegral P m (twistedCointegral P j) := by
  have hq : dualPhase P (phaseElement P) ^ j ≠ 0 :=
    zpow_ne_zero j (dualPhase_phaseElement_ne_zero P)
  rw [crossingMap, LinearMap.comp_apply, tiltPow_twistedCointegral]
  show twistedIntegral P (m + 1) ((antipodeEquiv k H ^ (2 * j)) (twistedCointegral P j)) = _
  rw [antipodeEquiv_zpow_two_mul_apply (dualPhase_phaseElement_ne_zero P)
      (antipode_antipode_twistedCointegral P j), map_smul,
    twistedIntegral_add_one_twistedCointegral, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq,
    one_mul]

end Kuperberg

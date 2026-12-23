import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.RibbonIntegral
import Canon.Lemmas.Hopf.TaftDoubleRibbon
import Canon.Lemmas.Hopf.TwistForm

/-!
# A setting of the Hennings invariant with a one-sided integral

For a primitive cube root of unity `ζ`, the Drinfeld double of the Taft algebra of dimension nine
is a factorizable ribbon Hopf algebra whose balancing element `G` has order three.  A non-zero
right integral `λ` on it satisfies `λ(v) λ(v⁻¹) ≠ 0` for the ribbon element `v`, but `λ` is no
left integral: otherwise `λ ∘ S`, which is `λ(G² ·)`, would be a multiple of `λ`.

## Main results

* `Hopf.Taft.exists_isRightIntegralOn_not_isLeftIntegralOn_double`: all this, with the R-matrix
  given as a sum of pure tensors.
-/

open TensorProduct HopfAlgebra

namespace Hopf

section Abstract

variable {k : Type*} [Field k] {A : Type*} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {R : A ⊗[k] A}

/-- On a finite-dimensional ribbon Hopf algebra with a factorizable R-matrix, a non-zero right
integral does not vanish at the ribbon element and at its inverse. -/
theorem IsRibbonElement.apply_mul_apply_inverse_ne_zero {v : A} (hv : IsRibbonElement k R v)
    (hF : IsFactorizable k R) {lam : A →ₗ[k] k} (hlam : IsRightIntegralOn k lam)
    (hlam0 : lam ≠ 0) : lam v * lam (Ring.inverse v) ≠ 0 := by
  have h0 : lam ∘ₗ antipode k ≠ 0 := fun h => hlam0 <|
    (LinearMap.cancel_right (antipode_bijective k A).2).1 (h.trans (LinearMap.zero_comp _).symm)
  obtain ⟨h1, h2, -⟩ := hv.exists_claspForm hF (isLeftIntegralOn_comp_antipode_iff.2 hlam) h0
  simp only [LinearMap.comp_apply, hv.antipode_eq, antipode_ringInverse hv.isUnit_ribbon] at h1 h2
  exact mul_ne_zero h1 h2

/-- If the square of the balancing element of a finite-dimensional factorizable ribbon Hopf
algebra is not `1`, a non-zero right integral is no left integral. -/
theorem IsRibbonElement.not_isLeftIntegralOn {v : A} (hv : IsRibbonElement k R v)
    (hF : IsFactorizable k R) (hG : balancingElement k R v * balancingElement k R v ≠ 1)
    {lam : A →ₗ[k] k} (hlam : IsRightIntegralOn k lam) (hlam0 : lam ≠ 0) :
    ¬ IsLeftIntegralOn k lam := by
  intro hl
  have hu : IsUnimodular k A := (isUnimodular_iff_isLeftIntegralOn_mul_comm hl hlam0).mpr
    (hv.isAdInvariant_of_isLeftIntegralOn hF hl).apply_mul_comm
  obtain ⟨a, ha⟩ := hlam.exists_eq_smul hlam0 (isRightIntegralOn_comp_antipode_iff.mpr hl)
  have h1 (y : A) : lam (balancingElement k R v * balancingElement k R v * y) = a * lam y := by
    rw [← hv.rightIntegralOn_antipode hu hlam y]
    exact LinearMap.congr_fun ha y
  have h2 : balancingElement k R v * balancingElement k R v = a • 1 :=
    (mulLeft_apply_bijective hlam0 hlam).1 <| LinearMap.ext fun y => by simp [h1 y]
  have hε := (hv.toIsUniversalRMatrix.isGroupLikeElem_balancingElement hv.isUnit_ribbon
    hv.comul_mul).counit_eq_one
  have h3 := congrArg (Coalgebra.counit (R := k)) h2
  rw [Bialgebra.counit_mul, hε, one_mul, map_smul, Bialgebra.counit_one, smul_eq_mul,
    mul_one] at h3
  exact hG (by rw [h2, ← h3, one_smul])

/-- Let `c = u S(u)⁻¹` for the Drinfeld element `u` of a factorizable R-matrix
`R`.  If `c³ = 1`, `S⁶ = id` and `S² ≠ S⁴`, there are a ribbon element `v`, its balancing
element `G` and a right integral `λ` with `λ(v) λ(v⁻¹) ≠ 0` such that `λ` is no left integral and
`G` is not its own inverse. -/
theorem IsFactorizable.exists_isRightIntegralOn_not_isLeftIntegralOn (hF : IsFactorizable k R)
    {c : A} (hc : c = drinfeldElement k R * Ring.inverse (antipode k (drinfeldElement k R)))
    (h3 : c ^ 3 = 1) (hS : ∀ x : A, (antipode k)^[6] x = x) {y : A}
    (hy : antipode k (antipode k y) ≠ (antipode k)^[4] y) :
    ∃ (v : A) (G : Aˣ) (lam : A →ₗ[k] k), IsRibbonElement k R v ∧
      (G : A) = balancingElement k R v ∧ IsRightIntegralOn k lam ∧
      lam v * lam (Ring.inverse v) ≠ 0 ∧ ¬ IsLeftIntegralOn k lam ∧ G⁻¹ ≠ G := by
  have hU := hF.1
  have hc1 : c ≠ 1 := by
    intro h
    have e (x : A) : (antipode k)^[4] x = x := by
      simpa [← hc, h] using hU.antipode_iterate_four_mul_eq x
    have e' := hS y
    rw [Function.iterate_add_apply _ 4 2, e] at e'
    exact hy (e'.trans (e y).symm)
  obtain ⟨⟨h1, h2, h4, h5, h6, h7⟩, hg, -⟩ := hU.mul_drinfeldElement_conditions hc rfl h3 hS
  have hv : IsRibbonElement k R (c * drinfeldElement k R) := ⟨hU, h1, h2, h4, h5, h6, h7⟩
  have hb : balancingElement k R (c * drinfeldElement k R) = c ^ 2 := hg
  have h21 : c ^ 2 * c = 1 := by rw [← pow_succ, h3]
  obtain ⟨φ, hφ0, hφ⟩ := exists_isRightIntegralOn_ne_zero k A
  refine ⟨_, ⟨c ^ 2, c, h21, by rw [← pow_succ', h3]⟩, φ, hv, hb.symm, hφ,
    hv.apply_mul_apply_inverse_ne_zero hF hφ hφ0, hv.not_isLeftIntegralOn hF ?_ hφ hφ0,
    fun h => hc1 ?_⟩
  · rwa [hb, ← pow_add, pow_succ, h3, one_mul]
  · have h8 : c = c ^ 2 := congrArg Units.val h
    rwa [← h8, ← pow_two, ← h8] at h21

end Abstract

namespace Taft

variable {k : Type*} [Field k] {ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}}

/-- For a primitive cube root of unity `ζ`, the Drinfeld double of the Taft algebra of dimension
nine, with its canonical R-matrix written as `∑ j, s j ⊗ t j`, has a ribbon element `v` with
balancing element `G` and a right integral `λ` with `λ(v) λ(v⁻¹) ≠ 0` such that `λ` is no left
integral and `G` is not its own inverse. -/
theorem exists_isRightIntegralOn_not_isLeftIntegralOn_double (hζ : (ζ : k) ≠ 1) :
    ∃ (n : ℕ) (s t : Fin n → DrinfeldDouble k (Taft ζ)) (v : DrinfeldDouble k (Taft ζ))
      (G : (DrinfeldDouble k (Taft ζ))ˣ) (lam : DrinfeldDouble k (Taft ζ) →ₗ[k] k),
      IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
        (G : DrinfeldDouble k (Taft ζ)) = balancingElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
        IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) ≠ 0 ∧
        ¬ IsLeftIntegralOn k lam ∧ G⁻¹ ≠ G := by
  have hF := DrinfeldDouble.isFactorizable_rMatrix k (Taft ζ)
  have h := hF.exists_isRightIntegralOn_not_isLeftIntegralOn rfl
    (double_pow_three_eq_one_of_isGroupLikeElem hζ
      hF.1.isGroupLikeElem_drinfeldElement_mul_inverse_antipode)
    (antipode_iterate_six_double ζ) (antipode_antipode_inr_x_ne hζ)
  rw [DrinfeldDouble.rMatrix_eq_sum k (Taft ζ) (Module.finBasis k (Taft ζ))] at h
  exact ⟨_, _, _, h⟩

end Taft

end Hopf

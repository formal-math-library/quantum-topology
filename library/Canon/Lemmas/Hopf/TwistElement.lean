/-
The twist element `∑ R'' κ R'` of a quasitriangular Hopf algebra with a pivotal element `κ`.
-/
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.TwistForm

/-!
# The twist element of a pivotal quasitriangular Hopf algebra

Let `A` be a Hopf algebra with antipode `S`, a universal R-matrix `R = ∑ R' ⊗ R''` with Drinfeld
element `u = ∑ S(R'') R'`, and a pivotal element `κ` (group-like, with `κ x κ⁻¹ = S² x`).

* `u` commutes with `κ`, and `u κ⁻¹` is central.
* If `κ² S(u) = u`, then `u κ⁻¹` is a ribbon element, and its balancing element is `κ`:
  ribbon Hopf algebras `(A, R, κ)` in Lyubashenko's sense are the ribbon Hopf algebras
  `(A, R, v)` of Reshetikhin and Turaev, with `v = u κ⁻¹` and `κ = u v⁻¹`.
* The twist element `ν = ∑ R'' κ R'` is `u⁻¹ κ`, the inverse of `u κ⁻¹`, and
  `ν = ∑ R'' S²(R') κ = ∑ R' κ⁻¹ R'' = ∑ S²(R') R'' κ⁻¹` (Kauffman–Radford).
* For a factorizable `R` on a finite-dimensional `A`, contraction of the second leg of
  `R R₂₁` against linear forms is onto `A`, and contraction of its first leg is injective.
-/

open TensorProduct HopfAlgebra

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### The Drinfeld element and a pivotal element -/

/-- The Drinfeld element `u` of a universal R-matrix is fixed by the square of the antipode. -/
theorem IsUniversalRMatrix.antipode_antipode_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    antipode k (antipode k (drinfeldElement k R)) = drinfeldElement k R :=
  hR.isUnit_drinfeldElement.mul_right_cancel
    (hR.antipode_antipode_mul_drinfeldElement (drinfeldElement k R))

/-- The Drinfeld element `u` of a universal R-matrix commutes with every pivotal element. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_pivotal {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) :
    drinfeldElement k R * κ = κ * drinfeldElement k R := by
  rw [← hκ.antipode_antipode_mul, hR.antipode_antipode_drinfeldElement]

/-- The Drinfeld element `u` of a universal R-matrix commutes with the inverse `S(κ)` of every
pivotal element `κ`. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode_pivotal {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) :
    drinfeldElement k R * antipode k κ = antipode k κ * drinfeldElement k R := by
  calc drinfeldElement k R * antipode k κ
      = antipode k κ * (κ * drinfeldElement k R) * antipode k κ := by
        rw [← mul_assoc, hκ.antipode_mul_cancel, one_mul]
    _ = antipode k κ * drinfeldElement k R := by
        rw [← hR.drinfeldElement_mul_pivotal hκ, mul_assoc, mul_assoc, hκ.mul_antipode_cancel,
          mul_one]

/-- `u κ⁻¹` is central, for the Drinfeld element `u` of a universal R-matrix and a pivotal
element `κ`: both `u` and `κ` implement the square of the antipode. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode_pivotal_central {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) (x : A) :
    drinfeldElement k R * antipode k κ * x = x * (drinfeldElement k R * antipode k κ) := by
  have h1 := hR.antipode_antipode_mul_drinfeldElement x
  rw [hκ.antipode_antipode] at h1
  calc drinfeldElement k R * antipode k κ * x
      = antipode k κ * (drinfeldElement k R * x) := by
        rw [hR.drinfeldElement_mul_antipode_pivotal hκ, mul_assoc]
    _ = antipode k κ * (κ * x * antipode k κ * drinfeldElement k R) := by rw [h1]
    _ = x * (antipode k κ * drinfeldElement k R) := by
        simp only [← mul_assoc, hκ.antipode_mul_cancel, one_mul]
    _ = x * (drinfeldElement k R * antipode k κ) := by
        rw [hR.drinfeldElement_mul_antipode_pivotal hκ]

/-- `u κ⁻¹` is invertible, for the Drinfeld element `u` of a universal R-matrix and a pivotal
element `κ`. -/
theorem IsUniversalRMatrix.isUnit_drinfeldElement_mul_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) :
    IsUnit (drinfeldElement k R * antipode k κ) :=
  hR.isUnit_drinfeldElement.mul (isUnit_antipode hκ.isUnit)

/-! ### From a pivotal element to a ribbon element -/

/-- **Ribbon Hopf algebras through the pivotal element**: if `R` is a universal R-matrix with
Drinfeld element `u` and `κ` is a pivotal element with `κ² S(u) = u`, then `v = u κ⁻¹` is a
ribbon element for `R`. -/
theorem IsUniversalRMatrix.isRibbonElement_of_isPivotalElem {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ)
    (h : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) :
    IsRibbonElement k R (drinfeldElement k R * antipode k κ) := by
  have hSκ : IsGroupLikeElem k (antipode k κ) := hκ.isGroupLikeElem.antipode
  refine hR.isRibbonElement_of_antipode_eq (hR.isUnit_drinfeldElement_mul_antipode hκ)
    (hR.drinfeldElement_mul_antipode_pivotal_central hκ) ?_ ?_
  · rw [Bialgebra.comul_mul, hSκ.comul_eq_tmul_self, mul_assoc,
      ← hSκ.comul_eq_tmul_self, ← hR.comm_mul_mul_comul, ← mul_assoc,
      hR.comul_drinfeldElement_mul, hSκ.comul_eq_tmul_self, Algebra.TensorProduct.tmul_mul_tmul]
  · have h2 : antipode k (drinfeldElement k R) * antipode k κ =
        antipode k κ * antipode k (drinfeldElement k R) := by
      rw [← antipode_mul_antidistrib, ← antipode_mul_antidistrib,
        hR.drinfeldElement_mul_pivotal hκ]
    rw [antipode_mul_antidistrib, hκ.antipode_antipode_self]
    conv_rhs => rw [← h]
    rw [mul_assoc, mul_assoc, h2, ← mul_assoc κ (antipode k κ), hκ.mul_antipode_cancel, one_mul]

/-- The balancing element of `v = u κ⁻¹` is `κ`, for the Drinfeld element `u` of a universal
R-matrix and a pivotal element `κ`. -/
theorem IsUniversalRMatrix.balancingElement_drinfeldElement_mul_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) :
    balancingElement k R (drinfeldElement k R * antipode k κ) = κ := by
  have h1 : κ * (drinfeldElement k R * antipode k κ) = drinfeldElement k R := by
    rw [hR.drinfeldElement_mul_antipode_pivotal hκ, ← mul_assoc, hκ.mul_antipode_cancel, one_mul]
  rw [balancingElement]
  calc drinfeldElement k R * Ring.inverse (drinfeldElement k R * antipode k κ)
      = κ * ((drinfeldElement k R * antipode k κ) *
          Ring.inverse (drinfeldElement k R * antipode k κ)) := by rw [← mul_assoc, h1]
    _ = κ := by
        rw [Ring.mul_inverse_cancel _ (hR.isUnit_drinfeldElement_mul_antipode hκ), mul_one]

/-- The balancing element `g = u v⁻¹` of a ribbon element `v` satisfies `g² S(u) = u`. -/
theorem IsRibbonElement.balancingElement_mul_self_mul_antipode {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    balancingElement k R v * balancingElement k R v * antipode k (drinfeldElement k R) =
      drinfeldElement k R := by
  have hu := hv.isUnit_ribbon
  have hc := ringInverse_central hu hv.central
  have h1 : Ring.inverse v * Ring.inverse v *
      (drinfeldElement k R * antipode k (drinfeldElement k R)) = 1 := by
    rw [← hv.sq, mul_assoc, ← mul_assoc (Ring.inverse v) v, Ring.inverse_mul_cancel v hu, one_mul,
      Ring.inverse_mul_cancel v hu]
  calc balancingElement k R v * balancingElement k R v * antipode k (drinfeldElement k R)
      = drinfeldElement k R * (Ring.inverse v * Ring.inverse v *
          (drinfeldElement k R * antipode k (drinfeldElement k R))) := by
        rw [balancingElement, mul_assoc (drinfeldElement k R) (Ring.inverse v),
          ← hc (drinfeldElement k R)]
        simp only [mul_assoc]
    _ = drinfeldElement k R := by rw [h1, mul_one]

/-! ### The inverse of a ribbon element -/

/-- The inverse of a ribbon element has counit `1`. -/
theorem IsRibbonElement.counit_inverse {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    Coalgebra.counit (R := k) (Ring.inverse v) = 1 := by
  have h := congrArg (Coalgebra.counit (R := k)) (Ring.inverse_mul_cancel v hv.isUnit_ribbon)
  rwa [Bialgebra.counit_mul, hv.counit_eq, mul_one, Bialgebra.counit_one] at h

/-- The inverse of a ribbon element is fixed by the antipode. -/
theorem IsRibbonElement.antipode_inverse {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    antipode k (Ring.inverse v) = Ring.inverse v := by
  rw [antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq]

/-- The coproduct of the inverse of a ribbon element: `Δ(v⁻¹) = R₂₁ R (v⁻¹ ⊗ v⁻¹)`. -/
theorem IsRibbonElement.comul_inverse {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    Coalgebra.comul (R := k) (Ring.inverse v) =
      TensorProduct.comm k A A R * R * (Ring.inverse v ⊗ₜ[k] Ring.inverse v) := by
  have hu := hv.isUnit_ribbon
  rw [← hv.tmul_self_mul_comul_inverse,
    ← tmul_self_central (ringInverse_central hu hv.central), ← mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, Ring.inverse_mul_cancel v hu,
    ← Algebra.TensorProduct.one_def, one_mul]

/-! ### The twist element -/

/-- `∑ b κ a = (∑ b S²(a)) κ` for a two-tensor `X = ∑ a ⊗ b` and a pivotal element `κ`. -/
theorem IsPivotalElem.mul'_comm_mul_tmul_one {κ : A} (hκ : IsPivotalElem k κ) (X : A ⊗[k] A) :
    LinearMap.mul' k A (TensorProduct.comm k A A X * κ ⊗ₜ[k] (1 : A)) =
      drinfeldInvMap k X * κ := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply,
      mul_one, drinfeldInvMap_tmul, mul_assoc, mul_assoc, hκ.antipode_antipode_mul]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- `∑ S(a) κ⁻¹ S(b) = S(∑ b κ a)` for a two-tensor `X = ∑ a ⊗ b`. -/
theorem mul'_map_antipode_mul_tmul_one (κ : A) (X : A ⊗[k] A) :
    LinearMap.mul' k A
        (TensorProduct.map (antipode k) (antipode k) X * antipode k κ ⊗ₜ[k] (1 : A)) =
      antipode k (LinearMap.mul' k A (TensorProduct.comm k A A X * κ ⊗ₜ[k] (1 : A))) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply, mul_one,
      antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- `∑ S²(a) b κ⁻¹ = κ (∑ a κ⁻¹ b) κ⁻¹` for a two-tensor `X = ∑ a ⊗ b` and a pivotal element
`κ`. -/
theorem IsPivotalElem.mul'_rTensor_antipode_antipode_mul {κ : A} (hκ : IsPivotalElem k κ)
    (X : A ⊗[k] A) :
    LinearMap.mul' k A ((antipode k ∘ₗ antipode k).rTensor A X) * antipode k κ =
      κ * LinearMap.mul' k A (X * antipode k κ ⊗ₜ[k] (1 : A)) * antipode k κ := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, hκ.antipode_antipode, mul_assoc]
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]

/-- **The twist element is the inverse of `u κ⁻¹`**: for a universal R-matrix
`R = ∑ R' ⊗ R''` with Drinfeld element `u` and a pivotal element `κ`, the element
`ν = ∑ R'' κ R'` is `u⁻¹ κ`, the inverse of `u κ⁻¹`. -/
theorem IsUniversalRMatrix.mul'_comm_mul_tmul_one {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    {κ : A} (hκ : IsPivotalElem k κ) :
    LinearMap.mul' k A (TensorProduct.comm k A A R * κ ⊗ₜ[k] (1 : A)) =
      Ring.inverse (drinfeldElement k R * antipode k κ) := by
  have hv := hR.isUnit_drinfeldElement_mul_antipode hκ
  have h1 : drinfeldInvMap k R * κ * (drinfeldElement k R * antipode k κ) = 1 := by
    rw [mul_assoc, ← mul_assoc κ, ← hR.drinfeldElement_mul_pivotal hκ, mul_assoc,
      hκ.mul_antipode_cancel, mul_one, drinfeldElement_eq, hR.drinfeldInvMap_mul_drinfeldMap]
  rw [hκ.mul'_comm_mul_tmul_one]
  calc drinfeldInvMap k R * κ
      = drinfeldInvMap k R * κ * ((drinfeldElement k R * antipode k κ) *
          Ring.inverse (drinfeldElement k R * antipode k κ)) := by
        rw [Ring.mul_inverse_cancel _ hv, mul_one]
    _ = Ring.inverse (drinfeldElement k R * antipode k κ) := by rw [← mul_assoc, h1, one_mul]

/-- **Kauffman–Radford**: for a universal R-matrix `R = ∑ R' ⊗ R''` with Drinfeld element `u`
and a pivotal element `κ` with `κ² S(u) = u`, the four expressions `∑ R'' κ R'`,
`∑ R'' S²(R') κ`, `∑ R' κ⁻¹ R''` and `∑ S²(R') R'' κ⁻¹` agree. -/
theorem IsUniversalRMatrix.mul'_comm_mul_tmul_one_eq {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ)
    (h : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) :
    LinearMap.mul' k A (TensorProduct.comm k A A R * κ ⊗ₜ[k] (1 : A)) = drinfeldInvMap k R * κ ∧
    LinearMap.mul' k A (TensorProduct.comm k A A R * κ ⊗ₜ[k] (1 : A)) =
      LinearMap.mul' k A (R * antipode k κ ⊗ₜ[k] (1 : A)) ∧
    LinearMap.mul' k A (TensorProduct.comm k A A R * κ ⊗ₜ[k] (1 : A)) =
      LinearMap.mul' k A ((antipode k ∘ₗ antipode k).rTensor A R) * antipode k κ := by
  have hv := hR.isRibbonElement_of_isPivotalElem hκ h
  have e1 := hR.mul'_comm_mul_tmul_one hκ
  have e2 : LinearMap.mul' k A (R * antipode k κ ⊗ₜ[k] (1 : A)) =
      LinearMap.mul' k A (TensorProduct.comm k A A R * κ ⊗ₜ[k] (1 : A)) := by
    conv_lhs => rw [← hR.map_antipode]
    rw [mul'_map_antipode_mul_tmul_one, e1, hv.antipode_inverse]
  refine ⟨hκ.mul'_comm_mul_tmul_one R, e2.symm, ?_⟩
  rw [hκ.mul'_rTensor_antipode_antipode_mul, e2, e1,
    ← ringInverse_central hv.isUnit_ribbon hv.central, mul_assoc, hκ.mul_antipode_cancel, mul_one]

/-! ### The two legs of the monodromy of a factorizable R-matrix -/

/-- The flip of `R R₂₁` is `R₂₁ R`. -/
theorem comm_mul_comm (R : A ⊗[k] A) :
    TensorProduct.comm k A A (R * TensorProduct.comm k A A R) = TensorProduct.comm k A A R * R := by
  rw [comm_mul, TensorProduct.comm_comm]

/-- For a factorizable `R` on a finite free `A`, every element of `A` is `(id ⊗ f)(R R₂₁)` for a
linear form `f`: the first leg of `R R₂₁` spans `A`. -/
theorem IsFactorizable.surjective_contractSnd_mul_comm [Module.Free k A] [Module.Finite k A]
    {R : A ⊗[k] A} (hF : IsFactorizable k R) (x : A) :
    ∃ f : Module.Dual k A,
      TensorProduct.rid k A (f.lTensor A (R * TensorProduct.comm k A A R)) = x := by
  obtain ⟨b, b', h⟩ := (isFactorizable_iff_exists_basis (Module.Free.chooseBasis k A)
    hF.toIsUniversalRMatrix).mp hF
  have h2 : R * TensorProduct.comm k A A R = ∑ i, b' i ⊗ₜ[k] b i := by
    have h3 := congrArg (TensorProduct.comm k A A) h
    rw [comm_mul, TensorProduct.comm_comm, map_sum] at h3
    rw [h3]
    simp
  rw [h2]
  exact (bijective_contractSnd_sum_basis b' b).2 x

/-- For a factorizable `R`, a nonzero linear form `σ` has `(σ ⊗ id)(R R₂₁) ≠ 0`. -/
theorem IsFactorizable.lid_rTensor_mul_comm_ne_zero {R : A ⊗[k] A} (hF : IsFactorizable k R)
    {σ : A →ₗ[k] k} (hσ : σ ≠ 0) :
    TensorProduct.lid k A (σ.rTensor A (R * TensorProduct.comm k A A R)) ≠ 0 := by
  rw [← contractSnd_comm, comm_mul_comm]
  intro h0
  refine hσ (hF.bijective.1 ?_)
  change contractSnd k _ σ = contractSnd k _ 0
  rw [h0, map_zero]

end Hopf

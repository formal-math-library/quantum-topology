/-
The Drinfeld double of a finite group: clasp element, ribbon element and the pairing dual to the
clasp element.
-/
import Canon.Lemmas.Hopf.DoubleOfGroup.RMatrix

/-!
# The clasp element and the ribbon element of the Drinfeld double of a finite group

Let `G` be a finite group and `k` a commutative ring.  The Drinfeld double `D(G)` has the basis
`δ_a b`, for `a`, `b` in `G`, the universal R-matrix `R = ∑_g δ_g ⊗ g` and the antipode
`S(δ_a b) = δ_{b⁻¹ a⁻¹ b} b⁻¹`; its square is the identity.  This file computes, for this
quasitriangular Hopf algebra, the elements that enter the definition of a core subalgebra and
of the twist forms:

* the clasp element `(S ⊗ id)(R₂₁ R) = ∑_{a, b} δ_{b⁻¹} a⁻¹ ⊗ δ_a b`;
* the ribbon element `∑ S(R₁) R₂ = ∑_a δ_a a⁻¹` and its inverse `∑ R₂ R₁ = ∑_a δ_a a`;
* the pairing `L(x, y) = ∑_{a, b} x(a, b) y(b⁻¹, a⁻¹)`, for which the two families
  `δ_a b` and `δ_{b⁻¹} a⁻¹` of the clasp element are dual to each other, and its values
  `L(r, y) = ∑_a y(a, a⁻¹)` and `L(r⁻¹, y) = ∑_a y(a, a)` at the ribbon element and its
  inverse.

The algebra `D(G)` is not commutative as soon as `G` has two elements, and the two forms
`L(r, ·)` and `L(r⁻¹, ·)` differ as soon as `G` has an element that is not its own inverse.
-/

open TensorProduct

namespace HopfAlgebra.GroupDouble

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- The antipode of the double on the basis: `S(δ_a b) = δ_{b⁻¹ a⁻¹ b} b⁻¹`. -/
theorem antipode_single (a b : G) :
    HopfAlgebra.antipode k (single k a b) = single k (b⁻¹ * a⁻¹ * b) b⁻¹ :=
  antipodeLinearMap_single a b

/-- The clasp element of the double: `(S ⊗ id)(R₂₁ R) = ∑_{a, b} δ_{b⁻¹} a⁻¹ ⊗ δ_a b`. -/
theorem map_antipode_comm_rMatrix_mul_rMatrix :
    TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id
        (TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G) =
      ∑ a : G, ∑ b : G, single k b⁻¹ a⁻¹ ⊗ₜ[k] single k a b := by
  rw [comm_rMatrix_mul_rMatrix]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, antipode_single]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  group

/-- The ribbon element of the double by the formula `∑ S(R₁) g R₂` with the balanced element
`g = 1`: it is `∑_a δ_a a⁻¹`. -/
theorem lift_antipode_mul_rMatrix :
    TensorProduct.lift ((LinearMap.mul k (GroupDouble k G)).compl₁₂
        (LinearMap.mulRight k 1 ∘ₗ HopfAlgebra.antipode k) LinearMap.id) (rMatrix k G) =
      ribbonElement k G := by
  simp only [rMatrix, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mul_apply', LinearMap.id_apply,
    antipode_single, mul_one, inv_one, one_mul, single_mul_ofGroup, ribbonElement]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp

/-- The inverse of the ribbon element of the double by the formula `∑ R₂ g R₁` with the
balanced element `g = 1`: it is `∑_a δ_a a`. -/
theorem lift_flip_mul_rMatrix :
    TensorProduct.lift ((LinearMap.mul k (GroupDouble k G)).flip.compl₁₂
        LinearMap.id (LinearMap.mulRight k 1)) (rMatrix k G) = ribbonElementInv k G := by
  simp only [rMatrix, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.flip_apply, LinearMap.mulRight_apply, LinearMap.mul_apply', LinearMap.id_apply,
    mul_one, ofGroup_mul_single, ribbonElementInv]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  group

/-- The inverse of the ribbon element of the double by the formula `∑ R₁ R₂`: it is
`∑_a δ_a a`. -/
theorem lift_mul_rMatrix :
    TensorProduct.lift (LinearMap.mul k (GroupDouble k G)) (rMatrix k G) =
      ribbonElementInv k G := by
  simp only [rMatrix, map_sum, TensorProduct.lift.tmul, LinearMap.mul_apply',
    single_mul_ofGroup, one_mul, ribbonElementInv]

/-- The values of the ribbon element: `1` at the pairs `(a, a⁻¹)` and `0` elsewhere. -/
theorem ribbonElement_apply (p : G × G) :
    (ribbonElement k G : G × G → k) p = if p.2 = p.1⁻¹ then 1 else 0 := by
  rw [ribbonElement, sum_apply', Finset.sum_eq_single p.1]
  · simp only [single_apply, Prod.ext_iff, true_and]
  · intro g _ hg
    rw [single_apply, if_neg fun h => hg (congrArg Prod.fst h).symm]
  · simp

/-- The values of the inverse of the ribbon element: `1` at the pairs `(a, a)` and `0`
elsewhere. -/
theorem ribbonElementInv_apply (p : G × G) :
    (ribbonElementInv k G : G × G → k) p = if p.2 = p.1 then 1 else 0 := by
  rw [ribbonElementInv, sum_apply', Finset.sum_eq_single p.1]
  · simp only [single_apply, Prod.ext_iff, true_and]
  · intro g _ hg
    rw [single_apply, if_neg fun h => hg (congrArg Prod.fst h).symm]
  · simp

variable (k G) in
/-- The pairing `L(x, y) = ∑_{a, b} x(a, b) y(b⁻¹, a⁻¹)` on the double, dual to its clasp
element `∑_{a, b} δ_{b⁻¹} a⁻¹ ⊗ δ_a b`. -/
noncomputable def claspPairing : GroupDouble k G →ₗ[k] GroupDouble k G →ₗ[k] k :=
  ∑ p : G × G, (LinearMap.mul k k).compl₁₂
    (LinearMap.proj p : GroupDouble k G →ₗ[k] k)
    (LinearMap.proj (p.2⁻¹, p.1⁻¹) : GroupDouble k G →ₗ[k] k)

/-- The pairing in coordinates. -/
theorem claspPairing_apply (x y : GroupDouble k G) :
    claspPairing k G x y = ∑ p : G × G, (x : G × G → k) p * (y : G × G → k) (p.2⁻¹, p.1⁻¹) := by
  simp only [claspPairing, LinearMap.sum_apply]
  rfl

/-- The pairing with a basis vector on the left: `L(δ_a b, y) = y(b⁻¹, a⁻¹)`. -/
theorem claspPairing_single_left (a b : G) (y : GroupDouble k G) :
    claspPairing k G (single k a b) y = (y : G × G → k) (b⁻¹, a⁻¹) := by
  rw [claspPairing_apply, Finset.sum_eq_single (a, b)]
  · rw [single_apply, if_pos rfl, one_mul]
  · intro p _ hp
    rw [single_apply, if_neg hp, zero_mul]
  · simp

/-- The two families of the clasp element are dual for the pairing:
`L(δ_a b, δ_{d⁻¹} c⁻¹)` is `1` for `(a, b) = (c, d)` and `0` otherwise. -/
theorem claspPairing_single_single (a b c d : G) :
    claspPairing k G (single k a b) (single k d⁻¹ c⁻¹) =
      if (a, b) = (c, d) then 1 else 0 := by
  rw [claspPairing_single_left, single_apply]
  refine if_congr ?_ rfl rfl
  simp only [Prod.mk.injEq, inv_inj]
  exact and_comm

/-- The pairing with the ribbon element: `L(r, y) = ∑_a y(a, a⁻¹)`. -/
theorem claspPairing_ribbonElement (y : GroupDouble k G) :
    claspPairing k G (ribbonElement k G) y = ∑ a : G, (y : G × G → k) (a, a⁻¹) := by
  simp only [ribbonElement, map_sum, LinearMap.sum_apply, claspPairing_single_left, inv_inv]

/-- The pairing with the inverse of the ribbon element: `L(r⁻¹, y) = ∑_a y(a, a)`. -/
theorem claspPairing_ribbonElementInv (y : GroupDouble k G) :
    claspPairing k G (ribbonElementInv k G) y = ∑ a : G, (y : G × G → k) (a, a) := by
  simp only [ribbonElementInv, map_sum, LinearMap.sum_apply, claspPairing_single_left]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => rfl

/-- The two pairings differ on a basis vector `δ_a a` with `a ≠ a⁻¹`: the pairing with the
ribbon element vanishes there and the pairing with its inverse is `1`. -/
theorem claspPairing_ribbonElement_single_self {a : G} (ha : a ≠ a⁻¹) :
    claspPairing k G (ribbonElement k G) (single k a a) = 0 ∧
      claspPairing k G (ribbonElementInv k G) (single k a a) = 1 := by
  constructor
  · rw [claspPairing_ribbonElement]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [single_apply, if_neg]
    intro h
    have h1 : g = a := congrArg Prod.fst h
    have h2 : g⁻¹ = a := congrArg Prod.snd h
    rw [h1] at h2
    exact ha h2.symm
  · rw [claspPairing_ribbonElementInv, Finset.sum_eq_single a]
    · rw [single_apply, if_pos rfl]
    · intro g _ hg
      rw [single_apply, if_neg fun h => hg (congrArg Prod.fst h)]
    · simp

end HopfAlgebra.GroupDouble

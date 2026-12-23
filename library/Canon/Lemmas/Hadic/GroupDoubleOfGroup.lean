/-
The Drinfeld double of a finite group over a power series ring: the formula of the inverse of
the ribbon element with a group element in the place of the balanced element.
-/
import Canon.Lemmas.Hadic.GroupDouble

/-!
# The element `∑ R₂ g R₁` of the double of a finite group, for a group element `g`

Let `G` be a finite group and `k` a commutative ring.  In the Drinfeld double `D(G)` over the
power series ring `k⟦X⟧`, with the universal R-matrix `R = ∑ δ_x ⊗ x`, the formula `∑ R₂ g R₁`
of the inverse of the ribbon element is evaluated at a group element `g` of `G`, which is central
in `D(G)` only when it is central in `G`:

* `∑ R₂ g R₁ = ∑ x g δ_x = ∑ δ_{x g x g⁻¹ x⁻¹} (x g)`
  (`Hadic.GroupDouble.lift_flip_mul_ofGroup_rMatrix`);
* its pairing with `y` under the clasp form `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)` is
  `∑ y(a, a⁻¹ g a²)` (`Hadic.GroupDouble.claspForm_lift_flip_mul_ofGroup_rMatrix`).

For `g = 1` these are the inverse `∑ δ_a a` of the ribbon element of `D(G)` and the form
`y ↦ ∑ y(a, a)`.
-/

open PowerSeries TensorProduct HopfAlgebra

namespace Hadic

namespace GroupDouble

variable (k : Type*) [CommRing k] (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The formula `∑ R₂ g R₁` for the universal R-matrix of `D(G)` and a group element `g`: it is
`∑ x g δ_x = ∑ δ_{x g x g⁻¹ x⁻¹} (x g)`. -/
theorem lift_flip_mul_ofGroup_rMatrix (g : G) :
    TensorProduct.lift ((LinearMap.mul k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).flip.compl₁₂
        LinearMap.id (LinearMap.mulRight k⟦X⟧ (HopfAlgebra.GroupDouble.ofGroup k⟦X⟧ g)))
      (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G) =
      ∑ x : G, HopfAlgebra.GroupDouble.single k⟦X⟧ (x * g * x * g⁻¹ * x⁻¹) (x * g) := by
  simp only [HopfAlgebra.GroupDouble.rMatrix, map_sum, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mulRight_apply,
    LinearMap.mul_apply', LinearMap.id_apply, HopfAlgebra.GroupDouble.ofGroup_mul_ofGroup,
    HopfAlgebra.GroupDouble.ofGroup_mul_single, mul_one, mul_inv_rev, ← mul_assoc]

/-- The clasp form paired with a sum of basis elements `δ_{a x} (b x)` on the left: the sum of
the values at the pairs `((b x)⁻¹, (a x)⁻¹)`. -/
theorem claspForm_sum_single {ι : Type*} (s : Finset ι) (a b : ι → G)
    (h : ∑ x ∈ s, HopfAlgebra.GroupDouble.single k⟦X⟧ (a x) (b x) ∈
      closure k (Subalgebra.toSubmodule (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))))
    (y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
    claspForm k G ⟨∑ x ∈ s, HopfAlgebra.GroupDouble.single k⟦X⟧ (a x) (b x), h⟩ y =
      ∑ x ∈ s, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) ((b x)⁻¹, (a x)⁻¹) := by
  change HopfAlgebra.GroupDouble.claspPairing k⟦X⟧ G
    (∑ x ∈ s, HopfAlgebra.GroupDouble.single k⟦X⟧ (a x) (b x))
      (y : HopfAlgebra.GroupDouble k⟦X⟧ G) = _
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun x _ => HopfAlgebra.GroupDouble.claspPairing_single_left _ _ _

/-- The clasp form paired with `∑ R₂ g R₁`, for a group element `g`, is the form
`y ↦ ∑ y(a, a⁻¹ g a²)`. -/
theorem claspForm_lift_flip_mul_ofGroup_rMatrix (g : G)
    (h : TensorProduct.lift ((LinearMap.mul k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).flip.compl₁₂
        LinearMap.id (LinearMap.mulRight k⟦X⟧ (HopfAlgebra.GroupDouble.ofGroup k⟦X⟧ g)))
      (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G) ∈
      closure k (Subalgebra.toSubmodule (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))))
    (y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
    claspForm k G ⟨_, h⟩ y =
      ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a⁻¹ * g * a * a) := by
  have e : ∀ h', claspForm k G ⟨TensorProduct.lift
      ((LinearMap.mul k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).flip.compl₁₂
        LinearMap.id (LinearMap.mulRight k⟦X⟧ (HopfAlgebra.GroupDouble.ofGroup k⟦X⟧ g)))
      (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G), h'⟩ y =
      ∑ x : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G)
        ((x * g)⁻¹, (x * g * x * g⁻¹ * x⁻¹)⁻¹) := by
    rw [lift_flip_mul_ofGroup_rMatrix]
    exact fun h' => claspForm_sum_single k G Finset.univ _ _ h' y
  rw [e h]
  refine Fintype.sum_equiv ((Equiv.mulRight g).trans (Equiv.inv G)) _ _ fun x => ?_
  have e1 : ((Equiv.mulRight g).trans (Equiv.inv G)) x = (x * g)⁻¹ := rfl
  rw [e1]
  group

end GroupDouble

end Hadic

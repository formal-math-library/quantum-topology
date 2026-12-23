import Canon.Lemmas.Links2.FrobeniusExtension.Multiplication
import Canon.Published2.FrobeniusExtension.System

/-!
# The element `∑ x i ⊗ y i` of a Frobenius system

Let `(E, x, y)` be a Frobenius system of the ring extension `A/S`. An element of `A` moves through
the element `∑ x i ⊗ y i` of `A ⊗_S A`.

## Main definition

* `Published2.FrobeniusSystem.hom`: the map `E` as a morphism of bimodules.
-/

open CategoryTheory TensorProduct ModuleCat.Algebra Subfactor

universe w u

namespace Published2.FrobeniusSystem

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]
  {f : S →ₐ[k] A} (F : FrobeniusSystem f)

/-- The map `E` of a Frobenius system as a morphism of `S`-`S`-bimodules. -/
noncomputable def hom : algBimod f f ⟶ regularBimod k S :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun a => regularBimod.equiv k S (F.E ((algBimod.equiv f f).symm a)))
      (fun a b => by rw [map_add, map_add, map_add]))
    (fun s t a => by
      simp only [AddMonoidHom.mk'_apply]
      rw [algBimod.equiv_symm_smul, F.map_mul_mul, regularBimod.smul_equiv])

theorem hom_equiv (a : A) :
    F.hom.hom (algBimod.equiv f f a) = regularBimod.equiv k S (F.E a) := rfl

/-- An element `a` of `A` moves through the element `∑ x i ⊗ y i`:
`∑ c a x i ⊗ y i = ∑ c x i ⊗ y i a`. -/
theorem sum_mul_tmul (c a : A) :
    ∑ i, bimodTensor.tmul (algBimod.equiv f f (c * a * F.x i)) (algBimod.equiv f f (F.y i)) =
      ∑ i, bimodTensor.tmul (algBimod.equiv f f (c * F.x i))
        (algBimod.equiv f f (F.y i * a)) := by
  have hl (b : A) (y : algBimod f f) : bimodTensor.tmul (algBimod.equiv f f (c * b)) y =
      ∑ j, bimodTensor.tmul (algBimod.equiv f f (c * F.x j * f (F.E (F.y j * b)))) y := by
    conv_lhs => rw [← F.sum_mul_map b, Finset.mul_sum, map_sum, ← bimodTensor.tmulₗ_apply, map_sum,
      LinearMap.sum_apply]
    simp only [mul_assoc]
    rfl
  have hr (b : A) (x : algBimod f f) : bimodTensor.tmul x (algBimod.equiv f f b) =
      ∑ i, bimodTensor.tmul x (algBimod.equiv f f (f (F.E (b * F.x i)) * F.y i)) := by
    conv_lhs => rw [← F.sum_map_mul b, map_sum, ← bimodTensor.tmulₗ_apply, map_sum]
    rfl
  simp only [mul_assoc c, hl (a * _), hr (_ * a)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc c, tmul_mul_extension, mul_assoc (F.y j)]

end Published2.FrobeniusSystem

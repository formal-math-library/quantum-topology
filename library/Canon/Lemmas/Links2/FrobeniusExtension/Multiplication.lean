import Canon.Lemmas.Subfactor.BimoduleTensor

/-!
# The multiplication of a ring extension as a map of bimodules

For a homomorphism `f : S → A` of algebras the ring `A` is an `S`-`S`-bimodule, and its product is
a map `A ⊗_S A → A` of `S`-`S`-bimodules.

## Main definition

* `Published2.extensionMul f`: this map.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra Subfactor

universe w u

namespace Published2

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]

/-- The product of `A` as a bilinear map on the `S`-`S`-bimodule `A`. -/
noncomputable def extensionMulAux (f : S →ₐ[k] A) :
    algBimod f f →ₗ[k] algBimod f f →ₗ[k] algBimod f f :=
  LinearMap.mk₂ k
    (fun a b => algBimod.equiv f f ((algBimod.equiv f f).symm a * (algBimod.equiv f f).symm b))
    (fun a a' b => by rw [map_add, add_mul, map_add])
    (fun c a b => by
      rw [algBimod.equiv_symm_base_smul, smul_mul_assoc, algBimod.equiv_base_smul])
    (fun a b b' => by rw [map_add, mul_add, map_add])
    (fun c a b => by
      rw [algBimod.equiv_symm_base_smul, mul_smul_comm, algBimod.equiv_base_smul])

theorem extensionMulAux_apply (f : S →ₐ[k] A) (a b : algBimod f f) :
    extensionMulAux f a b =
      algBimod.equiv f f ((algBimod.equiv f f).symm a * (algBimod.equiv f f).symm b) :=
  rfl

/-- The product of `A` as a map `A ⊗_S A → A`, `a ⊗ b ↦ a b`, of `S`-`S`-bimodules. -/
noncomputable def extensionMul (f : S →ₐ[k] A) :
    bimodTensor (algBimod f f) (algBimod f f) ⟶ algBimod f f :=
  bimodTensor.homMk (bimodTensor.liftK (extensionMulAux f) (fun a s b => by
      simp only [extensionMulAux_apply, algBimod.equiv_symm_smul, map_one, one_mul, mul_one,
        unop_op, unop_one, mul_assoc]))
    (fun s t a b => by
      simp only [bimodTensor.liftK_tmul, extensionMulAux_apply, algBimod.equiv_symm_smul,
        algBimod.smul_equiv, map_one, one_mul, mul_one, unop_one, mul_assoc])

theorem extensionMul_tmul (f : S →ₐ[k] A) (a b : A) :
    (extensionMul f).hom (bimodTensor.tmul (algBimod.equiv f f a) (algBimod.equiv f f b)) =
      algBimod.equiv f f (a * b) := by
  simp [extensionMul, extensionMulAux_apply]

/-- A factor from `S` moves across the tensor sign of `A ⊗_S A`. -/
theorem tmul_mul_extension (f : S →ₐ[k] A) (a b : A) (s : S) :
    bimodTensor.tmul (algBimod.equiv f f (a * f s)) (algBimod.equiv f f b) =
      bimodTensor.tmul (algBimod.equiv f f a) (algBimod.equiv f f (f s * b)) := by
  have h := bimodTensor.tmul_balanced (algBimod.equiv f f a) s (algBimod.equiv f f b)
  simpa only [algBimod.smul_equiv, map_one, one_mul, mul_one, unop_op, unop_one] using h

end Published2

import Canon.Lemmas.Lie.LegPair

/-!
# The action of leg notation on tensor powers of a representation

For a representation `V` of a Lie algebra `g` and a tensor `t` in `g ⊗ g` the element `t_{ij}` of
`U(g)^{⊗ n}` acts on `V^{⊗ n}` as `t` in the `i`-th and the `j`-th copy of `V`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

variable (k : Type*) [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {V : Type*}
  [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

/-- **Leg notation acts in two copies of a representation**: on the `n`-th tensor power of a
representation `V`, the element `t_{ij}` for `i ≠ j` and `t = ∑ a ⊗ b` acts by `a` on the `i`-th
copy and by `b` on the `j`-th copy of `V`, summed over the terms of `t`. -/
theorem piTensorHomMap_map_legPair {n : ℕ} {i j : Fin n} (hij : i ≠ j) {α : Type*} (s : Finset α)
    (a b : α → g) (v : Fin n → V) :
    PiTensorProduct.piTensorHomMap
        (PiTensorProduct.map (fun _ => (lift k (LieModule.toEnd k g V)).toLinearMap)
          (legPair k g n i j (∑ m ∈ s, a m ⊗ₜ[k] b m))) (PiTensorProduct.tprod k v) =
      ∑ m ∈ s, PiTensorProduct.tprod k
        (Function.update (Function.update v i ⁅a m, v i⁆) j ⁅b m, v j⁆) := by
  simp only [map_sum, LinearMap.sum_apply, legPair_tmul, legι_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, PiTensorProduct.map_tprod,
    PiTensorProduct.piTensorHomMap_tprod_tprod]
  refine congrArg _ (funext fun l => ?_)
  rcases eq_or_ne l j with rfl | hj
  · simp [Pi.mulSingle_eq_of_ne hij.symm]
  · rcases eq_or_ne l i with rfl | hi
    · simp [hij]
    · simp [hi, hj]

end UniversalEnvelopingAlgebra

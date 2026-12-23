import Canon.ClassicalLanglands.NilpotentCone

/-!
# The nilpotent cone of a split torus is zero

A tangent vector at the unit of `Spec k[X]` acts on the line of the character `x` by its value at
`x`, so it acts nilpotently in all representations only if it kills every character, that is only
if it is zero. This is why the global nilpotent cone of a torus is the zero section.

## Main results

* `HopfAlgebra.nilpotentCone_addMonoidAlgebra`: the cone of a split torus.
-/

open scoped TensorProduct

universe u w

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {X : Type w} [AddCommGroup X]

/-- The nilpotent cone of the split torus `Spec k[X]` is zero. -/
theorem nilpotentCone_addMonoidAlgebra :
    nilpotentCone k (AddMonoidAlgebra k X) = {0} := by
  refine Set.ext fun ξ => ⟨fun hξ => ?_, ?_⟩
  · refine PointDerivation.ext fun a => ?_
    rw [map_zero, LinearMap.zero_apply]
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg, add_zero]
    | single x c =>
      let χ : AddMonoidAlgebra k X := AddMonoidAlgebra.single x 1
      let M : FDComod k (AddMonoidAlgebra k X) :=
        { carrier := k
          coact := (TensorProduct.mk k k (AddMonoidAlgebra k X)).flip χ
          coassoc := LinearMap.ext_ring (by simp [χ])
          counit := LinearMap.ext_ring (by simp [χ]) }
      obtain ⟨n, hn⟩ := hξ M
      have hact : PointDerivation.differential M ξ =
          (PointDerivation.toForm k _ ξ χ • LinearMap.id : Module.End k k) :=
        LinearMap.ext_ring (by
          change TensorProduct.rid k k ((PointDerivation.toForm k _ ξ).lTensor k (M.coact (1 : k))) = _
          simp [M])
      have hχ : PointDerivation.toForm k _ ξ χ = 0 := by
        rw [hact] at hn
        have := LinearMap.congr_fun hn (1 : k)
        rw [← Module.End.one_eq_id, smul_pow, one_pow] at this
        exact (IsNilpotent.eq_zero ⟨n, by simpa using this⟩)
      have hc : (AddMonoidAlgebra.single x c : AddMonoidAlgebra k X) = c • χ := by
        simp [χ]
      rw [hc, map_smul, hχ, smul_zero]
  · rintro rfl M
    refine ⟨1, ?_⟩
    ext m
    simp

end HopfAlgebra

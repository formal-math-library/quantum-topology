import Canon.RingTheory.Frobenius.Form
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Induction is left adjoint to restriction

For a ring `A` on which a ring `B` acts through the ring map `b ↦ b • 1`, the induction functor
`M ↦ A ⊗_B M` from `B`-modules to `A`-modules is left adjoint to the restriction of scalars.

* `ModuleCat.inductionHomEquiv`: the bijection between the `A`-linear maps `A ⊗_B M → N` and the
  `B`-linear maps `M → N`, which sends `g` to `m ↦ g(1 ⊗ m)`.
* `ModuleCat.inductionRestrictScalarsAdj`: the adjunction.
-/

universe u v w

open CategoryTheory TensorProduct

namespace ModuleCat

variable {B : Type u} {A : Type v} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- The bijection between the `A`-linear maps `A ⊗_B M → N` and the `B`-linear maps from `M` to
the restriction of `N`: a map `g` corresponds to `m ↦ g(1 ⊗ m)`. -/
noncomputable def inductionHomEquiv (M : ModuleCat.{max v w} B) (N : ModuleCat.{max v w} A) :
    ((induction B A).obj M ⟶ N) ≃
      (M ⟶ (restrictScalars (RingHom.smulOneHom : B →+* A)).obj N) where
  toFun g :=
    let g' : Module.Induced B A M →ₗ[A] N := g.hom
    ofHom (Y := (restrictScalars (RingHom.smulOneHom : B →+* A)).obj N)
      { toFun := fun m => g' (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] m))
        map_add' := fun m m' => by
          rw [tmul_add, Submodule.Quotient.mk_add, map_add]
          rfl
        map_smul' := fun b m => by
          change g' (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] (b • m))) =
            (b • (1 : A)) • g' (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] m))
          rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul, mul_one]
          congr 1
          have h : (Submodule.Quotient.mk (((1 : A) * (b • 1)) ⊗ₜ[ℤ] m) :
              Module.Induced B A M) = Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] (b • m)) :=
            (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(1, b, m), rfl⟩)
          rw [one_mul] at h
          exact h.symm }
  invFun φ :=
    let φ' : M →ₗ[ℤ] N := (φ.hom.toAddMonoidHom : M →+ N).toIntLinearMap
    ofHom <| Submodule.liftQ _
      (AlgebraTensorModule.lift (LinearMap.toSpanSingleton A (M →ₗ[ℤ] N) φ'))
      (Submodule.span_le.2 <| by
        rintro _ ⟨⟨a, b, m⟩, rfl⟩
        have h : φ' (b • m) = (b • (1 : A)) • φ' m := φ.hom.map_smul b m
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
        change (a * (b • 1)) • φ' m - a • φ' (b • m) = 0
        rw [h, mul_smul, sub_self])
  left_inv g := hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun a m => by
      let g' : Module.Induced B A M →ₗ[A] N := g.hom
      change a • g' (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] m)) =
        g' (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m))
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul, mul_one]
  right_inv φ := hom_ext <| LinearMap.ext fun m => by
    let φ' : M →ₗ[ℤ] N := (φ.hom.toAddMonoidHom : M →+ N).toIntLinearMap
    change (1 : A) • φ' m = φ' m
    exact one_smul A _

/-- The induction functor `M ↦ A ⊗_B M` is left adjoint to the restriction of scalars along
`b ↦ b • 1`. -/
noncomputable def inductionRestrictScalarsAdj :
    induction.{u, v, max v w} B A ⊣
      restrictScalars.{max v w} (RingHom.smulOneHom : B →+* A) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := inductionHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => hom_ext <|
        Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

end ModuleCat

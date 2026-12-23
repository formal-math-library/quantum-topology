import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.Shift
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The category of graded modules over a graded algebra is linear

For an algebra `A` over a commutative ring `k` with a `ℤ`-grading `𝒜` by `k`-submodules, the
degree-preserving linear maps between two graded `A`-modules form a `k`-module: a scalar `r`
multiplies a map `f` to `x ↦ r • f x`, where `r` acts on a module through its image in `A`.
This makes `GradedModuleCatB 𝒜` a `k`-linear category. The homomorphisms `M⟦-n⟧ ⟶ N` and
`M ⟶ N⟦n⟧` are the same linear maps.
-/

universe u v

open CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- The product of a scalar `r` of the ground ring and a degree-preserving linear map `f` of
graded modules over a graded algebra: the map `x ↦ r • f x`, where `r` acts on a module
through its image in the algebra. -/
def smulHom (r : k) {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) : M ⟶ N :=
  ⟨{ toFun := fun x => algebraMap k A r • f.1 x
     map_add' := fun x y => by rw [map_add, smul_add]
     map_smul' := fun a x => by
       rw [RingHom.id_apply, map_smul, smul_smul, smul_smul, Algebra.commutes] },
    fun n x hx => by
      have h := N.smul_mem (SetLike.algebraMap_mem_graded 𝒜 r) (f.2 n x hx)
      rwa [zero_add] at h⟩

/-- Multiplying a homomorphism of graded modules by the scalar `1` does not change it. -/
theorem one_smulHom {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) : smulHom (1 : k) f = f :=
  hom_ext_apply fun x => by
    change algebraMap k A 1 • f.1 x = f.1 x
    rw [map_one, one_smul]

/-- Multiplying a homomorphism of graded modules by a product of scalars is multiplying it by
the two scalars in turn. -/
theorem mul_smulHom {M N : GradedModuleCatB 𝒜} (r s : k) (f : M ⟶ N) :
    smulHom (r * s) f = smulHom r (smulHom s f) :=
  hom_ext_apply fun x => by
    change algebraMap k A (r * s) • f.1 x = algebraMap k A r • algebraMap k A s • f.1 x
    rw [map_mul, mul_smul]

/-- A scalar multiple of the zero homomorphism of graded modules is zero. -/
theorem smulHom_zero {M N : GradedModuleCatB 𝒜} (r : k) : smulHom r (0 : M ⟶ N) = 0 :=
  hom_ext_apply fun x => by
    change algebraMap k A r • (0 : M ⟶ N).1 x = (0 : M ⟶ N).1 x
    rw [zero_val, LinearMap.zero_apply, smul_zero]

/-- Multiplying homomorphisms of graded modules by a scalar is additive. -/
theorem smulHom_add {M N : GradedModuleCatB 𝒜} (r : k) (f g : M ⟶ N) :
    smulHom r (f + g) = smulHom r f + smulHom r g :=
  hom_ext_apply fun x => by
    change algebraMap k A r • (f + g).1 x = (smulHom r f + smulHom r g).1 x
    rw [add_val, add_val, LinearMap.add_apply, LinearMap.add_apply, smul_add]
    rfl

/-- Multiplying a homomorphism of graded modules by a sum of scalars gives the sum of the
multiples. -/
theorem add_smulHom {M N : GradedModuleCatB 𝒜} (r s : k) (f : M ⟶ N) :
    smulHom (r + s) f = smulHom r f + smulHom s f :=
  hom_ext_apply fun x => by
    change algebraMap k A (r + s) • f.1 x = (smulHom r f + smulHom s f).1 x
    rw [add_val, LinearMap.add_apply, map_add, add_smul]
    rfl

/-- Multiplying a homomorphism of graded modules by the scalar `0` gives zero. -/
theorem zero_smulHom {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) : smulHom (0 : k) f = 0 :=
  hom_ext_apply fun x => by
    change algebraMap k A 0 • f.1 x = (0 : M ⟶ N).1 x
    rw [map_zero, zero_smul, zero_val, LinearMap.zero_apply]

/-- A scalar multiple of a homomorphism of graded modules, followed by a second homomorphism,
is the scalar multiple of the composite. -/
theorem smulHom_comp {M N P : GradedModuleCatB 𝒜} (r : k) (f : M ⟶ N) (g : N ⟶ P) :
    smulHom r f ≫ g = smulHom r (f ≫ g) :=
  hom_ext_apply fun x => by
    change g.1 (algebraMap k A r • f.1 x) = algebraMap k A r • g.1 (f.1 x)
    rw [map_smul]

/-- The category of graded modules over a graded algebra over a commutative ring `k` is
`k`-linear: a scalar `r` multiplies a morphism `f` to the map `x ↦ r • f x`. -/
instance instLinear : Linear k (GradedModuleCatB 𝒜) where
  homModule _ _ :=
    { smul := fun r f => smulHom r f
      one_smul := one_smulHom
      mul_smul := mul_smulHom
      smul_zero := smulHom_zero
      smul_add := smulHom_add
      add_smul := add_smulHom
      zero_smul := zero_smulHom }
  smul_comp _ _ _ := smulHom_comp
  comp_smul _ _ _ _ _ _ := hom_ext_apply fun _ => rfl

/-- A scalar multiple of a morphism of graded modules is the map `x ↦ r • f x`. -/
theorem smul_val_apply (r : k) {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) (x : M) :
    (r • f).1 x = algebraMap k A r • f.1 x :=
  rfl

/-- The homomorphisms of graded modules from the shift of `M` down by `n` to `N` are the
homomorphisms from `M` to the shift of `N` up by `n`: both are the linear maps `M → N` that
lower the degree by `n`. -/
def homShiftEquiv (M N : GradedModuleCatB 𝒜) (n : ℤ) : (M⟦-n⟧ ⟶ N) ≃ₗ[k] (M ⟶ N⟦n⟧) where
  toFun f := ⟨f.1, fun m x hx => f.2 (m - n) x (by
    change x ∈ M.deg (m - n - -n)
    rwa [sub_neg_eq_add, sub_add_cancel])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨g.1, fun m x hx => by
    have h := g.2 (m + n) x (by
      change x ∈ M.deg (m - -n) at hx
      rwa [sub_neg_eq_add] at hx)
    change g.1 x ∈ N.deg (m + n - n) at h
    rwa [add_sub_cancel_right] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

end GradedModuleCatB

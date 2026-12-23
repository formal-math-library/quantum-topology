/-
Modules over an algebra as modules in the category of modules over the ground ring.
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Modules over an algebra as modules in the category of modules over the ground ring

A `k`-algebra `R` is an algebra in the monoidal category of `k`-modules, and the modules over it in
this category are the `R`-modules.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory MonObj TensorProduct

universe u

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- A `k`-algebra as an algebra in the category of `k`-modules. -/
abbrev algebraObject : ModuleCat.{u} k :=
  (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k R)).X

namespace AlgebraModules

/-- The action of `R` on an `R`-module. -/
def smulMap (N : ModuleCat.{u} R) :
    algebraObject k R ⊗ (ModuleCat.restrictScalars (algebraMap k R)).obj N ⟶
      (ModuleCat.restrictScalars (algebraMap k R)).obj N :=
  ModuleCat.MonoidalCategory.tensorLift (M₁ := algebraObject k R)
    (M₂ := (ModuleCat.restrictScalars (algebraMap k R)).obj N)
    (M₃ := (ModuleCat.restrictScalars (algebraMap k R)).obj N)
    (fun r n => (show R from r) • (show N from n))
    (fun r s n => add_smul (show R from r) (show R from s) (show N from n))
    (fun c r n => by
      change (c • show R from r) • (show N from n) =
        algebraMap k R c • (show R from r) • (show N from n)
      rw [Algebra.smul_def, mul_smul])
    (fun r m n => smul_add (show R from r) (show N from m) (show N from n))
    (fun c r n => by
      change (show R from r) • algebraMap k R c • (show N from n) =
        algebraMap k R c • (show R from r) • (show N from n)
      rw [← mul_smul, ← mul_smul, Algebra.commutes])

/-- An `R`-module is a module over `R` in the category of `k`-modules. -/
abbrev modObj (N : ModuleCat.{u} R) :
    ModObj (algebraObject k R) ((ModuleCat.restrictScalars (algebraMap k R)).obj N) where
  smul := smulMap k R N
  one_smul := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
  mul_smul := ModuleCat.MonoidalCategory.tensor_ext₃' fun r s n =>
    mul_smul (show R from r) (show R from s) (show N from n)

/-- The functor from `R`-modules to modules over `R` in the category of `k`-modules. -/
def toMod : ModuleCat.{u} R ⥤ Mod (ModuleCat.{u} k) (algebraObject k R) where
  obj N :=
    { X := (ModuleCat.restrictScalars (algebraMap k R)).obj N
      mod := modObj k R N }
  map {N N'} f :=
    letI := modObj k R N
    letI := modObj k R N'
    Mod.Hom.mk' ((ModuleCat.restrictScalars (algebraMap k R)).map f)
      (ModuleCat.MonoidalCategory.tensor_ext fun r n =>
        map_smul f.hom (show R from r) (show N from n))

instance : (toMod k R).Faithful where
  map_injective h := (ModuleCat.restrictScalars (algebraMap k R)).map_injective
    (congrArg (fun f => Mod.Hom.hom f) h)

instance : (toMod k R).Full where
  map_surjective f :=
    ⟨ModuleCat.ofHom
      { toFun := f.hom.hom
        map_add' := f.hom.hom.map_add
        map_smul' r n := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (IsModHom.smul_hom (A := algebraObject k R) (f := f.hom)))
          ((show algebraObject k R from r) ⊗ₜ[k] n) }, rfl⟩

variable (M : Mod (ModuleCat.{u} k) (algebraObject k R))

/-- The action of `R` on a module over `R` in the category of `k`-modules. -/
abbrev act : R ⊗[k] M.X →ₗ[k] M.X :=
  γ[algebraObject k R, M.X].hom

theorem act_one (m : M.X) : act k R M ((1 : R) ⊗ₜ m) = m := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ModObj.one_smul (M := algebraObject k R) M.X)) ((1 : k) ⊗ₜ[k] m)
  have h1 : act k R M (algebraMap k R 1 ⊗ₜ m) = (1 : k) • m := h
  rwa [map_one, one_smul] at h1

theorem act_algebraMap (c : k) (m : M.X) : act k R M (algebraMap k R c ⊗ₜ m) = c • m := by
  rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul', map_smul, act_one]

theorem act_mul (r s : R) (m : M.X) :
    act k R M ((r * s) ⊗ₜ m) = act k R M (r ⊗ₜ act k R M (s ⊗ₜ m)) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ModObj.mul_smul (M := algebraObject k R) M.X)) ((r ⊗ₜ[k] s) ⊗ₜ[k] m)

/-- The `R`-module of a module over `R` in the category of `k`-modules. -/
abbrev module : Module R M.X :=
  letI : SMul R M.X := ⟨fun r m => act k R M (r ⊗ₜ m)⟩
  Module.ofMinimalAxioms (fun r m n => (congrArg _ (tmul_add r m n)).trans (map_add _ _ _))
    (fun r s m => (congrArg _ (add_tmul r s m)).trans (map_add _ _ _)) (act_mul k R M)
    (act_one k R M)

instance : (toMod k R).EssSurj where
  mem_essImage M := by
    let := module k R M
    let N := (ModuleCat.restrictScalars (algebraMap k R)).obj (ModuleCat.of R M.X)
    let e' : N ≃ₗ[k] M.X :=
      { toFun m := m
        invFun m := m
        map_add' _ _ := rfl
        map_smul' c m := act_algebraMap k R M c m }
    let e : N ≅ M.X := e'.toModuleIso
    exact ⟨ModuleCat.of R M.X, ⟨{
      hom := Mod.Hom.mk' e.hom (ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)
      inv := Mod.Hom.mk' e.inv (ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)
      hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
      inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id }⟩⟩

instance : (toMod k R).IsEquivalence where

end AlgebraModules

/-- The modules over a `k`-algebra `R` are the modules over `R` in the category of `k`-modules. -/
def moduleCatEquivMod : ModuleCat.{u} R ≌ Mod (ModuleCat.{u} k) (algebraObject k R) :=
  (AlgebraModules.toMod k R).asEquivalence

end Published3

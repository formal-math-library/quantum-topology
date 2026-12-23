/-
Tensor products of a module over an algebra with a module over the ground ring.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensor products with a module over the ground ring

Let `A` be an algebra over a commutative ring `S`, `M` an `A`-module and `V` an `S`-module.

* `finite_tensor`: if `M` and `V` are finitely generated, then so is the `A`-module `M ⊗[S] V`.
* `ext_left`, `ext_right`: additive maps from a tensor product are equal when they agree on the
  pure tensors with a given left or right factor.
* `hom_ext`: morphisms of finitely generated modules are equal when the additive maps are.
* `scalars`: a finitely generated `A`-module as an `S`-module.
-/

open CategoryTheory TensorProduct

namespace Published2.ScalarAction

section Scalars

variable (S : Type*) [CommRing S] {A : Type*} [Ring A] [Algebra S A] (M : FGModuleCat A)

/-- A module over an `S`-algebra as an `S`-module. -/
abbrev scalars : Module S M :=
  Module.restrictScalars S A M

theorem isScalarTower_scalars : letI := scalars S M; IsScalarTower S A M :=
  IsScalarTower.restrictScalars S A M

end Scalars

section Extensionality

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] {f g : M ⊗[R] N →+ P}

/-- Additive maps from a tensor product are equal when for each left factor they agree on the
pure tensors with this factor. -/
theorem ext_left (h : ∀ m, f.comp (TensorProduct.mk R M N m).toAddMonoidHom =
    g.comp (TensorProduct.mk R M N m).toAddMonoidHom) : f = g := by
  ext x
  induction x with
  | zero => simp
  | tmul m n => exact DFunLike.congr_fun (h m) n
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Additive maps from a tensor product are equal when for each right factor they agree on the
pure tensors with this factor. -/
theorem ext_right (h : ∀ n, f.comp ((TensorProduct.mk R M N).flip n).toAddMonoidHom =
    g.comp ((TensorProduct.mk R M N).flip n).toAddMonoidHom) : f = g :=
  ext_left fun m => AddMonoidHom.ext fun n => DFunLike.congr_fun (h n) m

/-- Morphisms of finitely generated modules are equal when their additive maps are. -/
theorem hom_ext {A : Type*} [Ring A] {M N : FGModuleCat A} {f g : M ⟶ N}
    (h : f.hom.hom.toAddMonoidHom = g.hom.hom.toAddMonoidHom) : f = g :=
  FGModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective h)

end Extensionality

variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

/-- The tensor product of a finitely generated module over an algebra with a finitely generated
module over the ground ring is finitely generated over the algebra. -/
theorem finite_tensor (M V : Type*) [AddCommGroup M] [Module A M] [Module S M]
    [IsScalarTower S A M] [Module.Finite A M] [AddCommGroup V] [Module S V]
    [Module.Finite S V] : Module.Finite A (M ⊗[S] V) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := S) (M := V)
  let f : (Fin n → M) →ₗ[A] M ⊗[S] V :=
    LinearMap.lsum A (fun _ => M) ℕ fun i => (AlgebraTensorModule.mk S A M V).flip (v i)
  have hf (i : Fin n) (m : M) : f (Pi.single i m) = m ⊗ₜ v i := by
    simp [f, Pi.single_apply, ite_tmul]
  have h (x : V) : ∀ m : M, m ⊗ₜ[S] x ∈ LinearMap.range f := by
    induction hv.ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun m => ⟨_, hf i m⟩
    | zero => exact fun m => by simp
    | add x y _ _ hx hy => exact fun m => by rw [tmul_add]; exact add_mem (hx m) (hy m)
    | smul s x _ hx => exact fun m => by rw [← smul_tmul]; exact hx _
  refine Module.Finite.of_surjective f (LinearMap.range_eq_top.1 (top_unique fun x _ => ?_))
  induction x with
  | zero => exact zero_mem _
  | tmul m x => exact h x m
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

end Published2.ScalarAction

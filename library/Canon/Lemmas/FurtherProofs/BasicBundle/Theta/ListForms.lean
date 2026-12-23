/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Module

/-!
# Linear forms on the vacuum module from their values on lists of loops

The functions of lists of loops which are linear in each loop, and which satisfy the relations of
the affine Lie algebra at level `ℓ`, form a module of level `ℓ`: a loop acts by appending it to the
lists.  If a module has the universal property of the vacuum module, then such a function is given
by a linear form on the module, provided that it vanishes on lists ending in a regular loop and on
those ending in many copies of the loop `t⁻¹ ⊗ E`.

## Main definitions

* `BasicBundle.Theta.listFunctions κ ℓ`: the functions of lists of loops.
* `BasicBundle.Theta.appendLoop κ ℓ`: the action of the loops.

## Main results

* `BasicBundle.Theta.exists_form_of_lists`: the linear form of a function of lists.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BasicBundle.Theta

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (κ : LinearMap.BilinForm ℂ g) (ℓ : ℂ)

/-- The functions of lists of loops that are linear in each loop and satisfy the relations of the
affine Lie algebra at level `ℓ`. -/
def listFunctions : Submodule ℂ (List (LaurentSeries ℂ ⊗[ℂ] g) → ℂ) where
  carrier := {φ | (∀ u v, IsLinearMap ℂ fun X => φ (u ++ X :: v)) ∧
    ∀ u v (f h : LaurentSeries ℂ) (x y : g),
      φ (u ++ (f ⊗ₜ x) :: (h ⊗ₜ y) :: v) - φ (u ++ (h ⊗ₜ y) :: (f ⊗ₜ x) :: v) =
        φ (u ++ ((f * h) ⊗ₜ ⁅x, y⁆) :: v) +
          ℓ * (LaurentSeries.residuePairing ℂ f h * κ x y) * φ (u ++ v)}
  zero_mem' := ⟨fun _ _ => (0 : _ →ₗ[ℂ] ℂ).isLinear, by simp⟩
  add_mem' := fun hφ hψ => ⟨fun u v => ((hφ.1 u v).mk' _ + (hψ.1 u v).mk' _).isLinear,
    fun u v f h x y => by
      have h1 := hφ.2 u v f h x y
      have h2 := hψ.2 u v f h x y
      simp only [Pi.add_apply]
      linear_combination h1 + h2⟩
  smul_mem' := fun c _ hφ => ⟨fun u v => (c • (hφ.1 u v).mk' _).isLinear, fun u v f h x y => by
    have h1 := hφ.2 u v f h x y
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * h1⟩

/-- A loop acts on the functions of lists by appending it to the lists. -/
def appendLoop : LaurentSeries ℂ ⊗[ℂ] g →ₗ[ℂ] Module.End ℂ (listFunctions κ ℓ) where
  toFun X :=
    { toFun := fun φ => ⟨fun u => φ.1 (u ++ [X]), fun u v => by
          simpa using φ.2.1 u (v ++ [X]), fun u v f h x y => by
          simpa using φ.2.2 u (v ++ [X]) f h x y⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' X Y := LinearMap.ext fun φ => Subtype.ext <| funext fun u => (φ.2.1 u []).map_add X Y
  map_smul' c X := LinearMap.ext fun φ => Subtype.ext <| funext fun u => (φ.2.1 u []).map_smul c X

variable {κ ℓ}

/-- The value of the action of a loop. -/
theorem appendLoop_apply (X : LaurentSeries ℂ ⊗[ℂ] g) (φ : listFunctions κ ℓ)
    (u : List (LaurentSeries ℂ ⊗[ℂ] g)) : (appendLoop κ ℓ X φ).1 u = φ.1 (u ++ [X]) := rfl

/-- The value of the action of a list of loops. -/
theorem prod_map_appendLoop_apply (v : List (LaurentSeries ℂ ⊗[ℂ] g)) (φ : listFunctions κ ℓ)
    (u : List (LaurentSeries ℂ ⊗[ℂ] g)) :
    ((v.map (appendLoop κ ℓ)).prod φ).1 u = φ.1 (u ++ v) := by
  induction v generalizing u with
  | nil => simp
  | cons X v ih => simp [appendLoop_apply, ih]

variable {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}

/-- **The linear form of a function of lists.** -/
theorem exists_form_of_lists {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : LevelModule hκ hκs ℓ M) (v₀ : M) (E : g)
    (huniv : ∀ {N : Type} [AddCommGroup N] [Module ℂ N] (π : LevelModule hκ hκs ℓ N) (w : N),
      (∀ (f : LaurentSeries ℂ) (x : g), (∀ k < 0, f.coeff k = 0) →
        π.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0) →
      (∃ k, (π.toLieHom (loop hκ hκs (HahnSeries.single (-1) 1 ⊗ₜ E)) ^ k) w = 0) →
      ∃ G : M →ₗ[ℂ] N, G v₀ = w ∧ ∀ u y, G (ρ.toLieHom u y) = π.toLieHom u (G y))
    (Ψ : List (LaurentSeries ℂ ⊗[ℂ] g) → ℂ)
    (hlin : ∀ u v, IsLinearMap ℂ fun X => Ψ (u ++ X :: v))
    (hbr : ∀ u v (f h : LaurentSeries ℂ) (x y : g),
      Ψ (u ++ (f ⊗ₜ x) :: (h ⊗ₜ y) :: v) - Ψ (u ++ (h ⊗ₜ y) :: (f ⊗ₜ x) :: v) =
        Ψ (u ++ ((f * h) ⊗ₜ ⁅x, y⁆) :: v) +
          ℓ * (LaurentSeries.residuePairing ℂ f h * κ x y) * Ψ (u ++ v))
    (hreg : ∀ u (f : LaurentSeries ℂ) (x : g), (∀ k < 0, f.coeff k = 0) → Ψ (u ++ [f ⊗ₜ x]) = 0)
    (hnil : ∃ k, ∀ u, Ψ (u ++ List.replicate k (HahnSeries.single (-1) 1 ⊗ₜ E)) = 0) :
    ∃ ψ : Module.Dual ℂ M, ∀ u : List (LaurentSeries ℂ ⊗[ℂ] g),
      ψ ((u.map fun X => ρ.toLieHom (loop hκ hκs X)).prod v₀) = Ψ u := by
  obtain ⟨π, hπ⟩ := LaszloTheta.exists_levelModule hκ hκs
    ((TensorProduct.mk ℂ (LaurentSeries ℂ) g).compr₂ (appendLoop κ ℓ)) (ℓ := ℓ)
    fun f h x y => LinearMap.ext fun φ => Subtype.ext <| funext fun u => by
      have := φ.2.2 u [] f h x y
      simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
        Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, appendLoop_apply, List.append_assoc, List.cons_append,
        List.nil_append, List.append_nil] at this ⊢
      linear_combination this
  have hloop : ∀ X, π.toLieHom (loop hκ hκs X) = appendLoop κ ℓ X := fun X => by
    induction X with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul f x => exact hπ f x
  obtain ⟨G, hG, hGρ⟩ := huniv π ⟨Ψ, hlin, hbr⟩
    (fun f x hf => by
      rw [hloop]
      exact Subtype.ext <| funext fun u => hreg u f x hf)
    (hnil.imp fun k hk => by
      rw [hloop, ← List.prod_replicate, ← List.map_replicate]
      exact Subtype.ext <| funext fun u => (prod_map_appendLoop_apply _ _ u).trans (hk u))
  refine ⟨LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) [] ∘ₗ (listFunctions κ ℓ).subtype ∘ₗ G,
    fun u => ?_⟩
  have hGu : G ((u.map fun X => ρ.toLieHom (loop hκ hκs X)).prod v₀) =
      (u.map (appendLoop κ ℓ)).prod ⟨Ψ, hlin, hbr⟩ := by
    induction u with
    | nil => simpa using hG
    | cons X u ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hGρ, ih, hloop, List.map_cons,
        List.prod_cons, Module.End.mul_apply]
  simpa [hGu] using prod_map_appendLoop_apply u ⟨Ψ, hlin, hbr⟩ []

end BasicBundle.Theta

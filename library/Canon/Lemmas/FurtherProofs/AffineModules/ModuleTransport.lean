/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Integrable.Affine
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Canon.Lemmas.FurtherProofs.AffineModules.Module
import Canon.Lemmas.FurtherProofs.AffineModules.Transport

/-!
# Transport of modules of affine algebras

A homomorphism of Lie algebras that respects invariant forms gives one of their affine algebras, and
the modules of a level restrict along it.  Along an isomorphism an integrable module stays
integrable.

## Main definitions

* `LieAlgebra.AffineLaurent.mapLinear`: the map of affine algebras.
* `LieAlgebra.AffineLaurent.LevelModule.comap`: the restriction of a module.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.comap`: restrictions of integrable modules.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

open CFT.Propagation

variable {g g' : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing g'] [LieAlgebra ℂ g']

namespace AffineLaurent

variable {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}
  {κ' : LinearMap.BilinForm ℂ g'} {hκ' : κ'.lieInvariant g'} {hκs' : κ'.IsSymm}
  (η : g →ₗ⁅ℂ⁆ g')

variable (hκ hκs hκ' hκs') in
/-- The map of affine algebras of a homomorphism, as a linear map. -/
def mapLinear : AffineLaurent κ hκ hκs →ₗ[ℂ] AffineLaurent κ' hκ' hκs' :=
  loop hκ' hκs' ∘ₗ TensorProduct.map LinearMap.id (η : g →ₗ[ℂ] g') ∘ₗ loopCoord hκ hκs +
    (centralCoord hκ hκs).smulRight (center hκ' hκs')

/-- The map of a loop. -/
theorem mapLinear_loop (u : LaurentSeries ℂ ⊗[ℂ] g) :
    mapLinear hκ hκs hκ' hκs' η (loop hκ hκs u) =
      loop hκ' hκs' (TensorProduct.map LinearMap.id (η : g →ₗ[ℂ] g') u) := by
  simp [mapLinear, (coord_loop _ _ u).1, (coord_loop _ _ u).2]

/-- The map fixes the central element. -/
theorem mapLinear_center :
    mapLinear hκ hκs hκ' hκs' η (center hκ hκs) = center hκ' hκs' := by
  simp [mapLinear, (coord_center hκ hκs).1, (coord_center hκ hκs).2]

variable (hη : ∀ x y, κ' (η x) (η y) = κ x y)

include hη in
/-- The map respects brackets. -/
theorem mapLinear_lie (u v : AffineLaurent κ hκ hκs) : mapLinear hκ hκs hκ' hκs' η ⁅u, v⁆ =
    ⁅mapLinear hκ hκs hκ' hκs' η u, mapLinear hκ hκs hκ' hκs' η v⁆ := by
  obtain ⟨l, a, rfl⟩ := exists_eq_loop_add u
  obtain ⟨m, b, rfl⟩ := exists_eq_loop_add v
  simp only [lie_add, add_lie, lie_smul, smul_lie, map_add, map_smul, center_lie,
    lie_center_eq_zero, mapLinear_center, smul_zero, add_zero]
  induction l with
  | zero => simp
  | add l l' h h' => simp only [map_add, add_lie, h, h']
  | tmul f x =>
    induction m with
    | zero => simp
    | add m m' h h' => simp only [map_add, lie_add, h, h']
    | tmul h y =>
      rw [loop_lie_loop, map_add, map_smul, mapLinear_loop, mapLinear_loop, mapLinear_loop,
        mapLinear_center]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LieHom.coe_toLinearMap]
      rw [loop_lie_loop, LieHom.map_lie, hη]

variable {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The restriction of a level module along a homomorphism that respects the forms. -/
def LevelModule.comap (ρ : LevelModule hκ' hκs' ℓ M) : LevelModule hκ hκs ℓ M :=
  ⟨{ toLinearMap := (ρ.toLieHom : _ →ₗ[ℂ] Module.End ℂ M) ∘ₗ mapLinear hκ hκs hκ' hκs' η
     map_lie' := fun {u v} => by
      exact (congrArg ρ.toLieHom (mapLinear_lie η hη u v)).trans (LieHom.map_lie _ _ _) }, by
    exact (congrArg ρ.toLieHom (mapLinear_center η)).trans ρ.map_center⟩

/-- A loop in the restricted module. -/
theorem LevelModule.comap_loop (ρ : LevelModule hκ' hκs' ℓ M) (f : LaurentSeries ℂ) (x : g) :
    (ρ.comap (hκ := hκ) (hκs := hκs) η hη).toLieHom (loop hκ hκs (f ⊗ₜ x)) =
      ρ.toLieHom (loop hκ' hκs' (f ⊗ₜ η x)) :=
  congrArg ρ.toLieHom (mapLinear_loop η _)

end AffineLaurent

namespace AffineDatum

open AffineLaurent

variable {ι : Type*} [Fintype ι] (D : AffineDatum ι g) (η : g ≃ₗ⁅ℂ⁆ g') {ℓ : ℂ} {M : Type*}
  [AddCommGroup M] [Module ℂ M]

/-- A module of the transported data as a module of the data. -/
def LevelModule.comap (ρ : (D.map η).LevelModule ℓ M) : D.LevelModule ℓ M :=
  AffineLaurent.LevelModule.comap η.toLieHom (D.map_form_apply η) ρ

/-- A loop in the module. -/
theorem LevelModule.comap_loop (ρ : (D.map η).LevelModule ℓ M) (f : LaurentSeries ℂ) (x : g) :
    (LevelModule.comap D η ρ).toLieHom (loop _ _ (f ⊗ₜ x)) = ρ.toLieHom (loop _ _ (f ⊗ₜ η x)) :=
  AffineLaurent.LevelModule.comap_loop η.toLieHom (D.map_form_apply η) ρ f x

/-- **Integrable modules** of the transported data are integrable modules of the data. -/
theorem IsIntegrable.comap {ρ : (D.map η).LevelModule ℓ M} {w : ι → ℂ} {v : M}
    (h : (D.map η).IsIntegrable ρ w v) : D.IsIntegrable (LevelModule.comap D η ρ) w v where
  pos c x hc := by
    rw [LevelModule.comap_loop]
    exact h.pos c _ hc
  raise i := by
    have := h.raise i
    rw [mono, LevelModule.comap_loop]
    exact this
  weight i := by
    have := h.weight i
    rw [mono, LevelModule.comap_loop]
    exact this
  ne_zero := h.ne_zero
  gen S hv hS := h.gen S hv fun x u hu => by
    have h1 : LinearMap.range (mapLinear D.form_inv D.form_symm (D.map η).form_inv
        (D.map η).form_symm η.toLieHom) = ⊤ := eq_top_of_loop_mem (fun f y =>
      ⟨loop _ _ (f ⊗ₜ η.symm y), (mapLinear_loop _ _).trans (by simp)⟩) ⟨_, mapLinear_center _⟩
    obtain ⟨y, rfl⟩ := h1.ge (Submodule.mem_top (x := x))
    exact hS y u hu
  nil o := by
    obtain ⟨k, hk⟩ := h.nil o
    refine ⟨k, ?_⟩
    cases o <;> rw [f, mono, LevelModule.comap_loop] <;> exact hk

end AffineDatum
end LieAlgebra

/-
Conformal blocks of isomorphic modules.
-/
import Canon.Algebra.Vertex.ConformalBlock

/-!
# Isomorphic modules

Isomorphisms of the modules at the marked points of a Riemann surface identify the conformal blocks.

## Main results

* `CFT.nonempty_conformalBlocks_equiv`: isomorphic modules have the same conformal blocks.
-/

open scoped TensorProduct
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*} [Fintype ι] [DecidableEq ι] {H H' : ι → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, AddCommGroup (H' i)]
  [∀ i, Module ℂ (H' i)] (P : InsertionData X ι)
  {ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)}
  {π : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H' i)}

/-- Maps of modules preserve the relations of conformal blocks. -/
theorem map_mem_conformalRelations (F : ∀ i, H i →ₗ[ℂ] H' i)
    (hF : ∀ i x u, F i ((ρ i).toLieHom x u) = (π i).toLieHom x (F i u)) {w : ⨂[ℂ] i, H i}
    (hw : w ∈ conformalRelations P ρ) : PiTensorProduct.map F w ∈ conformalRelations P π := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, f, c, v, hf, hc, rfl⟩ := hw
    refine Submodule.subset_span ⟨x, f, c, PiTensorProduct.map F v, hf, hc, ?_⟩
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine LinearMap.congr_fun ((PiTensorProduct.map_comp _ _).symm.trans
      ((congrArg PiTensorProduct.map (funext fun j => ?_)).trans (PiTensorProduct.map_comp _ _))) v
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self, Function.update_self]
      exact LinearMap.ext fun u => hF j _ u
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      rfl
  | zero => rw [map_zero]; exact zero_mem _
  | add w w' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul r w _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

/-- **Isomorphic modules have the same conformal blocks.** -/
theorem nonempty_conformalBlocks_equiv [CompactSpace X] [ConnectedSpace X] [Nonempty ι]
    (F : ∀ i, H i ≃ₗ[ℂ] H' i)
    (hF : ∀ i x u, F i ((ρ i).toLieHom x u) = (π i).toLieHom x (F i u)) :
    Nonempty (conformalBlocks P π ≃ₗ[ℂ] conformalBlocks P ρ) := by
  refine ⟨LinearEquiv.ofSubmodules (PiTensorProduct.congr F).dualMap _ _
    (le_antisymm ?_ fun ψ hψ => ?_)⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 fun w hw => (Submodule.mem_dualAnnihilator _).1 hφ _
      (map_mem_conformalRelations P (fun i => (F i).toLinearMap) hF hw)
  · refine ⟨(PiTensorProduct.congr F).symm.dualMap ψ, (Submodule.mem_dualAnnihilator _).2
      fun w hw => (Submodule.mem_dualAnnihilator _).1 hψ _
        (map_mem_conformalRelations P (fun i => (F i).symm.toLinearMap) (fun i x u => ?_) hw),
      LinearMap.ext fun w => congrArg ψ ((PiTensorProduct.congr F).symm_apply_apply w)⟩
    exact (F i).symm_apply_eq.2 (by rw [hF]; simp)

end CFT

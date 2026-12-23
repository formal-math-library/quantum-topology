/-
Primitive elements of the completed group algebra of loops of configurations.
-/
import Canon.Lemmas.KZ.PrimitiveSeries

/-!
# Primitive elements of the completed group algebra of loops

For loops of configurations at any base point, the coherent sequences of the group algebra that
are primitive modulo the filtration of the tensor square are those whose holonomy has every term
in the Drinfeld–Kohno Lie algebra.

## Main results

* `GroupAlgebra.map_mem_augTensor`, `GroupAlgebra.comul_mapDomain`.
* `KZ.primitive_loop_sequence_iff`.
-/

open MonoidAlgebra GroupAlgebra
open scoped TensorProduct

noncomputable section

namespace GroupAlgebra

variable {k : Type*} [Field k] {G H : Type*} [Group G] [Group H]

/-- A homomorphism of groups respects the filtration of the tensor square. -/
theorem map_mem_augTensor (f : G →* H) {d : ℕ}
    {z : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G} (hz : z ∈ Braid.augTensor k G d) :
    Algebra.TensorProduct.map (mapDomainAlgHom k k f) (mapDomainAlgHom k k f) z ∈
      Braid.augTensor k H d := by
  suffices h : Braid.augTensor k G d ≤ (Braid.augTensor k H d).comap
      (Algebra.TensorProduct.map (mapDomainAlgHom k k f) (mapDomainAlgHom k k f)).toLinearMap
    from h hz
  refine iSup₂_le fun q hq => Submodule.map₂_le.mpr fun a ha b hb => ?_
  rw [Submodule.mem_comap, TensorProduct.mk_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.map_tmul]
  exact Braid.tmul_mem_augTensor (Finset.HasAntidiagonal.mem_antidiagonal.mp hq).ge
    (mapDomain_mem_augPow f ha) (mapDomain_mem_augPow f hb)

/-- A homomorphism of groups commutes with the comultiplications of the group algebras. -/
theorem comul_mapDomain (f : G →* H) (a : MonoidAlgebra k G) :
    Coalgebra.comul (mapDomainAlgHom k k f a) =
      Algebra.TensorProduct.map (mapDomainAlgHom k k f) (mapDomainAlgHom k k f)
        (Coalgebra.comul a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | single g c => simp [mapDomainAlgHom_apply]

end GroupAlgebra

namespace KZ

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- A coherent sequence in the group algebra of loops is primitive exactly when every term of the
limit of its holonomy comes from the Drinfeld–Kohno Lie algebra. -/
theorem primitive_loop_sequence_iff (a : ℕ → MonoidAlgebra ℂ (LoopGroup x))
    {y : GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)}
    (hy : ∀ k, lin ℂ (loopHolonomy x) (a k) - y ∈
      degreeGE (HorizontalAlgebra.gradedPart ℂ n) k) :
    (∀ k, Coalgebra.comul (a k) - (a k ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] a k) ∈
        Braid.augTensor ℂ (LoopGroup x) k) ↔
      ∀ d, ∃ t ∈ DrinfeldKohnoLieAlgebra.gradedPart ℂ n d,
        toChords ℂ n t = component (HorizontalAlgebra.gradedPart ℂ n) d y := by
  obtain ⟨ψ, hψ⟩ := exists_pureHolonomy x
  let φ := mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom
  let φ' := mapDomainAlgHom ℂ ℂ ψ.toMonoidHom
  have hφ : ∀ k, φ' (φ (a k)) = a k := fun k => mapDomain_symm_loop ψ (a k)
  rw [← primitive_sequence_iff ψ.toMonoidHom hψ (fun k => φ (a k))
    (y := y) (fun k => by rw [← lin_loopHolonomy_mapDomain, hφ]; exact hy k)]
  refine forall_congr' fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have h' := map_mem_augTensor ψ.symm.toMonoidHom h
    simp only [map_sub, map_add, ← comul_mapDomain, Algebra.TensorProduct.map_tmul, map_one] at h'
    exact h'
  · have h' := map_mem_augTensor ψ.toMonoidHom h
    simp only [map_sub, map_add, ← comul_mapDomain, Algebra.TensorProduct.map_tmul, map_one] at h'
    rwa [hφ] at h'

end KZ

end

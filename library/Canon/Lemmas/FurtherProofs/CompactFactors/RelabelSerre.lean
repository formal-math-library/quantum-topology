/-
Serre's Lie algebra of a Cartan datum with its index set relabelled.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreAutomorphism
import Canon.Lemmas.RootSystem.Relabel

/-!
# Serre's Lie algebra and relabelling

Renaming the indices of a Cartan datum renames the generators of Serre's Lie algebra.

## Main results

* `QuantumGroup.CartanDatum.IsRelabelled.nonempty_toLieAlgebra_lieEquiv`
-/

namespace QuantumGroup.CartanDatum.IsRelabelled

open CartanMatrix ReductiveDatum ReductiveDatum.lieAlgebra

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {C : CartanDatum I} {C' : CartanDatum J}
  {e : J ≃ I}

/-- The homomorphism of Serre's Lie algebras that renames the generators. -/
theorem exists_lieHom (h : IsRelabelled C C' e) :
    ∃ φ : Matrix.ToLieAlgebra ℂ C'.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan,
      (∀ i, φ (serreH ℂ C'.cartan i) = serreH ℂ C.cartan (e i)) ∧
        (∀ i, φ (serreE ℂ C'.cartan i) = serreE ℂ C.cartan (e i)) ∧
          ∀ i, φ (serreF ℂ C'.cartan i) = serreF ℂ C.cartan (e i) :=
  C'.exists_lieHom_family (fun i ↦ serreH ℂ C.cartan (e i)) (fun i ↦ serreE ℂ C.cartan (e i))
    (fun i ↦ serreF ℂ C.cartan (e i)) (fun i j ↦ serre_lie_H_H ℂ C.cartan (e i) (e j))
    (fun i j ↦ by
      split_ifs with hij
      · rw [hij, serre_lie_E_F_self]
      · exact serre_lie_E_F_of_ne ℂ C.cartan (e.injective.ne hij))
    (fun i j ↦ by rw [serre_lie_H_E, h.cartan]) (fun i j ↦ by rw [serre_lie_H_F, h.cartan])
    (fun i j ↦ by rw [h.cartan]; exact serre_ad_E ℂ C.cartan (e i) (e j))
    fun i j ↦ by rw [h.cartan]; exact serre_ad_F ℂ C.cartan (e i) (e j)

/-- Two homomorphisms that rename the generators by `e` and back are inverse to each other. -/
theorem comp_eq_id {φ : Matrix.ToLieAlgebra ℂ C'.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    {ψ : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C'.cartan}
    (hφ : (∀ i, φ (serreH ℂ C'.cartan i) = serreH ℂ C.cartan (e i)) ∧
      (∀ i, φ (serreE ℂ C'.cartan i) = serreE ℂ C.cartan (e i)) ∧
        ∀ i, φ (serreF ℂ C'.cartan i) = serreF ℂ C.cartan (e i))
    (hψ : (∀ i, ψ (serreH ℂ C.cartan i) = serreH ℂ C'.cartan (e.symm i)) ∧
      (∀ i, ψ (serreE ℂ C.cartan i) = serreE ℂ C'.cartan (e.symm i)) ∧
        ∀ i, ψ (serreF ℂ C.cartan i) = serreF ℂ C'.cartan (e.symm i)) :
    φ.comp ψ = LieHom.id :=
  serre_hom_ext ℂ C.cartan
    (fun i ↦ by rw [LieHom.comp_apply, hψ.1, hφ.1, e.apply_symm_apply]; rfl)
    (fun i ↦ by rw [LieHom.comp_apply, hψ.2.1, hφ.2.1, e.apply_symm_apply]; rfl)
    fun i ↦ by rw [LieHom.comp_apply, hψ.2.2, hφ.2.2, e.apply_symm_apply]; rfl

/-- **The Serre algebras of a datum and of a renamed datum are isomorphic.** -/
theorem nonempty_toLieAlgebra_lieEquiv (h : IsRelabelled C C' e) :
    Nonempty (Matrix.ToLieAlgebra ℂ C'.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan) := by
  obtain ⟨φ, hφ⟩ := h.exists_lieHom
  obtain ⟨ψ, hψ⟩ := h.symm.exists_lieHom
  exact ⟨{ φ with
    invFun := ψ
    left_inv := LieHom.congr_fun (comp_eq_id (e := e.symm) hψ hφ)
    right_inv := LieHom.congr_fun (comp_eq_id (e := e) hφ hψ) }⟩

end QuantumGroup.CartanDatum.IsRelabelled

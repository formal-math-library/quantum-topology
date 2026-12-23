/-
Finite-dimensional comodules inside a comodule that carry a given tensor.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.Comodule.FunctionalAction
import Canon.Lemmas.Comodule.Grothendieck
import Canon.Lemmas.InvariantTheory.Comodule.Basic

/-!
# Finite-dimensional comodules and tensors

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_comodule_lTensor_eq`: an element of a tensor product with a
  comodule comes from a finite-dimensional comodule inside.
-/

noncomputable section

open RightComodule TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {k H M : Type} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H] [AddCommGroup M]
  [Module k M] (P : RightComodule k H M)

/-- A finite-dimensional stable subspace is a comodule. -/
theorem exists_comodule_of_isStable {W : Submodule k M} [Module.Finite k W] (hW : P.IsStable W) :
    ∃ (V : FDComod k H) (i : V →ₗ[k] M) (j : W →ₗ[k] V), Function.Injective i ∧
      i ∘ₗ j = W.subtype ∧ ∀ φ v, i (FDComod.act φ V v) = P.formAction φ (i v) := by
  let N : Comod k H :=
    { carrier := M
      coact := P.coact
      coassoc := P.coassoc
      counit := LinearMap.ext fun m ↦ (TensorProduct.rid k M).injective
        ((LinearMap.congr_fun P.coact_counit m).trans (by simp)) }
  obtain ⟨c, hc, h₁, h₂⟩ := N.exists_comod_of_injective W.subtype W.injective_subtype
    fun w ↦ hW w w.2
  refine ⟨⟨⟨W, c, h₁, h₂⟩⟩, W.subtype, .id, W.injective_subtype, rfl, fun φ v ↦ ?_⟩
  rw [FDComod.act_apply, formAction_apply]
  refine (rid_lTensor_rTensor W.subtype φ (c v)).symm.trans ?_
  exact congrArg (fun t ↦ TensorProduct.rid k M (φ.lTensor M t)) (LinearMap.congr_fun hc v)

/-- An element of a tensor product with a comodule comes from a finite-dimensional comodule
inside. -/
theorem exists_comodule_lTensor_eq {X : Type*} [AddCommGroup X] [Module k X] (z : X ⊗[k] M) :
    ∃ (V : FDComod k H) (i : V →ₗ[k] M), Function.Injective i ∧
      (∀ φ v, i (FDComod.act φ V v) = P.formAction φ (i v)) ∧ ∃ t, i.lTensor X t = z := by
  obtain ⟨W, hfin, hW, t, ht⟩ : ∃ W : Submodule k M, Module.Finite k W ∧ P.IsStable W ∧
      ∃ t, W.subtype.lTensor X t = z := by
    induction z using TensorProduct.induction_on with
    | zero =>
      exact ⟨⊥, inferInstance, fun m hm ↦ by simp [(Submodule.mem_bot k).1 hm], 0, map_zero _⟩
    | tmul x m =>
      obtain ⟨W, hm, hfin, hW⟩ := P.exists_finite_stable m
      exact ⟨W, hfin, hW, x ⊗ₜ ⟨m, hm⟩, LinearMap.lTensor_tmul ..⟩
    | add z z' hz hz' =>
      obtain ⟨W, hfin, hW, t, rfl⟩ := hz
      obtain ⟨W', hfin', hW', t', rfl⟩ := hz'
      refine ⟨W ⊔ W', inferInstance, hW.sup hW', (Submodule.inclusion le_sup_left).lTensor X t +
        (Submodule.inclusion le_sup_right).lTensor X t', ?_⟩
      rw [map_add, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
      rfl
  obtain ⟨V, i, j, hi, hj, hact⟩ := exists_comodule_of_isStable P hW
  exact ⟨V, i, hi, hact, j.lTensor X t, by rw [← LinearMap.lTensor_comp_apply, hj, ht]⟩

end FurtherTheory.GinzburgKazhdan

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Propagation.SpecialLinear
import Canon.Lemmas.FurtherProofs.AffineModules.HighestRoot
import Canon.Lemmas.FurtherProofs.AffineModules.RootLoops
import Canon.Lemmas.FurtherProofs.AffineModules.Universal
import Canon.Lemmas.FurtherProofs.AffineModules.Vacuum
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.ExistsExpansion

/-!
# Vacua with vacuum modules at further points

A vacuum of a curve with the vacuum module of an affine Lie algebra at one point extends to finitely
many further points with the same module, such that its values at the vacuum vectors there are those
of the given one.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.exists_conformalBlocks_equiv`: one more point.
* `LieAlgebra.AffineDatum.IsIntegrable.exists_further_points`: **finitely many points.**
-/

noncomputable section

open CFT CFT.Propagation LieAlgebra.AffineLaurent StackVerlinde.Bridge
open AlgebraicSet CurveField CurveField.Complex
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {g : Type} [LieRing g] [LieAlgebra ℂ g]
  [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g] {A : AffineDatum ν g} {K : ℕ} {M : Type}
  [AddCommGroup M] [Module ℂ M] {ρ : A.LevelModule (K : ℂ) M} {v₀ : M}

/-- **Propagation of vacua** for one module. -/
theorem IsIntegrable.exists_conformalBlocks_equiv (h : A.IsIntegrable ρ 0 v₀) {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (P : InsertionData X (Option J)) :
    ∃ e : conformalBlocks P (fun _ => ρ) ≃ₗ[ℂ] conformalBlocks P.forgetNone (fun _ => ρ),
      ∀ ψ t, (e ψ).1 t = ψ.1 (insertNone (H := fun _ => M) v₀ t) := by
  have hρ := isSmoothModule_of_cyclic h.pos h.gen
  obtain ⟨S, hS, hES, -, -, hn⟩ := exists_span_nilpotent A
  have hgen : ∀ S : Submodule ℂ M, v₀ ∈ S → (∀ f x, ∀ m ∈ S, op ρ f x m ∈ S) → S = ⊤ :=
    fun S hv hS => h.gen S hv fun u _ => apply_mem_of_loop_apply_mem ρ hS u
  refine exists_conformalBlocks_equiv_forgetNone (ρ := fun _ => ρ) P (F := A.F)
    A.E_lie_E_lie A.form_E_E (by rw [A.form_E_F]; exact one_ne_zero)
    (fun _ => exists_pow_loop_apply_eq_zero _ hρ A.form_E_E fun m => hn h _ hES m)
    (V := fun _ => Submodule.span ℂ {v₀}) (fun _ => Submodule.fg_span (Set.finite_singleton v₀))
    (fun _ f hf x v hv => ?_) (fun _ S hS => hgen S (hS (Submodule.mem_span_singleton_self v₀))) hS
    (fun _ x hx n => hn h x hx _) (fun f hf => h.regular_apply f hf) hgen fun N _ _ π u hu hk => ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, show op ρ f x v₀ = 0 from h.regular_apply f hf x, smul_zero]
    exact zero_mem _
  · have h0 : ∀ x, π.toLieHom (A.mono 0 x) u = 0 := fun x =>
      hu _ (fun m hm => HahnSeries.coeff_single_of_ne hm.ne) x
    obtain ⟨G, hG, hGρ⟩ := h.exists_hom π (u := u)
      { pos := fun c x hc => hu c (fun m hm => hc m hm.le) x
        raise := fun i => h0 _
        weight := fun i => by rw [h0, Pi.zero_apply, zero_smul] }
      fun o => match o with
        | none => ⟨_, hk⟩
        | some i => ⟨1, h0 _⟩
    exact ⟨G, hG, fun f x => hGρ _⟩

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveField ℂ F]

/-- **A vacuum at one point of a curve extends to finitely many further points**, with the vacuum
vectors there.  The expansions at the further points are given. -/
theorem IsIntegrable.exists_further_points (h : A.IsIntegrable ρ 0 v₀) {x : Surface F} {π : F}
    {ε : F →+* LaurentSeries ℂ} (hπ : ord x.place π = 1) (hε : IsExpansion x π ε)
    {φ : Module.Dual ℂ M} (hφ : ∀ f : F, (∀ y ≠ x, f ∈ y.place.ring) → ∀ a v,
      φ (ρ.toLieHom (loop _ _ (ε f ⊗ₜ a)) v) = 0) {δ : Surface F → F →+* LaurentSeries ℂ}
    (hδ : ∀ y, IsExpansion y (uniformiser y) (δ y)) (S : Finset (Surface F)) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J) (j₀ : J) (p : J ↪ Surface F)
      (π : J → F) (hπ : ∀ j, ord (p j).place (π j) = 1) (ε' : J → F →+* LaurentSeries ℂ),
      (∀ j, IsExpansion (p j) (π j) (ε' j)) ∧ p j₀ = x ∧ ε' j₀ = ε ∧ (∀ j ≠ j₀, ε' j = δ (p j)) ∧
      Set.range p = insert x (S : Set (Surface F)) ∧
      ∃ ψ ∈ conformalBlocks (insertionData p hπ) (fun _ => ρ), ∀ v,
        ψ (PiTensorProduct.tprod ℂ (Function.update (fun _ => v₀) j₀ v)) = φ v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, inferInstance, inferInstance, (),
      ⟨fun _ => x, Function.injective_of_subsingleton _⟩, fun _ => π, fun _ => hπ, fun _ => ε,
      fun _ => hε, rfl, rfl, fun j hj => absurd (Subsingleton.elim _ _) hj, by simp,
      φ ∘ₗ (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => M) ()).toLinearMap,
      ?_, fun v => by simp⟩
    rw [mem_conformalBlocks_iff]
    intro c hc a
    obtain ⟨f, hf, hcf⟩ := (mem_expansions_iff fun _ => hε).1 hc
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, tupleAction_apply,
      loopMap_apply, factorMap_tprod, Finset.univ_unique, Finset.sum_singleton,
      LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_apply_tprod, Function.update_self,
      hcf, LinearMap.zero_apply]
    exact hφ f (fun y hy => hf y (by simpa using hy)) a _
  | insert q S hq ih =>
    obtain ⟨J, _, _, _, j₀, p, π', hπ', ε', hε', hp, he, hεδ, hS, ψ, hψ, hval⟩ := ih
    by_cases hqp : q ∈ Set.range p
    · refine ⟨J, inferInstance, inferInstance, inferInstance, j₀, p, π', hπ', ε', hε', hp, he, hεδ,
        ?_, ψ, hψ, hval⟩
      rw [Finset.coe_insert, Set.insert_comm, ← hS, Set.insert_eq_of_mem hqp]
    have hπ'' : ∀ j, ord (p.optionElim q hqp j).place (Option.elim' (uniformiser q) π' j) = 1 := by
      rintro (_ | j)
      exacts [ord_uniformiser q, hπ' j]
    obtain ⟨e, he'⟩ := h.exists_conformalBlocks_equiv (insertionData (p.optionElim q hqp) hπ'')
    have hψ' : ψ ∈ conformalBlocks (insertionData (p.optionElim q hqp) hπ'').forgetNone
        fun _ => ρ := hψ
    refine ⟨Option J, inferInstance, inferInstance, inferInstance, some j₀, p.optionElim q hqp,
      Option.elim' (uniformiser q) π', hπ'', Option.elim' (δ q) ε', ?_, hp, he, ?_, ?_,
      (e.symm ⟨ψ, hψ'⟩).1, (e.symm ⟨ψ, hψ'⟩).2, fun v => ?_⟩
    · rintro (_ | j)
      exacts [hδ q, hε' j]
    · rintro (_ | j) hj
      exacts [rfl, hεδ j fun h => hj (congrArg some h)]
    · rw [Finset.coe_insert, Set.insert_comm, ← hS]
      ext y
      simp [Option.exists, eq_comm]
    · have h1 := he' (e.symm ⟨ψ, hψ'⟩)
        (PiTensorProduct.tprod ℂ (Function.update (fun _ => v₀) j₀ v))
      rw [e.apply_symm_apply, insertNone_tprod, withNone_update] at h1
      rw [← hval, h1]
      congr 3
      exact funext fun j => by cases j <;> rfl

end LieAlgebra.AffineDatum

end

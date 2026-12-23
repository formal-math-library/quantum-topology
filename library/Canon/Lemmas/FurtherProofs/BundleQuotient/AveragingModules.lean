/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Averaging
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# Invariant elements of modules

Let `s t : A → E` be two maps of algebras over `S` with an averaging operator, for example the
projection and the action of a linearly reductive group on an affine scheme, with `S` the
invariants.  An action on a module `N` over `A` is given by two maps `p q : N → N'`, over `s` and
`t`, to the base change of `N` along `s`.  If `N` is Noetherian, the elements of `N` at which the
two maps agree are a finite module over `S`.

## Main results

* `BundleQuotient.IsAveraging.finite_of_injective`: the invariant elements are a finite module.
-/

universe u

open TensorProduct

namespace BundleQuotient.IsAveraging

variable {S A E : Type u} [CommRing S] [CommRing A] [CommRing E] [Algebra S A] [Algebra S E]
  {s t : A →ₐ[S] E} {ρ : E →ₗ[S] A} {r : A →ₗ[S] S} {N N' : Type u} [AddCommGroup N] [Module A N]
  [AddCommGroup N'] [Module E N'] {p q : N →+ N'}

/-- The averaging operator on the base change of a module. -/
theorem exists_addMonoidHom (h : IsAveraging s t ρ r)
    (hp : (s : A →+* E).IsBaseChangeMap p) : ∃ σ : N' →+ N, ∀ e x, σ (e • p x) = ρ e • x := by
  let _ : Algebra A E := (s : A →+* E).toAlgebra
  let _ : Module A N' := Module.compHom N' (s : A →+* E)
  have : IsScalarTower A E N' := .of_algebraMap_smul fun _ _ ↦ rfl
  let p' : N →ₗ[A] N' := { p with map_smul' := hp.map_smul }
  let i := (hp.isBaseChange rfl p' fun _ ↦ rfl).equiv
  let ρ' : E →ₗ[A] A := { ρ with map_smul' := h.apply_mul }
  refine ⟨((TensorProduct.lid A N).toLinearMap ∘ₗ ρ'.rTensor N).toAddMonoidHom.comp
    i.symm.toLinearMap.toAddMonoidHom, fun e x ↦ ?_⟩
  have h₁ : i (e ⊗ₜ x) = e • p x := IsBaseChange.equiv_tmul _ _ _
  change TensorProduct.lid A N (ρ'.rTensor N (i.symm (e • p x))) = _
  rw [← h₁, i.symm_apply_apply]
  rfl

/-- **Finiteness of invariant elements**: a module over the base with an injective map to a
Noetherian module, in whose image the two maps agree, is finite. -/
theorem finite_of_injective (h : IsAveraging s t ρ r) [IsNoetherian A N]
    (hp : (s : A →+* E).IsBaseChangeMap p) (hq : ∀ a x, q (a • x) = t a • q x) {K : Type*}
    [AddCommGroup K] [Module S K] {j : K →+ N} (hj : Function.Injective j)
    (hjs : ∀ a x, j (a • x) = algebraMap S A a • j x) (hpq : ∀ x, p (j x) = q (j x)) :
    Module.Finite S K := by
  obtain ⟨σ, hσ⟩ := h.exists_addMonoidHom hp
  obtain ⟨T, hTK, hT⟩ := Submodule.fg_span_iff_fg_span_finset_subset (R := A) (Set.range j) |>.1
    (IsNoetherian.noetherian _)
  choose! g hg using fun y (hy : y ∈ T) ↦ hTK hy
  classical
  refine ⟨T.image g, top_unique fun x _ ↦ ?_⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (hT ▸ Submodule.subset_span ⟨x, rfl⟩ :
    j x ∈ Submodule.span A (T : Set N))
  have h₁ : x = ∑ y ∈ T, r (c y) • g y := hj <| by
    have hρ : ρ 1 = 1 := by rw [← map_one t, h.apply_snd, h.apply_one, map_one]
    calc j x = σ (p (j x)) := by rw [← one_smul E (p (j x)), hσ, hρ, one_smul]
      _ = σ (q (∑ y ∈ T, c y • y)) := by rw [hpq, hc]
      _ = j (∑ y ∈ T, r (c y) • g y) := by
        simp only [map_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have h₂ := hpq (g y)
        rw [hg y hy] at h₂
        rw [hq, ← h₂, hσ, h.apply_snd, hjs, hg y hy]
  rw [h₁]
  exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem g hy)))

end BundleQuotient.IsAveraging

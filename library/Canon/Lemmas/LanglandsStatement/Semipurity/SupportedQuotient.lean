/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSections
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation

/-!
# Modules without quotients supported on a closed set, on an affine open

Let a quasi-coherent D-module have no non-zero map to a quasi-coherent module supported on a
closed set `C`, as a middle extension has for the boundary. Then on an affine open no proper
submodule of sections has its quotient torsion along functions whose common zeros lie in `C`:
the extension of the submodule to the whole scheme has its quotient supported on `C`.

## Main results

* `Semipurity.eq_top_of_forall_hom_eq_zero`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace ClassicalLanglands

namespace Semipurity

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
  {U : X.left.Opens} (hU : IsAffineOpen U)
  (hUc : ∀ A : X.left.Opens, IsAffineOpen A → IsCompact ((A ⊓ U : X.left.Opens) : Set X.left))
  (K : Set (sectionsModule X M U)) {p : ℕ}
  {σ : Fin p → Γ(X.left, U)} (htors : ∀ l m, ∃ a : ℕ, mulOn X U (σ l ^ a) • m ∈ K)

include hM hU htors in
/-- Where one of the functions is invertible every section lies in the extension of the
submodule. -/
theorem mem_spanExtendSubmodule_of_torsion {V : X.left.Opens}
    (hV : ∀ x ∈ V ⊓ U, ∃ l, x ∈ X.left.basicOpen (σ l)) (z : sectionsModule X M V) :
    z ∈ (spanExtendSubmodule K).obj (op V) := by
  refine mem_spanExtendSubmodule_of_locally hU hM _ fun x hx => ?_
  obtain ⟨l, hl⟩ := hV x hx
  refine ⟨V ⊓ X.left.basicOpen (σ l), inf_le_left, ⟨hx.1, hl⟩, fun g hg => ?_⟩
  rw [restrictModule_restrictModule]
  obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g
    (restrictModule X M (hg.trans inf_le_left) z)
  obtain ⟨a, ha⟩ := htors l t
  have hmem : restrictModule X M (X.left.basicOpen_le g) (mulOn X U (σ l ^ a) • t) ∈
      restrictSpan K (X.left.basicOpen_le g) :=
    Submodule.subset_span (Set.mem_image_of_mem _ ha)
  rw [restrictModule_pow_smul, ht, mulOn_smul_smul] at hmem
  have hu : IsUnit (restrictSections X (X.left.basicOpen_le g) g) :=
    RingedSpace.isUnit_res_basicOpen X.left.toRingedSpace g
  have hσ : IsUnit (restrictSections X (X.left.basicOpen_le g) (σ l)) := by
    rw [← restrictSections_restrictSections X (X.left.basicOpen_le (σ l))
      (hg.trans inf_le_right)]
    exact (RingedSpace.isUnit_res_basicOpen X.left.toRingedSpace (σ l) :
      IsUnit (restrictSections X (X.left.basicOpen_le (σ l)) (σ l))).map _
  exact (Submodule.smul_mem_iff_of_isUnit _
    (((hσ.pow a).mul (hu.pow j)).map (mulOn X (X.left.basicOpen g)))).1 hmem

include htors hUc in
/-- The quotient by the extension of the submodule vanishes off the closed set. -/
theorem isZeroOn_cokernel_spanExtendι_of_torsion {C : Set X.left} (hC : IsClosed C)
    (hσC : ∀ x ∈ U, (∀ l, x ∉ X.left.basicOpen (σ l)) → x ∈ C) :
    IsZeroOn (cokernel (spanExtendι hU hM K))
      ⟨Cᶜ, hC.isOpen_compl⟩ := fun V hV => by
  have hK := isQuasicoherentDModule_spanExtend hU hM K hUc
  have hQ := isQuasicoherentDModule_cokernel
    (spanExtendι hU hM K) hK hM
  refine subsingleton_of_forall_eq
    (0 : DSections (cokernel (spanExtendι hU hM K)) V) fun q => ?_
  refine dSections_ext_nhds fun y hy => ?_
  obtain ⟨A, hA, hyA, hAV⟩ := exists_isAffineOpen_mem_and_subset hy
  refine ⟨A, hAV, hyA, ?_⟩
  rw [map_zero]
  obtain ⟨z, hz⟩ := app_surjective_of_epi hA
    (cokernel.π (spanExtendι hU hM K)) hM hQ
    (restrictDSection (cokernel (spanExtendι hU hM K)) hAV q)
  refine hz.symm.trans ((app_cokernel_π_eq_zero_iff hA _ hK hM z).2 ⟨⟨z, ?_⟩, ?_⟩)
  · refine mem_spanExtendSubmodule_of_torsion hM hU K htors (fun x hx => ?_) z
    by_contra! h
    exact hV (hAV hx.1) (hσC x hx.2 h)
  · rfl

include hM hU hUc htors in
/-- **No proper submodule with quotient supported on the closed set.** -/
theorem eq_top_of_forall_hom_eq_zero {C : Set X.left} (hC : IsClosed C)
    (hσC : ∀ x ∈ U, (∀ l, x ∉ X.left.basicOpen (σ l)) → x ∈ C)
    (hfree : ∀ Q, isQuasicoherentDModule X Q → IsZeroOn Q ⟨Cᶜ, hC.isOpen_compl⟩ →
      ∀ φ : M ⟶ Q, φ = 0) : Submodule.span (differentialOperatorsOn X U) K = ⊤ := by
  have hK := isQuasicoherentDModule_spanExtend hU hM K hUc
  have hQ := isQuasicoherentDModule_cokernel
    (spanExtendι hU hM K) hK hM
  have hπ := hfree _ hQ (isZeroOn_cokernel_spanExtendι_of_torsion hM hU hUc K htors hC hσC)
    (cokernel.π (spanExtendι hU hM K))
  refine eq_top_iff.2 fun m _ => ?_
  have h0 : (cokernel.π (spanExtendι hU hM K)).val.app (op U) m
      = 0 := congr(($hπ).val.app (op U) m)
  obtain ⟨⟨m', hm'⟩, rfl⟩ := (app_cokernel_π_eq_zero_iff hU _ hK hM m).1 h0
  have := (mem_spanExtendSubmodule_self_iff hU hM _).1 hm'
  exact this

end Semipurity

end

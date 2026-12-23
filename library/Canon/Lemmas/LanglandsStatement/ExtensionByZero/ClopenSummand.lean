import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stalks
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Summands on complementary opens

If two disjoint opens `U`, `U'` cover a space, every sheaf of modules is the sum of its sections
supported in each, so the first is an injective object when the sheaf is. Hence there are no
extensions of a sheaf with stalks zero on `U` by one with stalks zero outside `U`, and extensions
by the sections supported in `U` are a summand of those by the sheaf, the whole of them out of a
sheaf with stalks zero outside `U`.

## Main results

* `LanglandsStatement.exists_retraction_sectionsSupportedIn`: the splitting.
* `LanglandsStatement.ext_eq_zero_of_disjoint_stalks`: the orthogonality.
* `LanglandsStatement.injective_comp_sectionsSupportedInι`,
  `LanglandsStatement.bijective_comp_sectionsSupportedInι`: the summand.
-/

universe u

open CategoryTheory Limits Abelian TopologicalSpace SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U U' : Opens X}
  (hd : Disjoint U U') (hc : U ⊔ U' = ⊤)

include hd in
theorem notMem_of_mem_of_disjoint {x : X} (hx : x ∈ U) : x ∉ U' := fun hx' => by
  have h : x ∈ U ⊓ U' := ⟨hx, hx'⟩
  rw [disjoint_iff.1 hd] at h
  exact h

include hc in
theorem mem_of_notMem_of_sup_eq_top {x : X} (hx : x ∉ U) : x ∈ U' := by
  have h : x ∈ U ⊔ U' := by rw [hc]; trivial
  exact h.resolve_left hx

include hd hc in
/-- The sections supported in one of two complementary opens are a natural summand. -/
theorem exists_retraction_sectionsSupportedIn (M : SheafOfModules.{u} R) :
    ∃ r : M ⟶ sectionsSupportedIn M U, sectionsSupportedInι M U ≫ r = 𝟙 _ ∧
      sectionsSupportedInι M U' ≫ r = 0 := by
  have hS : (ShortComplex.mk (sectionsSupportedInι M U') (cokernel.π _)
      (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  let q := sectionsSupportedInι M U ≫ cokernel.π (sectionsSupportedInι M U')
  have : IsIso q := isIso_of_stalkAb q fun x => by
    by_cases hx : x ∈ U
    · have h₁ := isIso_stalkAb_sectionsSupportedInι M hx
      have h₂ : IsIso ((stalkAb R x).map (cokernel.π (sectionsSupportedInι M U'))) :=
        (hS.map_of_exact (stalkAb R x)).isIso_g_iff.2
          (isZero_stalkAb_sectionsSupportedIn M (notMem_of_mem_of_disjoint hd hx))
      rw [Functor.map_comp]
      infer_instance
    · have := isIso_stalkAb_sectionsSupportedInι M (mem_of_notMem_of_sup_eq_top hc hx)
      have hz : IsZero ((stalkAb R x).obj (cokernel (sectionsSupportedInι M U'))) :=
        (hS.map_of_exact (stalkAb R x)).isIso_f_iff.1 this
      exact ⟨0, (isZero_stalkAb_sectionsSupportedIn M hx).eq_of_src _ _, hz.eq_of_src _ _⟩
  refine ⟨cokernel.π _ ≫ inv q, ?_, ?_⟩
  · rw [← Category.assoc]
    exact IsIso.hom_inv_id q
  · rw [← Category.assoc, cokernel.condition, zero_comp]

include hc in
/-- The two retractions add up to the identity. -/
theorem retraction_add_retraction {M : SheafOfModules.{u} R}
    {r : M ⟶ sectionsSupportedIn M U} {r' : M ⟶ sectionsSupportedIn M U'}
    (h₁ : sectionsSupportedInι M U ≫ r = 𝟙 _) (h₂ : sectionsSupportedInι M U' ≫ r = 0)
    (h₁' : sectionsSupportedInι M U' ≫ r' = 𝟙 _) (h₂' : sectionsSupportedInι M U ≫ r' = 0) :
    r ≫ sectionsSupportedInι M U + r' ≫ sectionsSupportedInι M U' = 𝟙 M := by
  refine hom_ext_stalkAb fun x => ?_
  by_cases hx : x ∈ U
  · have := isIso_stalkAb_sectionsSupportedInι M hx
    rw [← cancel_epi ((stalkAb R x).map (sectionsSupportedInι M U)), ← Functor.map_comp,
      ← Functor.map_comp, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h₁, h₂',
      Category.id_comp, zero_comp, add_zero, Category.comp_id]
  · have := isIso_stalkAb_sectionsSupportedInι M (mem_of_notMem_of_sup_eq_top hc hx)
    rw [← cancel_epi ((stalkAb R x).map (sectionsSupportedInι M U')), ← Functor.map_comp,
      ← Functor.map_comp, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h₂, h₁',
      Category.id_comp, zero_comp, zero_add, Category.comp_id]

variable [HasExt.{u} (SheafOfModules.{u} R)]

include hd hc in
/-- No extensions of a sheaf with stalks zero on one open by a sheaf with stalks zero outside. -/
theorem ext_eq_zero_of_disjoint_stalks {F : SheafOfModules.{u} R}
    (hF : ∀ x ∈ U, IsZero ((stalkAb R x).obj F)) :
    ∀ (q : ℕ) (G : SheafOfModules.{u} R), (∀ x, x ∉ U → IsZero ((stalkAb R x).obj G)) →
      ∀ α : Ext.{u} F G q, α = 0
  | 0, G, hG, α => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
    have hf : f = 0 := hom_ext_stalkAb fun x => by
      by_cases hx : x ∈ U
      · exact (hF x hx).eq_of_src _ _
      · exact (hG x hx).eq_of_tgt _ _
    rw [hf, Ext.mk₀_zero]
  | q + 1, G, hG, α => by
    have := SheafOfModules.isGrothendieckAbelian R
    let P := Classical.choice (EnoughInjectives.presentation G)
    obtain ⟨r, hr, -⟩ := exists_retraction_sectionsSupportedIn hd hc P.J
    have : Injective (sectionsSupportedIn P.J U) :=
      ⟨fun g f _ => ⟨Injective.factorThru (g ≫ sectionsSupportedInι P.J U) f ≫ r, by
        rw [Injective.comp_factorThru_assoc, Category.assoc, hr, Category.comp_id]⟩⟩
    let i : G ⟶ sectionsSupportedIn P.J U := P.f ≫ r
    have : Mono i := Preadditive.mono_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => by
      by_cases hx : x ∈ U
      · have h₁ := isIso_stalkAb_sectionsSupportedInι P.J hx
        have : IsIso ((stalkAb R x).map r) := by
          have : IsIso ((stalkAb R x).map (sectionsSupportedInι P.J U) ≫ (stalkAb R x).map r) := by
            rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
            infer_instance
          exact IsIso.of_isIso_comp_left ((stalkAb R x).map (sectionsSupportedInι P.J U)) _
        have : Mono ((stalkAb R x).map P.f) := inferInstance
        rw [Functor.map_zero, ← cancel_mono ((stalkAb R x).map P.f ≫ (stalkAb R x).map r),
          zero_comp, ← Functor.map_comp, ← Functor.map_comp, hg, Functor.map_zero]
      · exact (hG x hx).eq_of_tgt _ _
    have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have hC : ∀ x, x ∉ U → IsZero ((stalkAb R x).obj (cokernel i)) := fun x hx =>
      IsZero.of_epi ((stalkAb R x).map (cokernel.π i))
        (isZero_stalkAb_sectionsSupportedIn P.J hx)
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ F hS α (Ext.eq_zero_of_injective _) rfl
    rw [ext_eq_zero_of_disjoint_stalks hF q _ hC β, Ext.zero_comp]

include hd hc in
/-- Extensions by the sections supported in an open with open complement are a summand of those
by the sheaf. -/
theorem injective_comp_sectionsSupportedInι (F G : SheafOfModules.{u} R) (q : ℕ) :
    Function.Injective fun α : Ext.{u} F (sectionsSupportedIn G U) q =>
      α.comp (Ext.mk₀ (sectionsSupportedInι G U)) (add_zero q) := fun α β h => by
  obtain ⟨r, hr, -⟩ := exists_retraction_sectionsSupportedIn hd hc G
  simpa [hr] using congrArg (fun γ => γ.comp (Ext.mk₀ r) (add_zero q)) h

include hd hc in
/-- Out of a sheaf with stalks zero outside an open with open complement, the extensions by a
sheaf are those by its sections supported in the open. -/
theorem bijective_comp_sectionsSupportedInι {F : SheafOfModules.{u} R}
    (hF : ∀ x, x ∉ U → IsZero ((stalkAb R x).obj F)) (G : SheafOfModules.{u} R) (q : ℕ) :
    Function.Bijective fun α : Ext.{u} F (sectionsSupportedIn G U) q =>
      α.comp (Ext.mk₀ (sectionsSupportedInι G U)) (add_zero q) := by
  refine ⟨injective_comp_sectionsSupportedInι hd hc F G q, fun β => ?_⟩
  obtain ⟨r, h₁, h₂⟩ := exists_retraction_sectionsSupportedIn hd hc G
  obtain ⟨r', h₁', h₂'⟩ := exists_retraction_sectionsSupportedIn hd.symm
    ((sup_comm U' U).trans hc) G
  refine ⟨β.comp (Ext.mk₀ r) (add_zero q), ?_⟩
  have h : β.comp (Ext.mk₀ r') (add_zero q) = 0 :=
    ext_eq_zero_of_disjoint_stalks hd.symm ((sup_comm U' U).trans hc)
      (fun x hx => hF x fun hx' => notMem_of_mem_of_disjoint hd hx' hx) q _
      (fun x hx => isZero_stalkAb_sectionsSupportedIn G hx) _
  change (β.comp (Ext.mk₀ r) (add_zero q)).comp (Ext.mk₀ (sectionsSupportedInι G U))
    (add_zero q) = β
  conv_rhs => rw [← Ext.comp_mk₀_id β, ← retraction_add_retraction hc h₁ h₂ h₁' h₂', Ext.mk₀_add,
    Ext.comp_add, ← Ext.mk₀_comp_mk₀ r', ← Ext.comp_assoc_of_second_deg_zero, h, Ext.zero_comp,
    add_zero, ← Ext.mk₀_comp_mk₀]
  rw [Ext.comp_assoc_of_second_deg_zero]

end LanglandsStatement

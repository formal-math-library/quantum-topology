/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleOpenImmersion
import Canon.Lemmas.LanglandsSatake.Semisimple.FamilyExtension

/-!
# The exchange of two families

Let `τ` be an isomorphism of the total spaces of two families and let `W` be the part off the
central fibre. If neither module has a submodule or a quotient supported on the central fibre, an
isomorphism on `W` between one of them and the inverse image of the other extends uniquely: this
carries the exchange of two modifications at distinct points to the central fibre.

## Main results

* `LanglandsSatake.existsUnique_hom_restrict_eq`: maps given on an open subscheme extend.
* `LanglandsSatake.quotient_condition_restrictDModules`: the transport along an isomorphism.
* `LanglandsSatake.existsUnique_exchange`: the exchange.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite TopologicalSpace
open ClassicalLanglands

namespace LanglandsSatake

variable {k : Type u} [CommRing k]

section Adjunction

variable {X : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {W : X.Opens}
  {M N : SheafOfModules.{u} R} {C : Type*} [Category C]

/-- If the unit of an adjunction is invertible over `W` and maps over `W` extend uniquely, then so
do maps between the images under the left adjoint. -/
theorem existsUnique_map_eq_of_adjunction {L : SheafOfModules.{u} R ⥤ C}
    {P : C ⥤ SheafOfModules.{u} R} (adj : L ⊣ P)
    (hinj : ∀ U : X.Opens, Function.Injective
      ((P.obj (L.obj N)).val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (hη : IsIso ((SheafOfModules.overFunctor R W).map (adj.unit.app N)))
    (hext : ∀ ψ : M.over W ⟶ N.over W,
      ∃! f : M ⟶ N, (SheafOfModules.overFunctor R W).map f = ψ)
    (φ : L.obj M ⟶ L.obj N) : ∃! f : M ⟶ N, L.map f = φ := by
  let F := SheafOfModules.overFunctor R W
  let g := adj.homEquiv _ _ φ
  have key : ∀ f : M ⟶ N,
      F.map f = F.map g ≫ inv (F.map (adj.unit.app N)) ↔ L.map f = φ := by
    intro f
    have h : L.map f = φ ↔ f ≫ adj.unit.app N = g := by
      rw [← (adj.homEquiv _ _).apply_eq_iff_eq, adj.homEquiv_unit, ← adj.unit_naturality]
    rw [h, IsIso.eq_comp_inv, ← F.map_comp]
    exact ⟨hom_ext_of_over hinj, congrArg _⟩
  obtain ⟨f, hf, huniq⟩ := hext (F.map g ≫ inv (F.map (adj.unit.app N)))
  exact ⟨f, (key f).1 hf, fun f' hf' => huniq f' ((key f').2 hf')⟩

end Adjunction

section Open

variable {V X : Over (Spec (CommRingCat.of k))} (j : V ⟶ X) [IsOpenImmersion j.left]
  {W : X.left.Opens} (hj : j.left.opensRange = W)

include hj

/-- The sections of a direct image from `W` are those on `W`. -/
theorem bijective_res_pushforwardDModules (N : SheafOfModules.{u} (differentialOperatorSheaf V))
    (U : X.left.Opens) :
    Function.Bijective (((pushforwardDModules j).obj N).val.map
      (homOfLE (inf_le_left : U ⊓ W ≤ U)).op) := by
  have h : IsIso ((Opens.map j.left.base).map (homOfLE (inf_le_left : U ⊓ W ≤ U))) :=
    ⟨homOfLE (fun x hx => ⟨hx, hj ▸ ⟨x, rfl⟩⟩), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ConcreteCategory.bijective_of_isIso (N.val.presheaf.map
    ((Opens.map j.left.base).map (homOfLE (inf_le_left : U ⊓ W ≤ U))).op)

/-- Inside `W` a module is the direct image of its restriction. -/
theorem isIso_overFunctor_map_unit (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf X) W).map
      ((restrictDModulesAdjunction j).unit.app N)) := by
  set η := (SheafOfModules.overFunctor (differentialOperatorSheaf X) W).map
    ((restrictDModulesAdjunction j).unit.app N)
  have (T : (Over W)ᵒᵖ) : IsIso (η.val.app T) := by
    have hT : T.unop.left ≤ j.left.opensRange := hj.symm ▸ leOfHom T.unop.hom
    have h : IsIso (j.left.opensFunctorAdjunction.counit.app T.unop.left) :=
      ⟨homOfLE (fun x hx => by
          obtain ⟨y, rfl⟩ := hT hx
          exact ⟨y, hx, rfl⟩), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso (N.val.presheaf.map
      (j.left.opensFunctorAdjunction.counit.app T.unop.left).op)
  have : IsIso ((SheafOfModules.forget _).map η) :=
    (PresheafOfModules.isoMk (fun T => asIso (η.val.app T))
      fun {_ _} i => η.val.naturality i).isIso_hom
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

variable (hW : ∀ U : X.left.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : X.left.Opens) : Set X.left))
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

include hW

/-- **Maps given on an open subscheme extend uniquely**, into a module without sections off it
from one without quotients off it. -/
theorem existsUnique_hom_restrict_eq (hMq : isQuasicoherentDModule X M)
    (hNq : isQuasicoherentDModule X N)
    (hN : ∀ U : X.left.Opens, Function.Injective
      (N.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (hM : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule X Q → IsZero (Q.over W) → IsZero Q)
    (φ : (restrictDModules j).obj M ⟶ (restrictDModules j).obj N) :
    ∃! f : M ⟶ N, (restrictDModules j).map f = φ :=
  existsUnique_map_eq_of_adjunction (restrictDModulesAdjunction j)
    (fun U => (bijective_res_pushforwardDModules j hj _ U).injective)
    (isIso_overFunctor_map_unit j hj N) (existsUnique_hom_over_eq hW hMq hNq hN hM) φ

/-- **Modules that agree on an open subscheme agree**, when neither has a section or a quotient
off it. -/
theorem existsUnique_iso_restrict_eq (hMq : isQuasicoherentDModule X M)
    (hNq : isQuasicoherentDModule X N)
    (hMi : ∀ U : X.left.Opens, Function.Injective
      (M.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (hNi : ∀ U : X.left.Opens, Function.Injective
      (N.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (hMe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule X Q → IsZero (Q.over W) → IsZero Q)
    (hNe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : N ⟶ Q), Epi p →
      isQuasicoherentDModule X Q → IsZero (Q.over W) → IsZero Q)
    (φ : (restrictDModules j).obj M ≅ (restrictDModules j).obj N) :
    ∃! e : M ≅ N, (restrictDModules j).map e.hom = φ.hom := by
  obtain ⟨f, hf, hfu⟩ := existsUnique_hom_restrict_eq j hj hW hMq hNq hNi hMe φ.hom
  obtain ⟨g, hg, -⟩ := existsUnique_hom_restrict_eq j hj hW hNq hMq hMi hNe φ.inv
  refine ⟨⟨f, g, ?_, ?_⟩, hf, fun e he => Iso.ext (hfu _ he)⟩
  · refine (existsUnique_hom_restrict_eq j hj hW hMq hMq hMi hMe (𝟙 _)).unique ?_ (by simp)
    simp [hf, hg]
  · refine (existsUnique_hom_restrict_eq j hj hW hNq hNq hNi hNe (𝟙 _)).unique ?_ (by simp)
    simp [hf, hg]

end Open

section Iso

variable {X Y : Over (Spec (CommRingCat.of k))} (τ : X ⟶ Y) [IsIso τ.left]
  {W : Y.left.Opens} {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- Restriction along an isomorphism followed by the direct image does nothing. -/
theorem isIso_unit_restrictDModules : IsIso (restrictDModulesAdjunction τ).unit := by
  suffices ∀ N, IsIso ((restrictDModulesAdjunction τ).unit.app N) from
    NatIso.isIso_of_isIso_app _
  intro N
  have (U : (Opens Y.left)ᵒᵖ) :
      IsIso (((restrictDModulesAdjunction τ).unit.app N).val.app U) := by
    have h : IsIso (τ.left.opensFunctorAdjunction.counit.app U.unop) :=
      ⟨homOfLE (fun x hx => by
          obtain ⟨y, rfl⟩ := τ.left.homeomorph.surjective x
          exact ⟨y, hx, rfl⟩), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso (N.val.presheaf.map
      (τ.left.opensFunctorAdjunction.counit.app U.unop).op)
  have : IsIso ((SheafOfModules.forget _).map ((restrictDModulesAdjunction τ).unit.app N)) :=
    (PresheafOfModules.isoMk (fun U => asIso (((restrictDModulesAdjunction τ).unit.app N).val.app U))
      fun {_ _} i => ((restrictDModulesAdjunction τ).unit.app N).val.naturality i).isIso_hom
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

/-- The restriction along an isomorphism has no section off the preimage of `W` if the module has
none off `W`. -/
theorem injective_res_restrictDModules
    (hM : ∀ U : Y.left.Opens, Function.Injective
      (M.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (U : X.left.Opens) :
    Function.Injective (((restrictDModules τ).obj M).val.map
      (homOfLE (inf_le_left : U ⊓ τ.left ⁻¹ᵁ W ≤ U)).op) := fun a b h => by
  refine hM (τ.left ''ᵁ U) ?_
  have hle : τ.left ''ᵁ U ⊓ W ≤ τ.left ''ᵁ (U ⊓ τ.left ⁻¹ᵁ W) := fun x ⟨⟨y, hy, hyx⟩, hx⟩ =>
    ⟨y, ⟨hy, show τ.left.base y ∈ W from hyx.symm ▸ hx⟩, hyx⟩
  have hrec : ∀ c, M.val.presheaf.map (homOfLE hle).op (M.val.presheaf.map
      (homOfLE (τ.left.image_mono (inf_le_left : U ⊓ τ.left ⁻¹ᵁ W ≤ U))).op c) =
        M.val.presheaf.map (homOfLE (inf_le_left : τ.left ''ᵁ U ⊓ W ≤ τ.left ''ᵁ U)).op c :=
    fun c => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
  exact ((hrec a).symm.trans (congrArg (M.val.presheaf.map (homOfLE hle).op) h)).trans (hrec b)

/-- The restriction along an isomorphism has no quotient off the preimage of `W` if the module
has none off `W`. -/
theorem quotient_condition_restrictDModules
    (hM : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf Y)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule Y Q → IsZero (Q.over W) → IsZero Q)
    (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : (restrictDModules τ).obj M ⟶ Q)
    (hp : Epi p) (hQ : isQuasicoherentDModule X Q) (hQW : IsZero (Q.over (τ.left ⁻¹ᵁ W))) :
    IsZero Q := by
  let adj := restrictDModulesAdjunction τ
  have hη := isIso_unit_restrictDModules τ
  let e := adj.toEquivalence
  have : (pushforwardDModules τ).PreservesEpimorphisms :=
    inferInstanceAs e.inverse.PreservesEpimorphisms
  have hz : IsZero ((pushforwardDModules τ).obj Q) :=
    hM _ (adj.unit.app M ≫ (pushforwardDModules τ).map p) inferInstance
      (isQuasicoherentDModule_pushforwardDModules τ hQ)
      ((SheafOfModules.isZero_over_iff _).2 fun U hU =>
        ((SheafOfModules.isZero_over_iff Q).1 hQW (τ.left ⁻¹ᵁ U) fun x hx => hU hx))
  exact ((restrictDModules τ).map_isZero hz).of_iso (asIso (adj.counit.app Q)).symm

/-- **The exchange.** An isomorphism off the central fibres between a family and the inverse image
of another extends uniquely. -/
theorem existsUnique_exchange {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ X)
    [IsOpenImmersion j.left] (hj : j.left.opensRange = τ.left ⁻¹ᵁ W)
    (hW : ∀ U : X.left.Opens, IsAffineOpen U →
      IsCompact ((U ⊓ τ.left ⁻¹ᵁ W : X.left.Opens) : Set X.left))
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hNq : isQuasicoherentDModule X N) (hMq : isQuasicoherentDModule Y M)
    (hNi : ∀ U : X.left.Opens, Function.Injective
      (N.val.map (homOfLE (inf_le_left : U ⊓ τ.left ⁻¹ᵁ W ≤ U)).op))
    (hMi : ∀ U : Y.left.Opens, Function.Injective
      (M.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (hNe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : N ⟶ Q), Epi p →
      isQuasicoherentDModule X Q → IsZero (Q.over (τ.left ⁻¹ᵁ W)) → IsZero Q)
    (hMe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf Y)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule Y Q → IsZero (Q.over W) → IsZero Q)
    (φ : (restrictDModules j).obj N ≅ (restrictDModules j).obj ((restrictDModules τ).obj M)) :
    ∃! e : N ≅ (restrictDModules τ).obj M, (restrictDModules j).map e.hom = φ.hom :=
  existsUnique_iso_restrict_eq j hj hW hNq (isQuasicoherentDModule_restrictDModules τ hMq) hNi
    (injective_res_restrictDModules τ hMi) hNe (quotient_condition_restrictDModules τ hMe) φ

end Iso

end LanglandsSatake

end

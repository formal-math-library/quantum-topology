/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.CoCartesianFibration
import Canon.Lemmas.CategoryTheory.Bicategory.BijectiveRestriction
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.TensorAdjunction

/-!
# Universal functors of several variables, in the homotopy 2-category

Let `M` be a class of functors out of `W`. A functor `P : W ⟶ T` in `M` is universal if the functors
in `M` are, up to equivalence, those that factor through `P` by one that keeps small colimits, and
transformations between the latter are determined by `P`. For the functors that preserve small
colimits in each variable these are the tensor products.

## Main definitions and results

* `InfinityCat.IsUniversalFor M P`
* `InfinityCat.IsUniversalFor.comp_isEquivalence`, `InfinityCat.IsUniversalFor.precomp`,
  `InfinityCat.IsUniversalFor.congr`: invariance.
* `InfinityCat.IsUniversalFor.exists_adjunction`: adjunctions extend.
* `InfinityCat.isUniversalFor_of_isUniversalMultilinear`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Bicategory

noncomputable section

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

variable {W W' T T' : SSet.QCat.{u}}

/-- An infinity-category with small colimits. -/
abbrev HasSmall (E : SSet.QCat.{u}) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E.obj

/-- The functor `P` is universal for the class `M` of functors. -/
structure IsUniversalFor (M : ∀ E : SSet.QCat.{u}, (W ⟶ E) → Prop) (P : W ⟶ T) : Prop where
  /-- Functors in `M` extend. -/
  exists_extension {E : SSet.QCat.{u}} (hE : HasSmall.{w} E) {H : W ⟶ E} (hH : M E H) :
    ∃ φ : T ⟶ E, SSet.PreservesSmallColimits.{w} φ.hom ∧ Nonempty (P ≫ φ ≅ H)
  /-- Transformations extend uniquely. -/
  bijective {E : SSet.QCat.{u}} (hE : HasSmall.{w} E) {f g : T ⟶ E}
    (hf : SSet.PreservesSmallColimits.{w} f.hom) (hg : SSet.PreservesSmallColimits.{w} g.hom) :
    Function.Bijective fun m : f ⟶ g => P ◁ m

namespace IsUniversalFor

variable {M : ∀ E : SSet.QCat.{u}, (W ⟶ E) → Prop} {M' : ∀ E : SSet.QCat.{u}, (W' ⟶ E) → Prop}
  {P : W ⟶ T} {P' : W' ⟶ T'}

/-- Universal functors can be replaced by equivalent ones. -/
theorem congr (hP : IsUniversalFor.{w} M P) {Q : W ⟶ T} (i : P ≅ Q) : IsUniversalFor.{w} M Q where
  exists_extension {E} hE {H} hH := by
    obtain ⟨φ, hφ, ⟨j⟩⟩ := hP.exists_extension hE hH
    exact ⟨φ, hφ, ⟨(whiskerRightIso i φ).symm ≪≫ j⟩⟩
  bijective {_} hE {_ _} hf hg := bijective_whiskerLeft_congr i (hP.bijective hE hf hg)

/-- Universal functors can be preceded by equivalences. -/
theorem precomp (hP : IsUniversalFor.{w} M P) {k : W' ⟶ W} {l : W ⟶ W'} (i : 𝟙 W' ≅ k ≫ l)
    (j : l ≫ k ≅ 𝟙 W) : IsUniversalFor.{w} (fun E H => M E (l ≫ H)) (k ≫ P) where
  exists_extension {E} hE {H} hH := by
    obtain ⟨φ, hφ, ⟨m⟩⟩ := hP.exists_extension hE hH
    exact ⟨φ, hφ, ⟨α_ k P φ ≪≫ whiskerLeftIso k m ≪≫ (α_ k l H).symm ≪≫
      whiskerRightIso i.symm H ≪≫ λ_ H⟩⟩
  bijective {E} hE {f g} hf hg := bijective_whiskerLeft_precomp i j (hP.bijective hE hf hg)

/-- **Adjunctions extend** along universal functors. -/
theorem exists_adjunction (hP : IsUniversalFor.{w} M P) (hP' : IsUniversalFor.{w} M' P')
    (hT : HasSmall.{w} T) (hT' : HasSmall.{w} T') {l : W ⟶ W'} {r : W' ⟶ W}
    (adj : Bicategory.Adjunction l r) (hr : M' T (r ≫ P)) {φ : T ⟶ T'}
    (hφ : SSet.PreservesSmallColimits.{w} φ.hom) (α : P ≫ φ ≅ l ≫ P') :
    ∃ (ψ : T' ⟶ T) (adj' : Bicategory.Adjunction φ ψ), SSet.PreservesSmallColimits.{w} ψ.hom ∧
      IsIso (Bicategory.mateEquiv adj adj' α.hom) := by
  obtain ⟨ψ, hψ, ⟨β⟩⟩ := hP'.exists_extension hT hr
  obtain ⟨adj', h⟩ := adj.exists_extension α β
    (hP.bijective hT (PresentableObj.preservesSmallColimits_id _)
      (PresentableObj.preservesSmallColimits_comp hφ hψ)).2
    (hP'.bijective hT' (PresentableObj.preservesSmallColimits_comp hψ hφ)
      (PresentableObj.preservesSmallColimits_id _)).2
    (hP.bijective hT' hφ hφ).1 (hP'.bijective hT hψ hψ).1
  refine ⟨ψ, adj', hψ, ?_⟩
  rw [adj.mateEquiv_extension α β adj' h]
  infer_instance

/-- Universal functors can be followed by equivalences. -/
theorem comp_isEquivalence (hP : IsUniversalFor.{w} M P) {T₁ : SSet.QCat.{u}} (h : T ⟶ T₁)
    (hh : InfinityCat.IsEquivalence h.hom) : IsUniversalFor.{w} M (P ≫ h) := by
  obtain ⟨-, -, k, h₁, h₂⟩ := id hh
  have hk : InfinityCat.IsEquivalence k := ⟨T₁.property, T.property, h.hom, h₂.symm, h₁.symm⟩
  let l : T₁ ⟶ T := ObjectProperty.homMk k
  have := T.property
  have := T₁.property
  obtain ⟨i⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent (f := 𝟙 T) (g := h ≫ l) h₁
  obtain ⟨j⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent (f := l ≫ h) (g := 𝟙 T₁) h₂
  refine ⟨fun {E} hE {H} hH => ?_, fun {E} hE {f g} hf hg => bijective_whiskerLeft_comp i j
    (hP.bijective hE (PresentableObj.preservesSmallColimits_comp hh.preservesSmallColimits hf)
      (PresentableObj.preservesSmallColimits_comp hh.preservesSmallColimits hg))⟩
  obtain ⟨φ, hφ, ⟨m⟩⟩ := hP.exists_extension hE hH
  refine ⟨l ≫ φ, PresentableObj.preservesSmallColimits_comp hk.preservesSmallColimits hφ, ⟨?_⟩⟩
  exact α_ P h (l ≫ φ) ≪≫
    whiskerLeftIso P ((α_ h l φ).symm ≪≫ whiskerRightIso i.symm φ ≪≫ λ_ φ) ≪≫ m

end IsUniversalFor

/-- Universality from an equivalence of infinity-categories of functors. -/
theorem isUniversalFor_of_restrictsToEquivalence {P : W ⟶ T}
    {Q : ∀ E : SSet.{u}, Set (((ihom W.obj).obj E) _⦋0⦌)}
    (h : ∀ E : SSet.QCat.{u}, HasSmall.{w} E →
      RestrictsToEquivalence P.hom (cocontinuousMaps.{w} T.obj E.obj) (Q E.obj)) :
    IsUniversalFor.{w} (fun E H => diagramVertex H.hom ∈ Q E.obj) P where
  exists_extension {E} hE {H} hH := by
    obtain ⟨R, hR, hRe⟩ := h E hE
    have := hRe.1
    have := hRe.2.1
    obtain ⟨-, -, S, -, hS⟩ := hRe
    let v : (fullSubcomplex ((ihom W.obj).obj E.obj) (Q E.obj) : SSet.{u}) _⦋0⦌ :=
      ⟨diagramVertex H.hom, (vertex_mem_fullSubcomplex_iff _).2 hH⟩
    refine ⟨ObjectProperty.homMk (homOfVertex (S.app _ v).1),
      (vertex_mem_fullSubcomplex_iff _).1 (S.app _ v).2, ?_⟩
    refine InfinityCat.nonempty_iso_of_areNaturallyEquivalent
      (f := P ≫ ObjectProperty.homMk (homOfVertex (S.app _ v).1)) (g := H) ?_
    rw [areNaturallyEquivalent_iff_vertexIso]
    have h := nonempty_hoIso_map (fullSubcomplex ((ihom W.obj).obj E.obj) (Q E.obj)).ι
      (vertexIso_app_of_areNaturallyEquivalent hS v)
    have e : (fullSubcomplex ((ihom W.obj).obj E.obj) (Q E.obj)).ι.app _
        (R.app _ (S.app _ v)) = homVertexEquiv W.obj E.obj
          (P.hom ≫ (homVertexEquiv T.obj E.obj).symm (S.app _ v).1) := by
      rw [← NatTrans.comp_app_apply, hR, NatTrans.comp_app_apply]
      exact congrArg (((MonoidalClosed.pre P.hom).app E.obj).app _)
        ((homVertexEquiv T.obj E.obj).apply_symm_apply (S.app _ v).1).symm
    exact e ▸ h
  bijective {E} hE {f g} hf hg := by
    obtain ⟨R, hR, hRe⟩ := h E hE
    refine TwoCells.bijective_whiskerLeft_of_isEquivalence P R hR hRe ?_ ?_
    · change SSet.PreservesSmallColimits.{w} (homOfVertex (diagramVertex f.hom))
      rwa [homOfVertex_diagramVertex_eq]
    · change SSet.PreservesSmallColimits.{w} (homOfVertex (diagramVertex g.hom))
      rwa [homOfVertex_diagramVertex_eq]

end InfinityCat

end

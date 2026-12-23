/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.LocalizationBaseChange.LocalAlong
import Canon.Lemmas.FurtherTheory.InfinityCat.Proofs.FibreCompact
import Canon.Lemmas.InfinityCat.FamilySheaves.Colimits
import Canon.Lemmas.InfinityCat.FamilyTensor.GlobalSections
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence

/-!
# Sheaves of two families that present one diagram

Let a diagram of infinity-categories on `A` classify the underlying infinity-categories of two
families of symmetric monoidal ones, each over a localisation onto `A`.  The sheaves of both
families over the objects of a left fibration over `A` are then equivalent.  If in each member of
the families the dualisable objects are the compact ones, then the dualisable sheaves correspond,
whether or not the tensor products do.

## Main results

* `FurtherTheory.isDualisable_iff_forall_isFibreCompact`: a sheaf is dualisable exactly when its
  values are compact.
* `FurtherTheory.exists_isEquivalence_sheaves`: the equivalence.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityFoundations (pullbackOver pullbackOverMap leftFibrations_pullbackOver)
open scoped Cardinal

namespace FurtherTheory

section Dualisable

variable {M C K : SSet.{u}} [Quasicategory C] [Quasicategory K] {p : M ⟶ C ⊗ NFin.{u}}

/-- **Dualisable sheaves have compact values.** If in every member of a family of symmetric monoidal
infinity-categories the dualisable objects are the compact ones, then a sheaf of the family is
dualisable exactly when its values are compact in their fibres. -/
theorem isDualisable_iff_forall_isFibreCompact (hp : IsCoCartesianFamily p)
    (hd : ∀ c (x : (underlying (familyFibreProj p c) : SSet.{u}) _⦋0⦌),
      SSet.IsCardinalCompact.{w} ℵ₀ x ↔ IsDualisable (familyFibreProj p c) x)
    (v : K ⟶ C) (b : (underlying (coCartesianSectionsProj p (v ▷ NFin.{u})) : SSet.{u}) _⦋0⦌) :
    IsDualisable (coCartesianSectionsProj p (v ▷ NFin.{u})) b ↔
      ∀ y, IsFibreCompact.{w} p ((coCartesianSectionsEval p (v ▷ NFin.{u}) y).app _ b.1) := by
  have := hp.1.1
  have key (y : K _⦋0⦌)
      (x : (underlying (familyFibreProj p (v.app _ y)) : SSet.{u}) _⦋0⦌) :
      IsFibreCompact.{w} p x.1.1 ↔ IsDualisable (familyFibreProj p (v.app _ y)) x := by
    have sq := isPullback_familyFibre p (v.app _ y)
    have := (hp.1.of_isPullback sq).1
    exact (isFibreCompact_app_iff_of_isPullback sq x.1).trans
      ((isFibreCompact_iff x).trans (hd _ x))
  refine ⟨fun h y => ?_, fun h => ?_⟩
  · have hy := Operators.isDualisable_map (C := FamilySheaves.sheaves hp v)
      (D := ⟨_, familyFibreProj p (v.app _ y), hp.2 _⟩)
      (FamilySheaves.isSymMonFunctor_evaluation hp v y) h
    have e : (coCartesianSectionsEval p (v ▷ NFin.{u}) y).app _ b.1 =
      ((underlyingMap _ (FamilySheaves.evaluation_proj v y)).app _ b).1.1 := rfl
    rw [e]
    exact (key y _).2 hy
  refine familyOver.isDualisable_of_forall_value hp
    (D := fun y => ⟨_, familyFibreProj p (v.app _ y), hp.2 _⟩)
    (fun y => isPullback_familyFibre p (v.app _ y)) b fun y x hx => (key y x).1 ?_
  exact (congrArg (IsFibreCompact.{w} p) hx).mpr (h y)

end Dualisable

variable {A C C' : SSet.{u}} {S : C _⦋1⦌ → Prop} {S' : C' _⦋1⦌ → Prop} {L : C ⟶ A} {L' : C' ⟶ A}
  [Quasicategory A] [Quasicategory C] [Quasicategory C']

/-- An object of a left fibration over `A` is equivalent to one over an object of a localisation
onto `A`. -/
theorem exists_hoObj_iso_pullbackOverMap (hL : IsLocalizationAt S L) (Y : SSet.LFib A)
    (z : Y.obj.left _⦋0⦌) : ∃ y : (pullbackOver L Y.obj).left _⦋0⦌,
      Nonempty (hoObj ((pullbackOverMap L Y.obj).app _ y) ≅ hoObj z) := by
  have := Y.property.innerFibration
  have : Quasicategory Y.obj.left := quasicategory_of_innerFibration Y.obj.hom
  obtain ⟨c, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt hL (Y.obj.hom.app _ z)
  obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_hoObj_iso i
  have hf' := (isInvertibleEdge_iff_edge f).1 hf
  obtain ⟨e, he₀, he⟩ := Y.property.exists_edge_to_of_invertible z f.edge f.tgt_eq hf'
  refine ⟨⟨(Y.obj.left.δ 1 e, c), ?_⟩, ?_⟩
  · exact (δ_naturality_apply _ _ _).trans ((congrArg (A.δ 1) he).trans f.src_eq)
  let E : Edge (Y.obj.left.δ 1 e) z := Edge.mk e rfl he₀
  have hE : IsIso (Truncated.HomotopyCategory.homMk E.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk E).1 (Y.property.isInvertibleEdge_of_map (he.symm ▸ hf'))
  exact ⟨@asIso _ _ _ _ _ hE⟩

/-- The objects of the limit of a diagram over a left fibration, as the sheaves of a family that
presents the diagram; compact values correspond. -/
theorem exists_isEquivalence_underlying_of_isLocalizationAt (hL : IsLocalizationAt S L)
    (Y : SSet.LFib A) {D : SSet.uliftFunctor.{u + 1, u}.obj A ⟶ CatInfty.{u}} {M : SSet.{u}}
    {p : M ⟶ C ⊗ NFin.{u}} (hp : IsCoCartesianFibration p)
    {e : catElements (SSet.uliftFunctor.{u + 1, u}.map L ≫ D) ⟶ _}
    (he : IsClassifyingEquivalence _ (FamilySheaves.oneProj p) e) :
    ∃ F : (coCartesianSections (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map Y.obj.hom ≫ D))
        (fst Y.obj.left (Δ[0] : SSet.{u})) : SSet.{u}) ⟶
          underlying (coCartesianSectionsProj p ((pullbackOver L Y.obj).hom ▷ NFin.{u})),
      IsEquivalence F ∧ ∀ σ,
        (∀ y, IsFibreCompact.{w} p ((coCartesianSectionsEval p
          ((pullbackOver L Y.obj).hom ▷ NFin.{u}) y).app _ (F.app _ σ).1)) ↔
        ∀ z, IsFibreCompact.{w}
          (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map Y.obj.hom ≫ D))
          ((coCartesianSectionsEval _ (fst Y.obj.left (Δ[0] : SSet.{u})) z).app _ σ) := by
  have := Y.property.innerFibration
  have : Quasicategory Y.obj.left := quasicategory_of_innerFibration Y.obj.hom
  have := HomInitial.quasicategory_point.{u}
  have hD := isCoCartesianFibration_catElementsProj D
  have hR := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (q := catElements.proj D)
    (χ := fst A (Δ[0] : SSet.{u})) hD Y.obj.hom (pullbackOverMap L Y.obj) fun z T =>
        isLocalAlong_pullbackOverMap hL Y ⟨Over.mk (markedFamiliesProj (catElements.proj D) _ T),
          leftFibrations_markedFamiliesProj hD _ T⟩
  rw [whiskerRight_fst] at hR
  exact exists_isEquivalence_underlying_isFibreCompact (by ext d x; exact x.2) hp he hR
    (exists_hoObj_iso_pullbackOverMap hL Y)

/-- **Sheaves of two families that present one diagram.** Let a diagram on `A` classify the members
at `{*, 1}` of two families of symmetric monoidal infinity-categories, each over a localisation onto
`A`.  The sheaves of both families over a left fibration `Y` are then equivalent.  If in every
member of the families the dualisable objects are the compact ones, then the dualisable sheaves
correspond. -/
theorem exists_isEquivalence_sheaves (hL : IsLocalizationAt S L) (hL' : IsLocalizationAt S' L')
    (Y : SSet.LFib A) {D : SSet.uliftFunctor.{u + 1, u}.obj A ⟶ CatInfty.{u}} {M M' : SSet.{u}}
    {p : M ⟶ C ⊗ NFin.{u}} (hp : IsCoCartesianFamily p) {p' : M' ⟶ C' ⊗ NFin.{u}}
    (hp' : IsCoCartesianFamily p') {e : catElements (SSet.uliftFunctor.{u + 1, u}.map L ≫ D) ⟶ _}
    (he : IsClassifyingEquivalence _ (FamilySheaves.oneProj p) e)
    {e' : catElements (SSet.uliftFunctor.{u + 1, u}.map L' ≫ D) ⟶ _}
    (he' : IsClassifyingEquivalence _ (FamilySheaves.oneProj p') e')
    (hd : ∀ c (x : (underlying (familyFibreProj p c) : SSet.{u}) _⦋0⦌),
      SSet.IsCardinalCompact.{w} ℵ₀ x ↔ IsDualisable (familyFibreProj p c) x)
    (hd' : ∀ c (x : (underlying (familyFibreProj p' c) : SSet.{u}) _⦋0⦌),
      SSet.IsCardinalCompact.{w} ℵ₀ x ↔ IsDualisable (familyFibreProj p' c) x) :
    ∃ F : (underlying (coCartesianSectionsProj p ((pullbackOver L Y.obj).hom ▷ NFin.{u})) :
        SSet.{u}) ⟶
          underlying (coCartesianSectionsProj p' ((pullbackOver L' Y.obj).hom ▷ NFin.{u})),
      IsEquivalence F ∧ ∀ x, IsDualisable (coCartesianSectionsProj p' _) (F.app _ x) ↔
        IsDualisable (coCartesianSectionsProj p _) x := by
  obtain ⟨F, hF, hc⟩ := exists_isEquivalence_underlying_of_isLocalizationAt.{w} hL Y hp.1 he
  obtain ⟨F', hF', hc'⟩ := exists_isEquivalence_underlying_of_isLocalizationAt.{w} hL' Y hp'.1 he'
  have hK := leftFibrations_pullbackOver L Y.property
  have hK' := leftFibrations_pullbackOver L' Y.property
  have := hK.innerFibration
  have := hK'.innerFibration
  have : Quasicategory (pullbackOver L Y.obj).left :=
    quasicategory_of_innerFibration (pullbackOver L Y.obj).hom
  have : Quasicategory (pullbackOver L' Y.obj).left :=
    quasicategory_of_innerFibration (pullbackOver L' Y.obj).hom
  obtain ⟨hE, hQ, G, h₁, h₂⟩ := hF
  have hG : IsEquivalence G := ⟨hQ, hE, F, h₂.symm, h₁.symm⟩
  refine ⟨G ≫ F', hG.comp hF', fun x => ?_⟩
  have key := (isDualisable_iff_forall_isFibreCompact hp' hd' _ (F'.app _ (G.app _ x))).trans
    ((hc' (G.app _ x)).trans ((hc (G.app _ x)).symm.trans
      (isDualisable_iff_forall_isFibreCompact hp hd _ (F.app _ (G.app _ x))).symm))
  obtain ⟨η⟩ := h₂.nonempty_iso_hoFunctor
  have i : hoObj (F.app _ (G.app _ x)) ≅ hoObj x := η.app (hoObj x)
  exact key.trans ⟨Operators.isDualisable_of_iso (C := FamilySheaves.sheaves hp _) i.symm,
    Operators.isDualisable_of_iso (C := FamilySheaves.sheaves hp _) i⟩

end FurtherTheory

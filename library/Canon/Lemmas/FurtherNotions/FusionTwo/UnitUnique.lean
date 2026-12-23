import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.FurtherTheory.FusionTwo.ReversedTensor

/-!
# Uniqueness of the unit of a monoidal 2-category

Two units for the same associator whose unitors satisfy the triangles are equivalent, by an
equivalence that carries the unitors of one to those of the other. So beside one unitor the other is
determined, up to isomorphism.

## Main results

* `FurtherNotions.UnitUnique.exists_equivalence_unit`: the equivalence of units.
* `FurtherNotions.UnitUnique.lApp_iso`, `FurtherNotions.UnitUnique.rApp_iso`: either unitor is determined by
  the other.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherNotions.UnitUnique

variable {M : Type u} [Bicategory.{w, v} M]

/-- An equivalence cancels in front of two 1-cells. -/
theorem nonempty_iso_of_comp {a b c : M} {e : a ⟶ b} (h : Bicategory.IsEquivalence e) {f g : b ⟶ c}
    (i : e ≫ f ≅ e ≫ g) : Nonempty (f ≅ g) := by
  obtain ⟨e', -, ⟨ε⟩⟩ := h
  exact ⟨(λ_ f).symm ≪≫ whiskerRightIso ε.symm f ≪≫ α_ e' e f ≪≫ whiskerLeftIso e' i ≪≫
    (α_ e' e g).symm ≪≫ whiskerRightIso ε g ≪≫ λ_ g⟩

/-- An equivalence cancels behind two 1-cells. -/
theorem nonempty_iso_of_comp_right {a b c : M} {e : b ⟶ c} (h : Bicategory.IsEquivalence e)
    {f g : a ⟶ b} (i : f ≫ e ≅ g ≫ e) : Nonempty (f ≅ g) := by
  obtain ⟨e', ⟨η⟩, -⟩ := h
  exact ⟨(ρ_ f).symm ≪≫ whiskerLeftIso f η ≪≫ (α_ f e e').symm ≪≫ whiskerRightIso i e' ≪≫
    α_ g e e' ≪≫ whiskerLeftIso g η.symm ≪≫ ρ_ g⟩

variable {S : TensorAssociator M}

/-- The components of a left unitor are equivalences. -/
theorem isEquivalence_lApp (U : TensorUnit S) (X : M) : Bicategory.IsEquivalence (U.lApp X) :=
  FurtherTheory.isEquivalence_app (θ := U.leftUnitor.hom)
    ⟨_, ⟨U.leftUnitor.unit⟩, ⟨U.leftUnitor.counit⟩⟩ X

/-- The components of a right unitor are equivalences. -/
theorem isEquivalence_rApp (U : TensorUnit S) (X : M) : Bicategory.IsEquivalence (U.rApp X) :=
  FurtherTheory.isEquivalence_app (θ := U.rightUnitor.hom)
    ⟨_, ⟨U.rightUnitor.unit⟩, ⟨U.rightUnitor.counit⟩⟩ X

/-- The components of an associator are equivalences. -/
theorem isEquivalence_assocApp (X Y Z : M) : Bicategory.IsEquivalence (S.assocApp X Y Z) :=
  FurtherTheory.isEquivalence_app (θ := S.associator.hom)
    ⟨_, ⟨S.associator.unit⟩, ⟨S.associator.counit⟩⟩ ((X, Y), Z)

/-- Two units whose unitors satisfy the triangles are equivalent, with their unitors. -/
theorem exists_equivalence_unit {U V : TensorUnit S} (T : TwoUnitors U) (T' : TwoUnitors V) :
    ∃ u : U.unit ⟶ V.unit, Bicategory.IsEquivalence u ∧
      (∀ X, Nonempty (S.tensorHom u (𝟙 X) ≫ V.lApp X ≅ U.lApp X)) ∧
        ∀ X, Nonempty (S.tensorHom (𝟙 X) u ≫ V.rApp X ≅ U.rApp X) := by
  have hr := isEquivalence_rApp V U.unit
  obtain ⟨s, ⟨η⟩, ⟨ε⟩⟩ := id hr
  let u : U.unit ⟶ V.unit := s ≫ U.lApp V.unit
  let i : V.rApp U.unit ≫ u ≅ U.lApp V.unit :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso η.symm _ ≪≫ λ_ _
  refine ⟨u, IsEquivalence.comp ⟨_, ⟨ε.symm⟩, ⟨η.symm⟩⟩ (isEquivalence_lApp U V.unit), fun X => ?_,
    fun X => ?_⟩
  · refine nonempty_iso_of_comp
      (SymBicatGeneral.isEquivalence_tensorHom S hr (IsEquivalence.id X)) ?_
    exact (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorator S.tensor _ _ _ _ ≪≫
        S.tensorHomIso i (λ_ (𝟙 X)) ≪≫ T.lambda V.unit X) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (U.lNat (V.lApp X)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (T'.mu U.unit X).symm _
  · refine nonempty_iso_of_comp (IsEquivalence.comp (isEquivalence_assocApp X U.unit V.unit)
      (SymBicatGeneral.isEquivalence_tensorHom S (IsEquivalence.id X) hr)) ?_
    exact α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (λ_ (𝟙 X)) i) _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (T.mu X V.unit).symm _ ≪≫ V.rNat (U.rApp X) ≪≫
      whiskerRightIso (T'.rho X U.unit) _

section SameUnit

variable {I : M} {l l' : Bicategory.Equivalence
    ((Bicategory.Prod.sectR I M).toPseudofunctor.comp S.tensor) (Pseudofunctor.id M)}
  {r r' : Bicategory.Equivalence
    ((Bicategory.Prod.sectL M I).toPseudofunctor.comp S.tensor) (Pseudofunctor.id M)}

/-- Beside a right unitor the left unitor is determined, up to isomorphism, by the triangles. -/
theorem lApp_iso (T : TwoUnitors (S := S) ⟨I, l, r⟩) (T' : TwoUnitors (S := S) ⟨I, l', r⟩) (X : M) :
    Nonempty (l.hom.app X ≅ l'.hom.app X) := by
  obtain ⟨u, -, hl, hr⟩ := exists_equivalence_unit T T'
  obtain ⟨i⟩ := nonempty_iso_of_comp_right (isEquivalence_rApp (S := S) ⟨I, l, r⟩ I)
    ((hr I).some ≪≫ (λ_ _).symm)
  obtain ⟨j⟩ := nonempty_iso_of_comp (isEquivalence_lApp (S := S) ⟨I, l, r⟩ I)
    ((l.hom.naturality u).symm ≪≫ whiskerRightIso i _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
  exact ⟨(hl X).some.symm ≪≫
    whiskerRightIso (S.tensorHomIso j (Iso.refl _) ≪≫ S.tensorIdIso I X) _ ≪≫ λ_ _⟩

/-- Beside a left unitor the right unitor is determined, up to isomorphism, by the triangles. -/
theorem rApp_iso (T : TwoUnitors (S := S) ⟨I, l, r⟩) (T' : TwoUnitors (S := S) ⟨I, l, r'⟩) (X : M) :
    Nonempty (r.hom.app X ≅ r'.hom.app X) := by
  obtain ⟨u, -, hl, hr⟩ := exists_equivalence_unit T T'
  obtain ⟨i⟩ := nonempty_iso_of_comp_right (isEquivalence_lApp (S := S) ⟨I, l, r⟩ I)
    ((hl I).some ≪≫ (λ_ _).symm)
  obtain ⟨j⟩ := nonempty_iso_of_comp (isEquivalence_rApp (S := S) ⟨I, l, r⟩ I)
    ((r.hom.naturality u).symm ≪≫ whiskerRightIso i _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
  exact ⟨(hr X).some.symm ≪≫
    whiskerRightIso (S.tensorHomIso (Iso.refl _) j ≪≫ S.tensorIdIso X I) _ ≪≫ λ_ _⟩

end SameUnit

end FurtherNotions.UnitUnique

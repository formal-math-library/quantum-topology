import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedPullback
import Canon.Lemmas.HigherFusion.FusionTwo.CentralEndTransparent
import Canon.Lemmas.FurtherNotions.CentralEnd.Lift
import Canon.TensorCat.Centralizer.Subcategory

/-!
# Identifications of the centres of a multifusion 2-category

An identification of the functor `Ω Z(C) ⥤ Z₂(Ω C)` of a multifusion 2-category `C` with a braided
functor `π : E ⥤ F` consists of braided equivalences `E ≌ Ω Z(C)` and `F ≌ Z₂(Ω C)` and a monoidal
isomorphism that fills the square.

## Main definitions

* `HigherFusion.toMugerCentre D`: the functor `Ω Z(D) ⥤ Z₂(Ω D)`.

## Main results

* `HigherFusion.nonempty_identification_iff`: `HigherFusion.Identification` in these words.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory TensorCat ComplementaryLemmas.TensorComplexes

noncomputable section

namespace HigherFusion

variable {k : Type w} [Field k]

/-- The canonical functor `Ω Z(D) ⥤ Z₂(Ω D)` of a linear Gray monoid `D`: it forgets the
half-braiding of a central endomorphism, whose value is transparent. -/
abbrev toMugerCentre (D : LinearGrayCat.{w, u} k (Fin 1)) :
    D.CentralEnd ⥤ (mugerCenter (D.EndUnit 0)).FullSubcategory :=
  (mugerCenter (D.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) fun z =>
    LinearGrayCat.CentralEnd.mugerCenter_app z 0

instance (D : LinearGrayCat.{w, u} k (Fin 1)) : (toMugerCentre D).Braided :=
  liftBraided _ _ _

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {C : CentralCat.{w, u} k (Fin 1) E}

namespace Identification

/-- The functor from `F` to the Müger centre of an identification. -/
abbrev toMuger (X : Identification π C) :
    F ⥤ (mugerCenter (C.toGrayCat.EndUnit 0)).FullSubcategory :=
  (mugerCenter _).lift X.centre fun z => X.essImage_centre ▸ X.centre.obj_mem_essImage z

instance (X : Identification π C) : X.toMuger.Braided := liftBraided _ _ _

theorem isEquivalence_toMuger (X : Identification π C) : X.toMuger.IsEquivalence := by
  obtain ⟨-, -, _, _⟩ := X.centre_linear
  refine ⟨inferInstance, inferInstance, ⟨fun y => ?_⟩⟩
  obtain ⟨z, ⟨i⟩⟩ : X.centre.essImage y.obj := by
    rw [X.essImage_centre]
    exact y.property
  exact ⟨z, ⟨ObjectProperty.isoMk _ i⟩⟩

/-- The square of an identification, in the Müger centre. -/
def squareMuger (X : Identification π C) :
    C.central.lift ⋙ toMugerCentre C.toGrayCat ≅ π ⋙ X.toMuger :=
  NatIso.ofComponents (fun e => ObjectProperty.isoMk _ (X.square.app e)) fun f =>
    ObjectProperty.hom_ext _ (X.square.hom.naturality f)

open Functor.LaxMonoidal in
theorem isMonoidal_squareMuger (X : Identification π C) :
    NatTrans.IsMonoidal X.squareMuger.hom where
  unit := ObjectProperty.hom_ext _ <| by
    have h := X.square_isMonoidal.unit
    rw [comp_ε] at h
    refine Eq.trans ?_ h
    change ((𝟙 _ ≫ ε (C.central.fn 0)) ≫ X.square.hom.app _) = _
    rw [Category.id_comp]
  tensor e e' := ObjectProperty.hom_ext _ <| by
    have h := X.square_isMonoidal.tensor e e'
    rw [comp_μ] at h
    refine Eq.trans ?_ h
    change ((𝟙 _ ≫ μ (C.central.fn 0) e e') ≫ X.square.hom.app _) = _
    rw [Category.id_comp]

end Identification

open Functor.LaxMonoidal in
/-- **Identifications are isomorphisms of functors**: a linear Gray monoid `C` with a central
functor from `E` has its centres identified with `π : E ⥤ F` exactly when it is multifusion, the
functor `E ⥤ Ω Z(C)` is an equivalence and there is a braided linear equivalence of `F` with the
Müger centre `Z₂(Ω C)` which, up to a monoidal isomorphism, carries `π` to the canonical functor
`Ω Z(C) ⥤ Z₂(Ω C)`. -/
theorem nonempty_identification_iff : Nonempty (Identification π C) ↔
    C.toGrayCat.IsMultifusion ∧ C.central.lift.IsEquivalence ∧
      ∃ (Ψ : F ⥤ (mugerCenter (C.toGrayCat.EndUnit 0)).FullSubcategory) (_ : Ψ.Braided)
        (_ : Ψ.Additive) (s : C.central.lift ⋙ toMugerCentre C.toGrayCat ≅ π ⋙ Ψ),
        Ψ.Linear k ∧ Ψ.IsEquivalence ∧ NatTrans.IsMonoidal s.hom := by
  refine ⟨fun ⟨X⟩ => ⟨X.isMultifusion, X.isEquivalence_lift, X.toMuger, inferInstance,
    ⟨fun {_ _ f g} => ObjectProperty.hom_ext _ X.centre_linear.1.map_add⟩, X.squareMuger,
    ⟨fun f r => ObjectProperty.hom_ext _ (X.centre_linear.2.1.map_smul f r)⟩,
    X.isEquivalence_toMuger, X.isMonoidal_squareMuger⟩, ?_⟩
  rintro ⟨hC, hE, Ψ, _, _, s, _, _, hs⟩
  refine ⟨{
    isMultifusion := hC
    isEquivalence_lift := hE
    centre := Ψ ⋙ (mugerCenter _).ι
    centre_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
    essImage_centre := ?_
    square := NatIso.ofComponents (fun e => (mugerCenter _).ι.mapIso (s.app e)) fun f => ?_
    square_isMonoidal := ?_ }⟩
  · ext y
    refine ⟨fun ⟨z, ⟨i⟩⟩ => (mugerCenter _).prop_of_iso i (Ψ.obj z).property, fun hy => ?_⟩
    exact ⟨Ψ.objPreimage ⟨y, hy⟩, ⟨(mugerCenter _).ι.mapIso (Ψ.objObjPreimageIso ⟨y, hy⟩)⟩⟩
  · exact congrArg (mugerCenter _).ι.map (s.hom.naturality f)
  · exact
      { unit := by
          have h := congrArg (mugerCenter _).ι.map hs.unit
          rw [comp_ε, comp_ε] at h
          rw [comp_ε, comp_ε]
          change (𝟙 _ ≫ ε (C.central.fn 0)) ≫ (s.hom.app _).hom = (ε Ψ).hom ≫ (Ψ.map (ε π)).hom at h
          rw [Category.id_comp] at h
          refine h.trans ?_
          change _ = (𝟙 _ ≫ (ε Ψ).hom) ≫ _
          rw [Category.id_comp]
          rfl
        tensor := fun e e' => by
          have h := congrArg (mugerCenter _).ι.map (hs.tensor e e')
          rw [comp_μ, comp_μ] at h
          rw [comp_μ, comp_μ]
          change (𝟙 _ ≫ μ (C.central.fn 0) e e') ≫ (s.hom.app _).hom =
            MonoidalCategoryStruct.tensorHom (s.hom.app e).hom (s.hom.app e').hom ≫
              (μ Ψ _ _).hom ≫ (Ψ.map (μ π e e')).hom at h
          rw [Category.id_comp] at h
          refine h.trans ?_
          change _ = _ ≫ (𝟙 _ ≫ (μ Ψ _ _).hom) ≫ _
          rw [Category.id_comp]
          rfl }

end HigherFusion

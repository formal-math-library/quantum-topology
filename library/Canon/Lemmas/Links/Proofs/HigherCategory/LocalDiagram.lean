import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Bridge.Proofs.Export.Higher.MappingSpace.Invariance
import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory

/-!
# Objects of a presented quasicategory

An object of a `Canon.PresentableQuasicategory` is a diagram of simplicial sets with the property
`Canon.PresentableQuasicategory.IsObject`: it is injectively fibrant, and each of the maps that are
inverted induces a weak equivalence of mapping spaces into it. This is the property
`CategoryTheory.SimplicialPresheaf.IsLocal` for the class of these maps.

## Main results

* `Published.Links.LocalDiagram.mapSpaceIso`: the two mapping spaces of diagrams of simplicial sets
  are isomorphic, and `mapSpaceIso_precomp`: precomposition corresponds.
* `Published.Links.LocalDiagram.isInjectivelyFibrant_iff`: the injectively fibrant diagrams agree.
* `Published.Links.LocalDiagram.isObject_iff`: the objects of a presented quasicategory are the
  local diagrams for its class of maps.
* `Published.Links.LocalDiagram.exists_isLocal_iff`: conversely, the local diagrams for a small
  class of maps are the objects of a presented quasicategory.
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial SimplicialPresheaf

noncomputable section

namespace Published.Links.LocalDiagram

variable {J : Type} [SmallCategory J]

/-- The mapping space `CategoryTheory.SimplicialPresheaf.mappingSpace` of two diagrams of simplicial
sets, an enriched hom, is isomorphic to `Canon.mapSpace`, whose simplices are the natural families
of maps `X j ⊗ Δ[l] ⟶ Y j`. -/
def mapSpaceIso (X Y : J ⥤ SSet.{0}) : mappingSpace X Y ≅ Canon.mapSpace X Y :=
  NatIso.ofComponents
    (fun l ↦ (SSet.yonedaEquiv.symm.trans Export.Higher.MapSpace.homEquiv).toIso) fun {l l'} a ↦ by
    ext x
    change Export.Higher.MapSpace.homEquiv (SSet.yonedaEquiv.symm ((mappingSpace X Y).map a x)) =
      (Canon.mapSpace X Y).map a (Export.Higher.MapSpace.homEquiv (SSet.yonedaEquiv.symm x))
    rw [show SSet.yonedaEquiv.symm ((mappingSpace X Y).map a x) =
      SSet.stdSimplex.map a.unop ≫ SSet.yonedaEquiv.symm x from
        (SSet.yonedaEquiv_symm_naturality_left _ _).symm, Export.Higher.MapSpace.homEquiv_comp]
    rfl

/-- The isomorphism of mapping spaces is compatible with precomposition. -/
theorem mapSpaceIso_precomp {X X' : J ⥤ SSet.{0}} (f : X ⟶ X') (Y : J ⥤ SSet.{0}) :
    mappingSpacePrecomp f Y ≫ (mapSpaceIso X Y).hom =
      (mapSpaceIso X' Y).hom ≫ Canon.mapSpace.precomp f Y := by
  ext l x
  change Export.Higher.MapSpace.homEquiv
      (SSet.yonedaEquiv.symm ((mappingSpacePrecomp f Y).app l x)) =
    Functor.whiskerRight f _ ≫ Export.Higher.MapSpace.homEquiv (SSet.yonedaEquiv.symm x)
  rw [← Export.Higher.MapSpace.homEquiv_precomp, SSet.yonedaEquiv_symm_comp]

/-- A map of diagrams induces a weak equivalence of the one kind of mapping spaces if and only if
it does so for the other. -/
theorem weakEquivalences_precomp_iff {X X' : J ⥤ SSet.{0}} (f : X ⟶ X') (Y : J ⥤ SSet.{0}) :
    SSet.weakEquivalences (mappingSpacePrecomp f Y) ↔
      Canon.IsWeakEquivalence (Canon.mapSpace.precomp f Y) := by
  rw [Export.Higher.MapSpace.weakEquivalences_iff,
    ← Canon.IsWeakEquivalence.comp_iff_left (.of_isIso (mapSpaceIso X Y).hom), mapSpaceIso_precomp,
    Canon.IsWeakEquivalence.comp_iff_right (.of_isIso (mapSpaceIso X' Y).hom)]

/-- The injectively fibrant diagrams `Canon.IsInjectivelyFibrant` are the fibrant objects for the
fibrations `CategoryTheory.SimplicialPresheaf.injectiveFibrations`. -/
theorem isInjectivelyFibrant_iff (X : J ⥤ SSet.{0}) :
    Canon.IsInjectivelyFibrant X ↔ injectiveFibrations J (terminal.from X) := by
  constructor
  · rintro h A B i ⟨hi, hi'⟩
    have : ∀ j, Mono (i.app j) := hi
    refine ⟨fun {u v} sq ↦ ?_⟩
    obtain ⟨v, hv⟩ := h i (NatTrans.mono_of_mono_app i)
      (fun j ↦ (Export.Higher.MapSpace.weakEquivalences_iff _).1 (hi' j)) u
    exact ⟨⟨v, hv, terminal.hom_ext _ _⟩⟩
  · intro h A B i hi hi' u
    exact Export.Higher.MapSpace.exists_extension h i hi' u

/-- **The objects of a presented quasicategory are its local diagrams.** A diagram of simplicial
sets is an object of the presented quasicategory `Q`, in the sense of
`Canon.PresentableQuasicategory.IsObject`, if and only if it has the property
`CategoryTheory.SimplicialPresheaf.IsLocal` for the class of the maps that `Q` inverts. -/
theorem isObject_iff (Q : Canon.PresentableQuasicategory) (X : Q.Index ⥤ SSet.{0}) :
    Q.IsObject X ↔ IsLocal (MorphismProperty.ofHoms Q.gen) X := by
  constructor
  · intro h
    refine ⟨(isInjectivelyFibrant_iff X).1 h.fibrant, ?_⟩
    rintro _ _ _ ⟨i⟩
    rw [weakEquivalences_precomp_iff]
    exact h.isLocal i
  · intro h
    refine ⟨(isInjectivelyFibrant_iff X).2 h.1, fun i ↦ ?_⟩
    rw [← weakEquivalences_precomp_iff]
    exact h.2 _ (.mk i)

/-- Conversely, the diagrams with the property `CategoryTheory.SimplicialPresheaf.IsLocal` for a
small class `S` of maps are the objects `Canon.PresentableQuasicategory.IsObject` of a presented
quasicategory that inverts `S`. -/
theorem exists_isLocal_iff (S : MorphismProperty (J ⥤ SSet.{0}))
    [MorphismProperty.IsSmall.{0} S] :
    ∃ (Gen : Type) (A B : Gen → J ⥤ SSet.{0}) (f : ∀ i, A i ⟶ B i),
      S = MorphismProperty.ofHoms f ∧ ∀ X : J ⥤ SSet.{0},
        IsLocal S X ↔ Canon.PresentableQuasicategory.IsObject ⟨J, Gen, A, B, f⟩ X := by
  obtain ⟨Gen, A, B, f, rfl⟩ := (MorphismProperty.isSmall_iff_eq_ofHoms.{0} S).1 inferInstance
  exact ⟨Gen, A, B, f, rfl, fun X ↦ (isObject_iff ⟨J, Gen, A, B, f⟩ X).symm⟩

end Published.Links.LocalDiagram

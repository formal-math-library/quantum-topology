import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.LocalisedHom
import Canon.Lemmas.Links3.HomotopyCoherent.VogtTheorem
import Canon.Lemmas.Links3.Proofs.HigherCat.CobarDiagram
import Canon.Published3.HomotopyCoherent.RepresentedMorphism

/-!
# Components of homotopy coherent natural transformations

The morphisms of a localised category of diagrams are identified with the components of homotopy
coherent natural transformations, by means of the maps into a cobar construction.  Each component
represents its morphism in the official sense, and no other component does; the maps are those into
the official cobar construction.

## Main results

* `Published3.Links.CoherentComponents.coherentComponentEquiv_mk`
* `Published3.Links.CoherentComponents.representsMorphism_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismGeneral.Models
open Published3.VogtTheorem

namespace Published3.Links.CoherentComponents

section Cobar

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{0}} (G : D ⥤ SSet.{0})

/-- The evaluation of the cobar construction corresponds to the isomorphism of the two cobar
constructions. -/
theorem coherentNatIso_evaluation : (Bridge.coherentNatIso _ G).hom.app _ (cobar.evaluation G) =
    Canon.mapSpace.ofHom (CobarDiagram.iso G).inv := by
  refine NatTrans.ext (funext fun j => Canon.InjectiveReplacement.hom_ext fun m σ a => ?_)
  refine (Canon.InjectiveReplacement.prism_homEquiv _ σ a).trans (SSet.hom_ext fun l => ?_)
  ext ⟨⟨φ, k⟩, t⟩
  exact congrArg (fun u => (φ.1 m σ).app l ⟨ULift.up u, t, SSet.stdSimplex.objEquiv.symm (𝟙 _)⟩)
    (Category.comp_id a)

/-- **Coherent transformations as maps into the cobar construction.**  Every homotopy coherent
natural transformation is a natural transformation `ψ` into the official cobar construction followed
by its evaluation.  The component of `ψ` corresponds to it. -/
theorem coherentComponentEquiv_mk (ψ : F ⟶ (cobarDiagram D).obj G) :
    coherentComponentEquiv F G (SSet.π₀.mk ((coherentNat.precomp ψ G).app _ (cobar.evaluation G))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (ψ ≫ (CobarDiagram.iso G).inv)) := by
  refine congrArg SSet.π₀.mk (Eq.trans ?_ (Canon.mapSpace.precomp_ofHom ψ _))
  rw [← coherentNatIso_evaluation]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Bridge.precomp_coherentNatIso ψ G) _) _

end Cobar

variable {A : Type*} [Category* A] {J : Type} [SmallCategory J] {U : A ⥤ J ⥤ SSet.{0}}
  {H : Type*} [Category* H] (L : (J ⥤ SSet.{0}) ⥤ H) [L.IsLocalization (levelwise J)]

variable (U) in
/-- The localisation of all diagrams inverts the equivalences of the given ones. -/
theorem isInvertedBy : (diagramEquivalences U).IsInvertedBy (U ⋙ L) :=
  fun _ _ f hf => Localization.inverts L (levelwise J) (U.map f) hf

variable (U) in
/-- On the maps of the given category the functor between the localisations is the given one. -/
theorem lift_map {a b : A} (f : a ⟶ b) :
    (Localization.Construction.lift (U ⋙ L) (isInvertedBy U L)).map
      ((diagramEquivalences U).Q.map f) = L.map (U.map f) :=
  (Functor.congr_hom (Localization.Construction.fac (U ⋙ L) (isInvertedBy U L)) f).trans
    ((Category.id_comp _).trans (Category.comp_id _))

variable [U.Full] [U.Faithful]

/-- The component of a morphism represents its image. -/
theorem representsMorphism (hU : IsKanSaturated U) {a b : A}
    (m : (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b) :
    RepresentsMorphism L (homEquivCoherent hU a b m)
      ((Localization.Construction.lift (U ⋙ L) (isInvertedBy U L)).map m) := by
  obtain ⟨x, rfl⟩ : ∃ x, ofComponent hU x = m := ⟨_, ofComponent_toComponent hU m⟩
  obtain ⟨y, rfl⟩ := x.mk_surjective
  obtain ⟨f, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  rw [ofComponent_mk]
  let p : a ⟶ replacement hU b := U.preimage (f ≫ (replacementIso hU b).inv)
  have h : ofMap hU f ≫ (diagramEquivalences U).Q.map (toReplacement hU b) =
      (diagramEquivalences U).Q.map p :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Localization.Construction.wIso
      (toReplacement hU b) (toReplacement_mem hU b)).inv_hom_id).trans (Category.comp_id _))
  refine ⟨_, U.map (toReplacement hU b), U.map p, toReplacement_mem hU b, ?_, ?_⟩
  · rw [← homEquivCoherent_comp_map, h, homEquivCoherent_map]
  · rw [← lift_map, ← lift_map]
    exact ((Localization.Construction.lift (U ⋙ L) (isInvertedBy U L)).map_comp _ _).symm.trans
      (congrArg _ h)

/-- **Represented morphisms.**  A component of coherent transformations corresponds to a morphism of
the localised category if and only if it represents its image in the localisation of the category of
all diagrams. -/
theorem representsMorphism_iff (hU : IsKanSaturated U) {a b : A}
    (m : (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b)
    (c : SSet.π₀ (coherentNat (U.obj a) (U.obj b))) :
    RepresentsMorphism L c
        ((Localization.Construction.lift (U ⋙ L) (isInvertedBy U L)).map m) ↔
      homEquivCoherent hU a b m = c := by
  have key : ∀ {c : SSet.π₀ (coherentNat (U.obj a) (U.obj b))} {m : L.obj (U.obj a) ⟶ _},
      RepresentsMorphism L c m → m = toMorphism L c := by
    rintro c m ⟨G', r, f, hr, hc, hm⟩
    have : IsIso (L.map r) := Localization.inverts L (levelwise J) r hr
    rw [← cancel_mono (L.map r), hm, ← toMorphism_postcomp, hc, toMorphism_ofNatTrans]
  refine ⟨fun h => (bijective_toMorphism L (hU.kan b)).1 ?_, ?_⟩
  · exact (key (representsMorphism L hU m)).symm.trans (key h)
  · rintro rfl
    exact representsMorphism L hU m

end Published3.Links.CoherentComponents

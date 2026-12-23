/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CobordismLurie.FunctorCategory.Proofs.Restriction
import Canon.HigherCat.CoherentNat.Witnesses.Invariance
import Canon.HigherCat.HomotopyRightKan
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.Links3.Proofs.SimplicialSet.InjectivelyFibrant
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Homotopy right Kan extensions through injectively fibrant diagrams

A transformation exhibits a diagram of simplicial sets as the homotopy right Kan extension of
another one if and only if it gives a weak equivalence to the right Kan extension of an injectively
fibrant replacement.  Coherent transformations into injectively fibrant diagrams are maps, and the
maps to a right Kan extension are those of the restricted diagram.

## Main results

* `HigherCat.isHomotopyRightKanExtension_iff_ran`: the comparison.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite
open CobordismLurie.FunctorCategory Published3.Links.InjectivelyFibrant

namespace HigherCat

variable {C D : Type} [SmallCategory C] [SmallCategory D] {f : C ⥤ D} {G R : Dᵒᵖ ⥤ SSet.{0}}
  {F : Cᵒᵖ ⥤ SSet.{0}}

/-- The right Kan extension of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_ran (hF : Canon.IsInjectivelyFibrant F) :
    Canon.IsInjectivelyFibrant (f.op.ran.obj F) := fun A B i hi hw u => by
  have : ∀ c, Mono ((((Functor.whiskeringLeft _ _ SSet.{0}).obj f.op).map i).app c) := fun c =>
    (NatTrans.mono_iff_mono_app i).1 hi _
  obtain ⟨v, hv⟩ := hF (((Functor.whiskeringLeft _ _ _).obj f.op).map i)
    (NatTrans.mono_of_mono_app _) (fun c => hw _)
    (((f.op.ranAdjunction SSet.{0}).homEquiv A F).symm u)
  refine ⟨(f.op.ranAdjunction SSet.{0}).homEquiv B F v, ?_⟩
  rw [← Adjunction.homEquiv_naturality_left, hv, Equiv.apply_symm_apply]

/-- Maps of diagrams are restricted along `f` and composed with `β`. -/
def mapSpaceReindex (P : Dᵒᵖ ⥤ SSet.{0}) (β : f.op ⋙ R ⟶ F) :
    Canon.mapSpace P R ⟶ Canon.mapSpace (f.op ⋙ P) F where
  app _ := ↾fun φ => Functor.whiskerLeft f.op φ ≫ β
  naturality _ _ _ := rfl

/-- The coherent transformations that maps are get restricted in the same way. -/
theorem mapSpaceReindex_comp_mapsToCoherent (P : Dᵒᵖ ⥤ SSet.{0}) (β : f.op ⋙ R ⟶ F) :
    mapSpaceReindex P β ≫ mapsToCoherent (f.op ⋙ P) F =
      mapsToCoherent P R ≫ coherentNat.reindex f.op P R ≫ coherentNat.postcomp _ β := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun r => ?_)
  ext ⟨y, t, s⟩
  refine (mapsToCoherent_app_apply (f.op ⋙ P) F (Functor.whiskerLeft f.op φ ≫ β) σ y t s).trans
    (Eq.trans ?_ (congrArg ((β.app σ.right).app r)
      (mapsToCoherent_app_apply P R φ (σ ⋙ f.op) y t s)).symm)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality σ.hom) r) _).symm

/-- The maps into the right Kan extension of `F` are those of the restricted diagram into `F`. -/
theorem isIso_mapSpaceReindex_counit (P : Dᵒᵖ ⥤ SSet.{0}) :
    IsIso (mapSpaceReindex P ((f.op.ranAdjunction SSet.{0}).counit.app F)) := by
  have : ∀ l, IsIso ((mapSpaceReindex P
      ((f.op.ranAdjunction SSet.{0}).counit.app F)).app l) := fun l =>
    (isIso_iff_bijective _).2
      (((f.op.ranAdjunction SSet.{0}).homEquiv (P ⋙ tensorRight _) F).symm.bijective)
  exact NatIso.isIso_of_isIso_app _

/-- The same holds for coherent transformations, up to weak equivalence, if `F` is injectively
fibrant. -/
theorem isWeakEquivalence_reindex_postcomp_counit (hF : Canon.IsInjectivelyFibrant F)
    (P : Dᵒᵖ ⥤ SSet.{0}) :
    IsWeakEquivalence (coherentNat.reindex f.op P (f.op.ran.obj F) ≫
      coherentNat.postcomp _ ((f.op.ranAdjunction SSet.{0}).counit.app F)) := by
  have := isIso_mapSpaceReindex_counit (f := f) (F := F) P
  have h := (Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_mapsToCoherent P (isInjectivelyFibrant_ran (f := f) hF))
  refine h.of_comp_left ?_
  rw [← mapSpaceReindex_comp_mapsToCoherent]
  exact (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_mapsToCoherent (f.op ⋙ P) hF))

/-- A map of diagrams is a weak equivalence at `d` if and only if it is one on the coherent
transformations out of the presheaf represented by `d`. -/
theorem isWeakEquivalence_postcomp_yoneda_iff (θ : G ⟶ R) (d : D) :
    IsWeakEquivalence (coherentNat.postcomp (yoneda.obj d ⋙ SimplicialObject.const Type) θ) ↔
      IsWeakEquivalence (θ.app (op d)) := by
  let e : UniversalElement (yoneda.obj d) (op d) :=
    { elt := 𝟙 d
      arrow := fun p => p.op
      map_arrow := fun p => Category.comp_id p
      arrow_map := fun g => congrArg Quiver.Hom.op (Category.comp_id g.unop) }
  have h := coherentNat.postcomp_evalAt (F := yoneda.obj d ⋙ discrete) θ (op d) e.elt
  have hG := e.isWeakEquivalence_evalAt G
  have hR := e.isWeakEquivalence_evalAt R
  exact ⟨fun h' => hG.of_comp_left (h ▸ IsWeakEquivalence.comp h' hR),
    fun h' => hR.of_comp_right (h ▸ hG.comp h')⟩

/-- Let `F` be injectively fibrant.  Then restricting the coherent transformations and composing
them with `η` is a weak equivalence if and only if the map adjoint to `η` is one. -/
theorem isWeakEquivalence_reindex_postcomp_iff (hF : Canon.IsInjectivelyFibrant F)
    (η : f.op ⋙ G ⟶ F) (d : D) :
    IsWeakEquivalence (coherentNat.reindex f.op (yoneda.obj d ⋙ SimplicialObject.const Type) G ≫
      coherentNat.postcomp _ η) ↔
        IsWeakEquivalence (((f.op.ranAdjunction SSet.{0}).homEquiv G F η).app (op d)) := by
  have h := isWeakEquivalence_reindex_postcomp_counit (f := f) hF
    (yoneda.obj d ⋙ SimplicialObject.const Type)
  have e : coherentNat.reindex f.op (yoneda.obj d ⋙ SimplicialObject.const Type) G ≫
      coherentNat.postcomp _ η =
        coherentNat.postcomp _ ((f.op.ranAdjunction SSet.{0}).homEquiv G F η) ≫
          coherentNat.reindex f.op _ (f.op.ran.obj F) ≫
            coherentNat.postcomp _ ((f.op.ranAdjunction SSet.{0}).counit.app F) := by
    rw [← Category.assoc, coherentNat.postcomp_reindex, Category.assoc,
      ← coherentNat.postcomp_comp]
    exact congrArg (fun β => _ ≫ coherentNat.postcomp _ β)
      (((f.op.ranAdjunction SSet.{0}).homEquiv_counit _ _ _).symm.trans
        (Equiv.symm_apply_apply _ η)).symm
  rw [← isWeakEquivalence_postcomp_yoneda_iff, e]
  exact ⟨h.of_comp_right, fun h' => h'.comp h⟩

/-- **Homotopy right Kan extensions.**  The transformation `η` exhibits `G` as the homotopy right
Kan extension of `F` along `f` if and only if for some levelwise weak equivalence `w` from `F` to an
injectively fibrant diagram `F'` the composite `G ⟶ f_* F ⟶ f_* F'` of the map adjoint to `η` and
the right Kan extension of `w` is a levelwise weak equivalence. -/
theorem isHomotopyRightKanExtension_iff_ran (f : C ⥤ D) (η : f.op ⋙ G ⟶ F) :
    IsHomotopyRightKanExtension f η ↔ ∃ (F' : Cᵒᵖ ⥤ SSet.{0}) (w : F ⟶ F'),
      Published3.IsInjectivelyFibrant F' ∧ (∀ c, IsWeakEquivalence (w.app c)) ∧
        ∀ d, IsWeakEquivalence
          (((f.op.ranAdjunction SSet.{0}).homEquiv G F η ≫ f.op.ran.map w).app d) := by
  constructor
  · rintro ⟨F₀, w, hF₀, hw, h⟩
    have hF := Canon.InjectiveReplacement.isInjectivelyFibrant hF₀
    have hu : ∀ c, IsWeakEquivalence ((Canon.InjectiveReplacement.unit F₀).app c) := fun c =>
      (Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit F₀ c)
    refine ⟨_, w ≫ Canon.InjectiveReplacement.unit F₀, (isInjectivelyFibrant_iff _).1 hF,
      fun c => (hw c).comp (hu c), fun d => ?_⟩
    rw [← Adjunction.homEquiv_naturality_right]
    refine (isWeakEquivalence_reindex_postcomp_iff hF _ d.unop).1 ?_
    have := (h d.unop).comp (coherentNat.isWeakEquivalence_postcomp_of_levelwise _ hu hF₀
      hF.kanComplex_obj)
    rwa [Category.assoc, ← coherentNat.postcomp_comp, Category.assoc] at this
  · rintro ⟨F', w, hF', hw, h⟩
    have hF := (isInjectivelyFibrant_iff _).2 hF'
    refine ⟨F', w, hF.kanComplex_obj, hw, fun d => ?_⟩
    rw [isWeakEquivalence_reindex_postcomp_iff hF, Adjunction.homEquiv_naturality_right]
    exact h (op d)

end HigherCat

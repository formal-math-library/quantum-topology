import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Canon.Lemmas.InfinityCat.RelativeLocalization.BaseChange
import Mathlib.CategoryTheory.Category.ULift

/-!
# Localization of an opfibration between large categories

The nerve of a category whose morphisms lie in the universe below that of its objects is the
nerve of a small category, so the localization of an opfibration of small categories at vertical
morphisms also exists for such categories.

## Main results

* `InfinityCat.RelativeLocalization.exists_localization_over_large`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I]

variable (D) in
/-- The nerve of a category is the nerve of the same category with its morphisms lifted. -/
def nerveDownIso : nerve (ULiftHom.{u + 1} D) ≅ nerve D where
  hom := { app := fun _ => ↾fun X => (X ⋙ ULiftHom.down : ComposableArrows D _) }
  inv := { app := fun _ => ↾fun X => (X ⋙ ULiftHom.up : ComposableArrows (ULiftHom.{u + 1} D) _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A functor, between the categories with lifted morphisms. -/
abbrev liftFunctor (p : D ⥤ I) : ULiftHom.{u + 1} D ⥤ ULiftHom.{u + 1} I :=
  ULiftHom.down ⋙ p ⋙ ULiftHom.up

variable {p : D ⥤ I}

/-- A morphism lifts another exactly when it does so after lifting the categories of morphisms. -/
theorem isHomLift_liftFunctor_iff {R S : ULiftHom.{u + 1} I} {a b : ULiftHom.{u + 1} D}
    (f : R ⟶ S) (φ : a ⟶ b) :
    (liftFunctor p).IsHomLift f φ ↔ p.IsHomLift f.down φ.down := by
  constructor
  · intro h
    obtain ⟨⟩ := h
    exact IsHomLift.map p φ.down
  · obtain ⟨f⟩ := f
    obtain ⟨φ⟩ := φ
    intro h
    cases h
    exact IsHomLift.map (liftFunctor p) (ULift.up φ)

/-- Strongly coCartesian morphisms are the same after lifting the categories of morphisms. -/
theorem isStronglyCocartesian_liftFunctor_iff {R S : ULiftHom.{u + 1} I}
    {a b : ULiftHom.{u + 1} D} (f : R ⟶ S) (φ : a ⟶ b) :
    (liftFunctor p).IsStronglyCocartesian f φ ↔ p.IsStronglyCocartesian f.down φ.down := by
  constructor
  · intro h
    refine @Functor.IsStronglyCocartesian.mk _ _ _ _ _ _ _ _ _ _ _
      ((isHomLift_liftFunctor_iff f φ).1 h.toIsHomLift) fun {b'} g φ' hφ' => ?_
    have : (liftFunctor p).IsHomLift (f ≫ (ULift.up g : S ⟶ (liftFunctor p).obj b'))
        (ULift.up φ' : a ⟶ (b' : ULiftHom.{u + 1} D)) := (isHomLift_liftFunctor_iff _ _).2 hφ'
    obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ := h.universal_property' (b' := b')
      (ULift.up g : S ⟶ (liftFunctor p).obj b') (ULift.up φ' : a ⟶ (b' : ULiftHom.{u + 1} D))
    exact ⟨χ.down, ⟨(isHomLift_liftFunctor_iff _ _).1 hχ, congrArg ULift.down e⟩,
      fun χ' hχ' => congrArg ULift.down (huniq ⟨χ'⟩
        ⟨(isHomLift_liftFunctor_iff _ _).2 hχ'.1, ULift.ext _ _ hχ'.2⟩)⟩
  · intro h
    refine @Functor.IsStronglyCocartesian.mk _ _ _ _ _ _ _ _ _ _ _
      ((isHomLift_liftFunctor_iff f φ).2 h.toIsHomLift) fun {b'} g φ' hφ' => ?_
    obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ := @Functor.IsStronglyCocartesian.universal_property' _ _ _ _ p
      _ _ _ _ _ _ h (ULiftHom.objDown b') g.down φ'.down ((isHomLift_liftFunctor_iff _ _).1 hφ')
    exact ⟨⟨χ⟩, ⟨(isHomLift_liftFunctor_iff g ⟨χ⟩).2 hχ, ULift.ext _ _ e⟩,
      fun χ' hχ' => ULift.ext _ _ (huniq χ'.down
        ⟨(isHomLift_liftFunctor_iff _ _).1 hχ'.1, congrArg ULift.down hχ'.2⟩)⟩

/-- A stable class of vertical morphisms stays one after lifting the categories of morphisms. -/
theorem IsStableVertical.liftFunctor {W : MorphismProperty D} (hW : IsStableVertical p W) :
    IsStableVertical (RelativeLocalization.liftFunctor p) (W.inverseImage ULiftHom.down) where
  vertical _ _ f hf := (isHomLift_liftFunctor_iff _ _).2 (hW.vertical f.down hf)
  iso _ _ f _ hf :=
    have : IsIso f.down := ULiftHom.down.map_isIso f
    hW.iso f.down ((isHomLift_liftFunctor_iff _ _).1 hf)
  comp _ _ _ f g hf hg := hW.comp f.down g.down hf hg
  transport _ _ _ _ _ _ f φ φ' w w' hφ hφ' hw' e hw :=
    hW.transport f.down φ.down φ'.down w.down w'.down
      ((isStronglyCocartesian_liftFunctor_iff _ _).1 hφ)
      ((isStronglyCocartesian_liftFunctor_iff _ _).1 hφ')
      ((isHomLift_liftFunctor_iff _ _).1 hw') (congrArg ULift.down e) hw

/-- **Localization of an opfibration at vertical morphisms**, for categories whose morphisms lie
in the universe below that of their objects. -/
theorem exists_localization_over_large (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W) :
    ∃ (E : SSet.{u + 1}) (L : nerve D ⟶ E) (q : E ⟶ nerve I), Quasicategory E ∧
      IsCoCartesianFibration q ∧ L ≫ q = nerveMap p ∧ IsLocalizationAt (nerveEdges W) L := by
  have hp' : ∀ (d : ULiftHom.{u + 1} D) {i : ULiftHom.{u + 1} I}
      (f : (liftFunctor p).obj d ⟶ i),
      ∃ (d' : ULiftHom.{u + 1} D) (φ : d ⟶ d'),
        (liftFunctor p).IsStronglyCocartesian f φ := fun d i f => by
    obtain ⟨d', φ, h⟩ := hp d f.down
    exact ⟨d', ⟨φ⟩, (isStronglyCocartesian_liftFunctor_iff f ⟨φ⟩).2 h⟩
  obtain ⟨E, L, q, hE, hq, hLq, hL⟩ :=
    exists_localization_over hp' hW.liftFunctor (nerveDownIso I).hom
  refine ⟨E, (nerveDownIso D).inv ≫ L, q, hE, hq, ?_,
    isLocalizationAt_iso_comp (nerveDownIso D).symm (fun _ => Iff.rfl) hL⟩
  rw [Category.assoc, hLq]
  rfl

end InfinityCat.RelativeLocalization

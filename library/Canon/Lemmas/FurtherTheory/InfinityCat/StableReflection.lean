import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryExact
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Reflective subcategories of stable quasicategories

Let a functor to a stable quasicategory have a left adjoint and be fully faithful.  If its essential
image has a zero object and is closed under cofibres and fibres, its source is stable.

## Main results

* `FurtherTheory.isStableCategory_of_reflection`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory

/-- A left adjoint is bijective on morphisms to an object with invertible unit. -/
theorem bijective_map_of_isIso_unit {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (a : L ⊣ R) (x y : C) [IsIso (a.unit.app y)] :
    Function.Bijective (L.map : (x ⟶ y) → (L.obj x ⟶ L.obj y)) := by
  refine (Function.Bijective.of_comp_iff' (a.homEquiv x (L.obj y)).bijective _).1 ?_
  have e : a.homEquiv x (L.obj y) ∘ L.map = fun f => f ≫ a.unit.app y := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [e]
  exact ⟨fun f g h => (cancel_mono _).1 h, fun g => ⟨g ≫ inv (a.unit.app y), by simp⟩⟩

/-- **A reflective subcategory closed under cofibres and fibres is stable.** -/
theorem isStableCategory_of_reflection {X D : SSet.QCat.{u}} {L : X ⟶ D} {G : D ⟶ X}
    (adj : InfinityCat.Adjunction L G) [IsIso adj.homotopyCategoryAdjunction.counit]
    (hX : IsStableCategory X.obj) {P : Set (X.obj _⦋0⦌)}
    (hP : ∀ x, x ∈ P ↔ ∃ d, Nonempty (hoObj (G.hom.app _ d) ≅ hoObj x))
    (h₀ : ∃ v ∈ P, IsZeroVertex X.obj v)
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X.obj,
      IsZeroVertex X.obj (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ P → z.app _ (unitSquareVertex 1 0) ∈ P →
      z.app _ (unitSquareVertex 1 1) ∈ P)
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X.obj,
      IsZeroVertex X.obj (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ P → z.app _ (unitSquareVertex 1 1) ∈ P →
      z.app _ (unitSquareVertex 0 0) ∈ P) :
    IsStableCategory D.obj := by
  have : Quasicategory X.obj := X.property
  have : Quasicategory D.obj := D.property
  have hiso : ∀ {x y : X.obj _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ P → y ∈ P := fun e hx => by
    obtain ⟨d, ⟨i⟩⟩ := (hP _).1 hx
    exact (hP _).2 ⟨d, ⟨i ≪≫ e⟩⟩
  have hH := isStableCategory_fullSubcomplex hX h₀ hiso hcof hfib
  have := hH.quasicategory
  let H : SSet.QCat.{u} := ⟨(InfinityCat.fullSubcomplex X.obj P : SSet.{u}), hH.quasicategory⟩
  let F : H ⟶ D := ObjectProperty.homMk ((InfinityCat.fullSubcomplex X.obj P).ι ≫ L.hom)
  have : Quasicategory H.obj := H.property
  refine isStableCategory_of_isEquivalence (isEquivalence_of_homotopyCategory F
    (fun n => hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hH) _)
    (fun n h x hh => adj.isColimitCocone_comp ((isRightExact_iff_isColimitCocone _).1
      (isExact_fullSubcomplex_ι hX h₀ hiso hcof hfib).1 _ h x hh)) ?_) hH
  let a := adj.homotopyCategoryAdjunction
  have : (HoCat.functor G).Full := a.fullyFaithfulROfIsIsoCounit.full
  have : (HoCat.functor G).Faithful := a.fullyFaithfulROfIsIsoCounit.faithful
  have hunit : ∀ x : H.obj _⦋0⦌, IsIso (a.unit.app (hoObj x.1)) := fun x => by
    obtain ⟨d, ⟨i⟩⟩ := (hP _).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)
    exact a.isIso_unit_app_of_iso (X := hoObj d) i.symm
  have hbij : ∀ x y : H.obj _⦋0⦌, Function.Bijective
      ((HoCat.functor F).map : (hoObj x ⟶ hoObj y) → _) := fun x y => by
    have := hunit y
    have h := (bijective_map_of_isIso_unit a (hoObj x.1) (hoObj y.1)).comp
      (bijective_map_ι_fullSubcomplex x y)
    refine (congrArg Function.Bijective (funext fun m => ?_)).mp h
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    exact (congrArg (HoCat.functor L).map (Truncated.mapHomotopyCategory_homMk _ _)).trans
      ((Truncated.mapHomotopyCategory_homMk _ _).trans
        (Truncated.mapHomotopyCategory_homMk ((truncation 2).map F.hom) e.toTruncated).symm)
  have : (HoCat.functor F).Full := ⟨fun {x y} f => (hbij x.as.as y.as.as).2 f⟩
  have : (HoCat.functor F).Faithful := ⟨fun {x y} => (hbij x.as.as y.as.as).1⟩
  have : (HoCat.functor F).EssSurj := ⟨fun d => by
    obtain ⟨d, rfl⟩ := Truncated.HomotopyCategory.mk_surjective d
    let x : H.obj _⦋0⦌ := ⟨G.hom.app _ d, (vertex_mem_fullSubcomplex_iff _).2
      ((hP _).2 ⟨d, ⟨Iso.refl _⟩⟩)⟩
    have : IsIso a.counit := ‹_›
    exact ⟨hoObj x, ⟨@asIso _ _ _ _ (a.counit.app (hoObj d)) (NatIso.isIso_app_of_isIso _ _)⟩⟩⟩
  exact { }

end FurtherTheory

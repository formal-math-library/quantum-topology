import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Operators.Basic
import Canon.Lemmas.InfinityCat.RelativeLocalization.LargeFibres

/-!
# Localization of an opfibration over pointed finite sets

An opfibration over the category of pointed finite sets, with morphisms in the universe below
that of its objects, is localized over the nerve of pointed finite sets at a stable class of
vertical morphisms, fibre by fibre.

## Main results

* `InfinityCat.RelativeLocalization.operatorProj`: the map to the nerve of pointed finite sets.
* `InfinityCat.RelativeLocalization.exists_localization_over_finPtd`: the localization.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity Operators

variable {D : Type (u + 1)} [Category.{u} D] {P : D ⥤ FinPtd.{u + 1}}

variable (P) in
/-- A functor to pointed finite sets, with morphisms lifted to the universe of its source. -/
abbrev upFunctor : D ⥤ ULiftHom.{u} FinPtd.{u + 1} :=
  P ⋙ ULiftHom.up

/-- The nerve of pointed finite sets with lifted morphisms. -/
def finPtdNerveIso : nerve (ULiftHom.{u} FinPtd.{u + 1}) ≅ NFin.{u + 1} where
  hom := { app := fun _ => ↾fun X => (X ⋙ ULiftHom.down : ComposableArrows FinPtd.{u + 1} _) }
  inv := { app := fun _ => ↾fun X =>
    (X ⋙ ULiftHom.up : ComposableArrows (ULiftHom.{u} FinPtd.{u + 1}) _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable (P) in
/-- The map of nerves to the nerve of pointed finite sets. -/
abbrev operatorProj : nerve D ⟶ NFin.{u + 1} :=
  nerveMap (upFunctor P) ≫ finPtdNerveIso.hom

/-- A morphism lifts another exactly when it does so after lifting the morphisms of the base. -/
theorem isHomLift_upFunctor_iff {R S : ULiftHom.{u} FinPtd.{u + 1}} {a b : D} (f : R ⟶ S)
    (φ : a ⟶ b) : (upFunctor P).IsHomLift f φ ↔ P.IsHomLift f.down φ := by
  constructor
  · intro h
    obtain ⟨⟩ := h
    exact IsHomLift.map P φ
  · obtain ⟨f⟩ := f
    intro h
    cases h
    exact IsHomLift.map (upFunctor P) φ

/-- Strongly coCartesian morphisms are the same after lifting the morphisms of the base. -/
theorem isStronglyCocartesian_upFunctor_iff {R S : ULiftHom.{u} FinPtd.{u + 1}} {a b : D}
    (f : R ⟶ S) (φ : a ⟶ b) :
    (upFunctor P).IsStronglyCocartesian f φ ↔ P.IsStronglyCocartesian f.down φ := by
  constructor
  · intro h
    refine @Functor.IsStronglyCocartesian.mk _ _ _ _ _ _ _ _ _ _ _
      ((isHomLift_upFunctor_iff f φ).1 h.toIsHomLift) fun {b'} g φ' hφ' => ?_
    have : (upFunctor P).IsHomLift (f ≫ (ULift.up g : S ⟶ (upFunctor P).obj b')) φ' :=
      (isHomLift_upFunctor_iff _ _).2 hφ'
    obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ :=
      h.universal_property' (b' := b') (ULift.up g : S ⟶ (upFunctor P).obj b') φ'
    exact ⟨χ, ⟨(isHomLift_upFunctor_iff _ _).1 hχ, e⟩,
      fun χ' hχ' => huniq χ' ⟨(isHomLift_upFunctor_iff _ _).2 hχ'.1, hχ'.2⟩⟩
  · intro h
    refine @Functor.IsStronglyCocartesian.mk _ _ _ _ _ _ _ _ _ _ _
      ((isHomLift_upFunctor_iff f φ).2 h.toIsHomLift) fun {b'} g φ' hφ' => ?_
    obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ := @Functor.IsStronglyCocartesian.universal_property' _ _ _ _ P
      _ _ _ _ _ _ h b' g.down φ' ((isHomLift_upFunctor_iff _ _).1 hφ')
    exact ⟨χ, ⟨(isHomLift_upFunctor_iff g χ).2 hχ, e⟩,
      fun χ' hχ' => huniq χ' ⟨(isHomLift_upFunctor_iff _ _).1 hχ'.1, hχ'.2⟩⟩

/-- A stable class of vertical morphisms stays one after lifting the morphisms of the base. -/
theorem IsStableVertical.upFunctor {W : MorphismProperty D} (hW : IsStableVertical P W) :
    IsStableVertical (RelativeLocalization.upFunctor P) W where
  vertical _ _ f hf := (isHomLift_upFunctor_iff _ _).2 (hW.vertical f hf)
  iso _ _ f _ hf := hW.iso f ((isHomLift_upFunctor_iff _ _).1 hf)
  comp := hW.comp
  transport _ _ _ _ _ _ f φ φ' w w' hφ hφ' hw' e hw :=
    hW.transport f.down φ φ' w w' ((isStronglyCocartesian_upFunctor_iff _ _).1 hφ)
      ((isStronglyCocartesian_upFunctor_iff _ _).1 hφ')
      ((isHomLift_upFunctor_iff _ _).1 hw') e hw

/-- A coCartesian edge of the map of nerves is a strongly coCartesian morphism. -/
theorem isStronglyCocartesian_of_isCoCartesianEdge {a b : D} (φ : a ⟶ b)
    (h : IsCoCartesianEdge (operatorProj P) (ComposableArrows.mk₁ φ)) :
    P.IsStronglyCocartesian (P.map φ) φ := by
  have h' : IsCoCartesianEdge (nerveMap (upFunctor P)) (ComposableArrows.mk₁ φ) := by
    have := isCoCartesianEdge_comp_iso (inv finPtdNerveIso.{u}.hom) h
    rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this
  refine IsUniversalArrow.isStronglyCocartesian (fun c g w hw => ?_) (IsHomLift.map P φ)
  obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (upFunctor P) φ).1 h' g
    (ULift.up w : (upFunctor P).obj b ⟶ (upFunctor P).obj c) (ULift.ext _ _ hw)
  exact ⟨χ, ⟨congrArg ULift.down hχ, e⟩,
    fun χ' h' => huniq χ' ⟨ULift.ext _ _ h'.1, h'.2⟩⟩

/-- A strongly coCartesian morphism gives a coCartesian edge of the map of nerves. -/
theorem isCoCartesianEdge_operatorProj {a b : D} {i j : FinPtd.{u + 1}} {f : i ⟶ j} (φ : a ⟶ b)
    (h : P.IsStronglyCocartesian f φ) :
    IsCoCartesianEdge (operatorProj P) (ComposableArrows.mk₁ φ) := by
  refine isCoCartesianEdge_comp_iso finPtdNerveIso.{u}.hom
    ((isCoCartesianEdge_nerveMap_mk₁_iff (upFunctor P) φ).2 fun c g w hw => ?_)
  obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ :=
    isUniversalArrow_of_isStronglyCocartesian h c g w.down (congrArg ULift.down hw)
  exact ⟨χ, ⟨ULift.ext _ _ hχ, e⟩, fun χ' h' => huniq χ' ⟨congrArg ULift.down h'.1, h'.2⟩⟩

/-- The nerve of a fibre is the nerve of the fibre after lifting the morphisms of the base. -/
def nerveUpFibreIso (P : D ⥤ FinPtd.{u + 1}) (i : FinPtd.{u + 1}) :
    nerve (P.Fiber i) ≅ nerve ((upFunctor P).Fiber (ULiftHom.objUp i)) where
  hom := nerveMap
    { obj := fun a => ⟨a.1, congrArg ULiftHom.objUp a.2⟩
      map := fun f => ⟨f.1, (isHomLift_upFunctor_iff _ _).2 f.2⟩ }
  inv := nerveMap
    { obj := fun a => ⟨a.1, congrArg ULiftHom.objDown a.2⟩
      map := fun f => ⟨f.1, (isHomLift_upFunctor_iff _ _).1 f.2⟩ }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **Localization of an opfibration over pointed finite sets, with its fibres.** -/
theorem exists_localization_over_finPtd (hp : ∀ (a : D) {d : FinPtd.{u + 1}} (φ : P.obj a ⟶ d),
      ∃ (b : D) (f : a ⟶ b), P.IsStronglyCocartesian φ f)
    {W : MorphismProperty D} (hW : IsStableVertical P W) :
    ∃ (E : SSet.{u + 1}) (L : nerve D ⟶ E) (q : E ⟶ NFin.{u + 1}), Quasicategory E ∧
      IsCoCartesianFibration q ∧ IsSymMonFunctor (operatorProj P) q L ∧
        IsLocalizationAt (nerveEdges W) L ∧
        ∀ n : ℕ, ∃ l : nerve (P.Fiber (FinPtd.of n)) ⟶ (fibre q (NFin.pt n) : SSet.{u + 1}),
          l ≫ (fibre q (NFin.pt n)).ι =
              nerveMap (Functor.Fiber.fiberInclusion : P.Fiber (FinPtd.of n) ⥤ D) ≫ L ∧
            IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l := by
  obtain ⟨E, L, q, hE, hq, hLq, hL, hcc, hfib⟩ :=
    exists_localization_over_large_fibres (p := upFunctor P) (fun d i f => by
      obtain ⟨b, φ, h⟩ := hp d f.down
      exact ⟨b, φ, (isStronglyCocartesian_upFunctor_iff f φ).2 h⟩)
      hW.upFunctor finPtdNerveIso.hom
  refine ⟨E, L, q, hE, hq, ⟨hLq, fun e he => ?_⟩, hL, fun n => ?_⟩
  · obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact hcc φ ((isStronglyCocartesian_upFunctor_iff ((upFunctor P).map φ) φ).2
      (isStronglyCocartesian_of_isCoCartesianEdge φ he))
  · obtain ⟨l, hl, hloc⟩ := hfib (ULiftHom.objUp (FinPtd.of n))
    have hpt : finPtdNerveIso.{u}.hom.app (op ⦋0⦌)
        (ComposableArrows.mk₀ (ULiftHom.objUp (FinPtd.of n))) = NFin.pt n :=
      ComposableArrows.ext₀ rfl
    revert hl hloc l
    rw [show NFin.pt n = finPtdNerveIso.{u}.hom.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (ULiftHom.objUp (FinPtd.of n))) from hpt.symm]
    intro l hl hloc
    refine ⟨(nerveUpFibreIso P (FinPtd.of n)).hom ≫ l, ?_,
      isLocalizationAt_iso_comp (nerveUpFibreIso P (FinPtd.of n)) (fun _ => Iff.rfl) hloc⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans rfl)

end InfinityCat.RelativeLocalization

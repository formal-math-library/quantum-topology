import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedUnion
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ImageTwists

/-!
# Twists and restrictions to closed substacks

## Main results

* `FurtherNotions.WebsterWilliamson.exists_closedPart_unitTwist_iso`: twists and shifts commute with the
  restriction to a closed substack, compatibly with the projections.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson.IsLocalisation

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A C : D ⥤ D} {τ : A ⟶ 𝟭 D}
  {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)

include h in
/-- An object without a subobject is the quotient of each object with a map to it that is an
isomorphism on quotients. -/
theorem exists_iso {X Y Z : D} (hY : IsZero (A.obj Y)) (q : X ⟶ Y) [IsIso (C.map q)] (m : X ≅ Z) :
    ∃ e : Y ≅ C.obj Z, q ≫ e.hom = m.hom ≫ η.app Z := by
  obtain ⟨δ, hδ⟩ := h.1 Y
  have : IsIso (η.app Y) := (Triangle.isZero₁_iff_isIso₂ _ hδ).1 hY
  refine ⟨asIso (η.app Y) ≪≫ (asIso (C.map q)).symm ≪≫ C.mapIso m, ?_⟩
  have h₁ := η.naturality q
  have h₂ := η.naturality m.hom
  simp only [Functor.id_obj, Functor.id_map] at h₁ h₂
  simp [reassoc_of% h₁, h₂]

end StatementNotions.WebsterWilliamson.IsLocalisation

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- Twists and shifts commute with the restriction to a closed part, compatibly with the
projections. -/
theorem exists_closedPart_unitTwist_iso (u : Rˣ) (n : ℤ) (V : OpenPart S)
    {M M' : Plus (WeilSheaf S F R)} (m : ((unitTwist S F u).mapDerivedPlus.obj M)⟦n⟧ ≅ M') :
    ∃ e : ((unitTwist S F u).mapDerivedPlus.obj ((closedPart F R V false).obj M))⟦n⟧ ≅
        (closedPart F R V false).obj M',
      ((unitTwist S F u).mapDerivedPlus.map ((toClosed F R V).app M))⟦n⟧' ≫ e.hom =
        m.hom ≫ (toClosed F R V).app M' := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V false
  let C := closedPart F R V false
  let W := (unitTwist S F u).mapDerivedPlus
  have h := isLocalisation_toClosed (F := F) (R := R) (V := V)
  obtain ⟨i⟩ := nonempty_closedPart_unitTwist_iso (F := F) u V false
  have h₁ : IsIso (C.map (W.map ((toClosed F R V).app M))) := by
    obtain ⟨δ, hδ⟩ := h.1 M
    refine (Triangle.isZero₁_iff_isIso₂ _
      (C.map_distinguished _ (W.map_distinguished _ hδ))).1 (.of_iso ?_ (i.symm.app _))
    exact W.map_isZero (h.2.2 M)
  have h₂ : IsIso (C.map ((shiftFunctor _ n).map (W.map ((toClosed F R V).app M)))) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso (C.commShiftIso n)).app (Arrow.mk _))).2
        (inferInstanceAs (IsIso ((shiftFunctor _ n).map (C.map (W.map ((toClosed F R V).app M))))))
  refine h.exists_iso ((isZero_extension_false_iff _).2 fun a ↦ .of_iso ?_
    ((restriction F R V).mapIso ((homologyShiftIso _ n a).app _ ≪≫
      ((unitTwist S F u).mapDerivedPlusHomologyIso (n + a)).app _))) _ m
  have h₃ := (isZero_restriction_iff_subsingleton _).1
    ((isZero_extension_false_iff _).1 (h.2.1 M) (n + a))
  exact (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ h₃ p hp

end FurtherNotions.WebsterWilliamson

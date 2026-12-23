import Canon.Lemmas.LanglandsSatake.Exact.CostalkBound
import Canon.Lemmas.LanglandsSatake.Exact.DirectImageBound
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyDual
import Canon.Lemmas.LanglandsSatake.HolonomicOperations

/-!
# When a family is a module

Let an open `U` have affine inclusion, as the complement of a fibre over a point of a curve has,
and let a closed immersion cover what is outside `U`.  A holonomic complex whose inverse images to
both are in degrees `≥ n` is in degrees `≥ n`.  Hence a complex which is a module on `U`, and whose
inverse image to the fibre and that of its dual are in degrees `≥ 0`, is a module; for a proper
direct image these are read on the fibre before it.

## Main results

* `LanglandsSatake.isGE_of_closed_and_open`
* `LanglandsSatake.exists_iso_single_of_fibre_bounds`
* `LanglandsSatake.exists_iso_single_push_of_fibre_bounds`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry Opposite
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Triangle

variable {C D : Type*} [Category C] [Category D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}

/-- A triangulated functor that inverts the second map of a triangle kills its first object. -/
private theorem isZero_obj_of_isIso_map (hT : Triangle.mk f g h ∈ distTriang C)
    (hg : IsIso (F.map g)) : IsZero (F.obj X) :=
  Triangle.isZero₁_of_isIso₂ _ (F.map_distinguished _ hT) hg

/-- A triangulated functor that kills the third object of a triangle inverts its first map. -/
private theorem isIso_map_of_isZero_obj (hT : Triangle.mk f g h ∈ distTriang C)
    (hZ : IsZero (F.obj Z)) : IsIso (F.map f) :=
  (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).1 hZ

end Triangle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include I in
/-- **Lower bounds from a closed subvariety and its complement.** -/
theorem isGE_of_closed_and_open {T Z : SmoothVariety k} (i : Z ⟶ T)
    [IsClosedImmersion (toSchemeHom i)] (U : T.obj.left.Opens) [IsAffineHom U.ι]
    (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i)) (hi : ∀ z, toSchemeHom i z ∉ U)
    (M : Hol.{w} T) (n : ℤ) (h₁ : ((P.holPull i).obj M).obj.IsGE n)
    (h₂ : ((P.holPull (openInclusion T U)).obj M).obj.IsGE n) : M.obj.IsGE n := by
  have := T.property.1
  have := Z.property.1
  have := (restrictOpen T U).property.1
  have : IsImmersion (openInclusion T U).hom.left := inferInstanceAs (IsImmersion U.ι)
  have : IsAffineHom (openInclusion T U).hom.left := inferInstanceAs (IsAffineHom U.ι)
  have hG : ((P.holPush (openInclusion T U)).obj
      ((P.holPull (openInclusion T U)).obj M)).obj.IsGE n :=
    isGE_directImage_of_isImmersion (openInclusion T U).hom
      ((P.holPull (openInclusion T U)).obj M).property h₂
  obtain ⟨F, g, d, hT⟩ := distinguished_cocone_triangle₁
    ((P.holOpenAdjunction (openInclusion T U)).unit.app M)
  have hu := isIso_pull_openInclusion_map_unit (P := P) U M
  have hz : ∀ x : point ⟶ T, pointImage x ∉ Set.range (toSchemeHom i) →
      IsZero ((P.holPull x).obj F) := fun x hx => by
    obtain ⟨x', rfl⟩ := exists_lift_openInclusion x ((hU _).resolve_right hx)
    obtain ⟨c⟩ := P.nonempty_holPullComp x' (openInclusion T U)
    exact ((P.holPull x').map_isZero (isZero_obj_of_isIso_map _ hT hu)).of_iso (c.app F).symm
  obtain ⟨e⟩ := nonempty_push_pull_iso_of_support P I i F hz
  have hg : IsIso ((P.holPull i).map g) := by
    refine isIso_map_of_isZero_obj (P.holPull i) hT (isZero_of_isZero_pull P fun y => ?_)
    obtain ⟨c⟩ := P.nonempty_holPullComp y i
    exact (isZero_pull_push_openInclusion P I U ((P.holPull (openInclusion T U)).obj M) (y ≫ i)
      fun h => hi _ h).of_iso (c.app _)
  have hiF := isGE_obj_of_iso (@asIso _ _ _ _ _ hg).symm h₁
  have hpush := isGE_directImage_of_isImmersion i.hom ((P.holPull i).obj F).property hiF
  have hF : F.obj.IsGE n := isGE_obj_of_iso e hpush
  exact isGE_obj₂ ((holonomicComplexes T.obj).ι.map_distinguished _ hT) n hF hG

variable {P} in
include I in
/-- **A family is a module.** A complex which is a module on the open, and whose inverse image to
the fibre and that of its dual are in degrees `≥ 0`, is a module. -/
theorem exists_iso_single_of_fibre_bounds {T Z : SmoothVariety k} (i : Z ⟶ T)
    [IsClosedImmersion (toSchemeHom i)] (U : T.obj.left.Opens) [IsAffineHom U.ι]
    (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i)) (hi : ∀ z, toSchemeHom i z ∉ U)
    (M : Hol.{w} T) (hge : ((P.holPull (openInclusion T U)).obj M).obj.IsGE 0)
    (hle : ((P.holPull (openInclusion T U)).obj M).obj.IsLE 0)
    (h₁ : ((P.holPull i).obj M).obj.IsGE 0)
    (h₂ : ((P.holPull i).obj ((P.holDual T).obj (op M))).obj.IsGE 0) :
    ∃ N, IsHolonomicDModule N ∧ Nonempty (M.obj ≅ (singleFunctor _ 0).obj N) := by
  have := T.property.1
  have := (restrictOpen T U).property.1
  have hM := isGE_of_closed_and_open P I i U hU hi M 0 h₁ hge
  obtain ⟨δ⟩ := nonempty_holDual_holPull_openInclusion_iso I T U M
  have hD : ((P.holDual T).obj (op M)).obj.IsGE 0 := by
    have h := isGE_duality_of_isLE (restrictOpen T U).obj _
      ((P.holPull (openInclusion T U)).obj M).property 0
    exact isGE_of_closed_and_open P I i U hU hi _ 0 h₂
      (isGE_obj_of_iso δ (neg_zero (G := ℤ) ▸ h))
  have hDD := isLE_duality_of_isGE T.obj _ ((P.holDual T).obj (op M)).property 0
  have hMle : M.obj.IsLE 0 := @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    ((holonomicComplexes T.obj).ι.mapIso ((P.holBiduality T).app M).symm) 0
    (neg_zero (G := ℤ) ▸ hDD)
  exact ⟨_, M.property.2 0, nonempty_iso_single_homology _ 0⟩

variable {P} in
include I in
/-- **A proper direct image is a module.** -/
theorem exists_iso_single_push_of_fibre_bounds {T' T Z' Z : SmoothVariety k} (π : T' ⟶ T)
    [IsProper (toSchemeHom π)] (i : Z ⟶ T) [IsClosedImmersion (toSchemeHom i)]
    (U : T.obj.left.Opens) [IsAffineHom U.ι] (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i))
    (hi : ∀ z, toSchemeHom i z ∉ U) (i' : Z' ⟶ T') (π₀ : Z' ⟶ Z)
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom π₀) (toSchemeHom π) (toSchemeHom i))
    (K : Hol.{w} T')
    (hge : ((P.holPull (openInclusion T U)).obj ((P.holPush π).obj K)).obj.IsGE 0)
    (hle : ((P.holPull (openInclusion T U)).obj ((P.holPush π).obj K)).obj.IsLE 0)
    (h₁ : ((P.holPush π₀).obj ((P.holPull i').obj K)).obj.IsGE 1)
    (h₂ : ((P.holPush π₀).obj ((P.holPull i').obj ((P.holDual T').obj (op K)))).obj.IsGE 1) :
    ∃ N, IsHolonomicDModule N ∧
      Nonempty (((P.holPush π).obj K).obj ≅ (singleFunctor _ 0).obj N) := by
  obtain ⟨b⟩ := I.operations.baseChange i' π₀ π i hsq
  obtain ⟨c⟩ := nonempty_holDual_comp_holPush_iso P π
  refine exists_iso_single_of_fibre_bounds I i U hU hi _ hge hle ?_ ?_
  · exact @Triangulated.TStructure.isGE_of_ge _ _ _ _ _ _ _ TStructure.t _ 0 1 (by omega)
      (isGE_obj_of_iso (b.app K).symm h₁)
  · exact @Triangulated.TStructure.isGE_of_ge _ _ _ _ _ _ _ TStructure.t _ 0 1 (by omega)
      (isGE_obj_of_iso ((b.app ((P.holDual T').obj (op K))).symm ≪≫
        (P.holPull i).mapIso (c.app (op K))) h₂)

end LanglandsSatake

end

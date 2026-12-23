import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedUnion
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Supports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SmoothBaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PerverseSupport

/-!
# Maps from and to complexes with support in a closed part

A map from a complex with support in a closed part lifts to the sections with support there. A map
to such a complex comes from the restriction to the closed part. A smooth inverse image respects the
sections with support in a closed part.

## Main definitions

* `FurtherNotions.WebsterWilliamson.supportLift`: the lift to the sections with support.
* `FurtherNotions.WebsterWilliamson.closedDesc`: the map from the restriction to the closed part.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_mapSupport`: the inverse image of the sections with support in
  a closed part.
-/

open CategoryTheory DerivedCategory Functor Limits Pretriangulated WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The map of the subobjects is an isomorphism, if the functor takes quotients to quotients. -/
theorem RespectsLocalisation.isIso_subMap {D D' : Type*} [Category* D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [Category* D'] [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
    [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] {A C : D ⥤ D} {τ : A ⟶ 𝟭 D}
    {η : 𝟭 D ⟶ C} {A' C' : D' ⥤ D'} {τ' : A' ⟶ 𝟭 D'} {η' : 𝟭 D' ⟶ C'} {L : D ⥤ D'}
    [L.CommShift ℤ] [L.IsTriangulated] [A'.CommShift ℤ] [A'.IsTriangulated]
    (h : RespectsLocalisation τ η τ' η' L) {M : D} {M' : D'} (m : L.obj M ⟶ M') [IsIso m]
    (hM : IsZero (A'.obj (L.obj (C.obj M)))) : IsIso (h.subMap m) := by
  have h₁ := h.isIso_app_map M
  obtain ⟨δ, hδ⟩ := h.source.1 M
  have h₂ : IsIso (A'.map (L.map (τ.app M))) := (Triangle.isZero₃_iff_isIso₁ _
    (A'.map_distinguished _ (L.map_distinguished _ hδ))).1 hM
  rw [subMap, A'.map_comp]
  infer_instance

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V V' V₀ : OpenPart S}
  {K K' L L' : Plus (WeilSheaf S F R)}

section Lift

variable (F R V) in
/-- The sections with support in a closed part are a localisation. -/
theorem isLocalisation_fromSupport : IsLocalisation (fromSupport F R V)
    ((rightDerivedIdIso _).inv ≫ derivedMap (Charts.restrictionAdjunction F R V).unit) :=
  isLocalisation_directImage (extensionByZeroAdjunction F R V) _

variable (hK : IsZero ((extension F R V true).obj K)) (a : K ⟶ L)

include hK in
/-- A complex with support in a closed part is its own sections with support. -/
theorem isIso_fromSupport_app : IsIso ((fromSupport F R V).app K) := by
  obtain ⟨δ, hδ⟩ := (isLocalisation_fromSupport F R V).1 K
  exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 hK

/-- The lift of a map to the sections with support in a closed part. -/
def supportLift : K ⟶ (closedPart F R V true).obj L :=
  have := isIso_fromSupport_app hK
  inv ((fromSupport F R V).app K) ≫ (closedPart F R V true).map a

/-- The lift followed by the inclusion of the sections with support. -/
@[reassoc]
theorem supportLift_comp : supportLift hK a ≫ (fromSupport F R V).app L = a := by
  have := isIso_fromSupport_app hK
  rw [supportLift, Category.assoc, IsIso.inv_comp_eq]
  exact (fromSupport F R V).naturality a

include hK in
/-- The inclusion of the sections with support determines maps. -/
theorem hom_ext_fromSupport {x y : K ⟶ (closedPart F R V true).obj L}
    (h : x ≫ (fromSupport F R V).app L = y ≫ (fromSupport F R V).app L) : x = y := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V true
  have := isIso_fromSupport_app hK
  have := (isLocalisation_fromSupport F R V).isIso_map_left L
  refine (cancel_epi ((fromSupport F R V).app K)).1 ((isLocalisation_fromSupport F R V).lift_unique
    ((fromSupport F R V).app L) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

variable {a} in
/-- The lift is an isomorphism, if the map is one on the sections with support. -/
theorem isIso_supportLift (h : IsIso ((closedPart F R V true).map a)) :
    IsIso (supportLift hK a) := by
  have := isIso_fromSupport_app hK
  rw [supportLift]
  infer_instance

end Lift

section Desc

variable (hL : IsZero ((extension F R V false).obj L)) (a : K ⟶ L)

include hL in
/-- A complex with support in a closed part is its own restriction. -/
theorem isIso_toClosed_app_of_isZero : IsIso ((toClosed F R V).app L) := by
  obtain ⟨δ, hδ⟩ := (isLocalisation_toClosed F R V).1 L
  exact (Triangle.isZero₁_iff_isIso₂ _ hδ).1 hL

/-- The map from the restriction to a closed part that a map to a complex with support there
gives. -/
def closedDesc : (closedPart F R V false).obj K ⟶ L :=
  have := isIso_toClosed_app_of_isZero hL
  (closedPart F R V false).map a ≫ inv ((toClosed F R V).app L)

/-- The projection to the restriction followed by the map. -/
@[reassoc]
theorem toClosed_comp_closedDesc : (toClosed F R V).app K ≫ closedDesc hL a = a := by
  have := isIso_toClosed_app_of_isZero hL
  rw [closedDesc, ← Category.assoc, IsIso.comp_inv_eq]
  exact ((toClosed F R V).naturality a).symm

include hL in
/-- The projection to the restriction determines maps. -/
theorem hom_ext_toClosed {x y : (closedPart F R V false).obj K ⟶ L}
    (h : (toClosed F R V).app K ≫ x = (toClosed F R V).app K ≫ y) : x = y := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V false
  have := isIso_toClosed_app_of_isZero hL
  have := (isLocalisation_toClosed F R V).isIso_map_right K
  refine (cancel_mono ((toClosed F R V).app L)).1 ((isLocalisation_toClosed F R V).desc_unique
    ((toClosed F R V).app K) ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

end Desc

section Supports

variable {a : K ⟶ L}

/-- The inclusion of the sections with support in a closed part is an isomorphism on the sections
with support in a smaller one. -/
theorem isIso_closedPart_map_fromSupport (h : V.1 ≤ V₀.1) (K : Plus (WeilSheaf S F R)) :
    IsIso ((closedPart F R V₀ true).map ((fromSupport F R V).app K)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V₀ true
  obtain ⟨δ, hδ⟩ := (isLocalisation_fromSupport F R V).1 K
  exact (Triangle.isZero₃_iff_isIso₁ _ ((closedPart F R V₀ true).map_distinguished _ hδ)).1
    (isZero_closedPart_of_le h ((isLocalisation_fromSupport F R V).2.1 K))

/-- A map that is an isomorphism on the sections with support in a closed part is one on those with
support in a smaller one. -/
theorem isIso_closedPart_map_of_le (h : V.1 ≤ V₀.1) (ha : IsIso ((closedPart F R V true).map a)) :
    IsIso ((closedPart F R V₀ true).map a) := by
  have := isIso_closedPart_map_fromSupport (F := F) (R := R) h
  refine (NatIso.isIso_map_iff (NatIso.ofComponents (fun K ↦ asIso ((closedPart F R V₀ true).map
    ((fromSupport F R V).app K))) fun f ↦ ?_ : closedPart F R V true ⋙ closedPart F R V₀ true ≅
      closedPart F R V₀ true) a).1 ?_
  · exact ((closedPart F R V₀ true).map_comp _ _).symm.trans ((congrArg (closedPart F R V₀ true).map
      ((fromSupport F R V).naturality f)).trans ((closedPart F R V₀ true).map_comp _ _))
  · exact Functor.map_isIso (closedPart F R V₀ true) ((closedPart F R V true).map a)

end Supports

variable {φ : Map S T} (hφ : φ.IsSmooth) {U : OpenPart S} {V : OpenPart T}

/-- The inverse image of the sections with support in a closed part are the sections with support in
its inverse image. -/
theorem isIso_mapSupport (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A ↔ φ.onPoints x ∈ V.1 A) {M : Plus (WeilSheaf T F R)} {M' : Plus (WeilSheaf S F R)}
    (m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ M') [IsIso m] :
    IsIso (mapSupport hφ (fun A _ _ x ↦ (h A x).1) m) := by
  obtain rfl : U = openPreimage φ V := Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦
    SetLike.ext (h A))
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R (openPreimage φ V) true
  refine (respectsLocalisation_support hφ fun A _ _ x ↦ (h A x).1).isIso_subMap m ?_
  obtain ⟨e⟩ := @nonempty_closedPart_inverseImage_iso _ _ _ _ _ F _ _ _ _ hφ R _ V
  exact ((inverseImage hφ R).mapDerivedPlus.map_isZero ((isLocalisation_fromSupport F R V).2.1
    M)).of_iso (e.symm.app _)

end FurtherNotions.WebsterWilliamson

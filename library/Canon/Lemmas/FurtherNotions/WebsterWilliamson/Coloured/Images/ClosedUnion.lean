import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedMaps

/-!
# Restrictions to closed parts

The restriction of a complex to a closed part of a quotient stack is a localisation, and vanishes
off the closed part. The restriction of an inverse image to the inverse image of the closed part is
the inverse image of the restriction.

## Main definitions

* `FurtherNotions.WebsterWilliamson.toClosedPair`: the projection to the restriction to two closed
  parts, one after the other.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_mapClosed`: the restriction of an inverse image.
* `FurtherNotions.WebsterWilliamson.isLocalisation_toClosed`: the restriction is a localisation.
-/

open CategoryTheory DerivedCategory Functor Limits Pretriangulated WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The map of the quotients is an isomorphism, if the functor takes quotients to quotients. -/
theorem RespectsLocalisation.isIso_of_comp_eq {D D' : Type*} [Category* D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [Category* D'] [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
    [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] {A C : D ⥤ D} {τ : A ⟶ 𝟭 D}
    {η : 𝟭 D ⟶ C} {A' C' : D' ⥤ D'} {τ' : A' ⟶ 𝟭 D'} {η' : 𝟭 D' ⟶ C'} {L : D ⥤ D'}
    [L.CommShift ℤ] [L.IsTriangulated] [C'.CommShift ℤ] [C'.IsTriangulated]
    (h : RespectsLocalisation τ η τ' η' L) {M : D} {M' : D'} {m : L.obj M ⟶ M'} [IsIso m]
    (hM : IsZero (A'.obj (L.obj (C.obj M)))) {p : L.obj (C.obj M) ⟶ C'.obj M'}
    (hp : L.map (η.app M) ≫ p = m ≫ η'.app M') : IsIso p := by
  have h₁ : IsIso (η'.app (L.obj (C.obj M))) := by
    obtain ⟨δ, hδ⟩ := h.target.1 (L.obj (C.obj M))
    exact (Triangle.isZero₁_iff_isIso₂ _ hδ).1 hM
  have h₂ := h.isIso_map_map M
  have h₃ := h.target.isIso_map_right M'
  have h₄ : IsIso (C'.map p) := by
    refine IsIso.of_isIso_fac_left (f := C'.map (L.map (η.app M))) (h := C'.map m ≫ C'.map
      (η'.app M')) ?_
    rw [← C'.map_comp, hp, C'.map_comp]
  have h₅ := h.target.isIso_right M'
  exact IsIso.of_isIso_fac_right (η'.naturality p)

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- An extension by zero from an open part vanishes if and only if the cohomology vanishes there. -/
theorem isZero_extension_false_iff {U : OpenPart S} (X : Plus (WeilSheaf S F R)) :
    IsZero ((extension F R U false).obj X) ↔
      ∀ n, IsZero ((restriction F R U).obj ((Plus.homologyFunctor _ n).obj X)) :=
  isZero_extension_iff (extensionByZeroAdjunction F R U) (Charts.restrictionAdjunction F R U) X

section MapClosed

variable {φ : Map S T} (hφ : φ.IsSmooth) {U : OpenPart S} {V : OpenPart T}

/-- The inverse image of a restriction to a closed part vanishes off the closed part. -/
theorem isZero_extension_inverseImage_closedPart
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ U.1 A → φ.onPoints x ∈ V.1 A)
    (X : Plus (WeilSheaf T F R)) : IsZero ((extension F R U false).obj
      ((inverseImage hφ R).mapDerivedPlus.obj ((closedPart F R V false).obj X))) := by
  refine (isZero_extension_false_iff _).2 fun n ↦ ?_
  refine .of_iso ?_ ((restriction F R U).mapIso (((inverseImage hφ R).mapDerivedPlusHomologyIso
    n).app _))
  have h₁ := (isZero_restriction_iff_subsingleton _).1 ((isZero_extension_false_iff _).1
    ((isLocalisation_extension (extensionByZeroAdjunction F R V)
      (Charts.restrictionAdjunction F R V)).2.1 X) n)
  exact (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ h₁ ((chartMap hφ).obj p) (h _ _ hp)

/-- The inverse image of the restriction to a closed part is the restriction to its inverse
image. -/
theorem isIso_mapClosed (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A ↔ φ.onPoints x ∈ V.1 A) {M : Plus (WeilSheaf T F R)} {M' : Plus (WeilSheaf S F R)}
    (m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ M') [IsIso m] :
    IsIso (mapClosed hφ (fun A _ _ x ↦ (h A x).2) m) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U false
  exact (respectsLocalisation_closed hφ fun A _ _ x ↦ (h A x).2).isIso_of_comp_eq
    (isZero_extension_inverseImage_closedPart hφ (fun A _ _ x ↦ (h A x).1) M)
    (comp_mapClosed hφ _ m)

end MapClosed

section Closed

variable {V V' V₀ : OpenPart S}

variable (F R V) in
/-- The restriction to a closed part is a localisation. -/
theorem isLocalisation_toClosed : IsLocalisation
    (derivedMap (extensionByZeroAdjunction F R V).counit ≫ (rightDerivedIdIso _).hom)
      (toClosed F R V) :=
  isLocalisation_extension _ (Charts.restrictionAdjunction F R V)

/-- An extension by zero from an open part vanishes off a larger one. -/
theorem isZero_closedPart_extension_of_le
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A → x ∈ V₀.1 A)
    (X : Plus (WeilSheaf S F R)) :
    IsZero ((closedPart F R V₀ false).obj ((extension F R V false).obj X)) := by
  let adj := extensionByZeroAdjunction F R V₀
  let adj' := extensionByZeroAdjunction F R V
  obtain ⟨_, _⟩ := exact_cokernel_counit adj (Charts.restrictionAdjunction F R V₀)
  refine (isZero_rightDerived_iff (cokernel adj.counit) _).2 fun n ↦ ?_
  obtain ⟨e⟩ := nonempty_homology_extension_iso adj' (Charts.restrictionAdjunction F R V) X n
  refine .of_iso ?_ ((cokernel adj.counit).mapIso e)
  let p := (cokernel.π adj.counit).app ((extensionByZero F R V).obj
    ((restriction F R V).obj ((Plus.homologyFunctor _ n).obj X)))
  have : Epi p := epi_of_isColimit_cofork (isColimitCokernelApp adj.counit _)
  refine IsZero.of_epi_eq_zero p ((adj'.homEquiv _ _).injective (IsZero.eq_of_tgt ?_ _ _))
  have := (Charts.restrictionAdjunction F R V₀).leftAdjoint_preservesColimits
  have h₁ := (isZero_restriction_iff_subsingleton _).1 (kernel_cokernel_counit adj
    ((extensionByZero F R V).obj ((restriction F R V).obj ((Plus.homologyFunctor _ n).obj X))))
  exact (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ h₁ p (h _ _ hp)

/-- The restriction to a closed part does not change the restriction to a smaller one. -/
theorem isIso_map_toClosed_of_le
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A → x ∈ V₀.1 A)
    (M : Plus (WeilSheaf S F R)) :
    IsIso ((closedPart F R V₀ false).map ((toClosed F R V).app M)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V₀ false
  obtain ⟨δ, hδ⟩ := (isLocalisation_toClosed F R V).1 M
  exact (Triangle.isZero₁_iff_isIso₂ _ ((closedPart F R V₀ false).map_distinguished _ hδ)).1
    (isZero_closedPart_extension_of_le h M)

/-- The restriction to a closed part vanishes where the complex does. -/
theorem isZero_restriction_closedPart_false {M : Plus (WeilSheaf S F R)} {n : ℤ}
    (h : IsZero ((restriction F R V').obj ((Plus.homologyFunctor _ n).obj M))) :
    IsZero ((restriction F R V').obj
      ((Plus.homologyFunctor _ n).obj ((closedPart F R V false).obj M))) := by
  let adj := extensionByZeroAdjunction F R V
  obtain ⟨_, _⟩ := exact_cokernel_counit adj (Charts.restrictionAdjunction F R V)
  have := (Charts.restrictionAdjunction F R V').leftAdjoint_preservesColimits
  let p := (cokernel.π adj.counit).app ((Plus.homologyFunctor _ n).obj M)
  have : Epi p := epi_of_isColimit_cofork (isColimitCokernelApp adj.counit _)
  exact (IsZero.of_epi ((restriction F R V').map p) h).of_iso ((restriction F R V').mapIso
    ((Plus.homologyFunctor _ n).mapIso ((cokernel adj.counit).rightDerivedPlusIsoOfExact.app M) ≪≫
      ((cokernel adj.counit).mapDerivedPlusHomologyIso n).app M))

/-- The restriction to a closed part vanishes off it. -/
theorem isZero_restriction_homology_closedPart (M : Plus (WeilSheaf S F R)) (n : ℤ) :
    IsZero ((restriction F R V).obj
      ((Plus.homologyFunctor _ n).obj ((closedPart F R V false).obj M))) :=
  (isZero_extension_false_iff _).1 ((isLocalisation_toClosed F R V).2.1 M) n

variable (F R V V') in
/-- The restriction to two closed parts, one after the other. -/
def toClosedPair (M : Plus (WeilSheaf S F R)) :
    M ⟶ (closedPart F R V false).obj ((closedPart F R V' false).obj M) :=
  (toClosed F R V').app M ≫ (toClosed F R V).app ((closedPart F R V' false).obj M)

end Closed

end FurtherNotions.WebsterWilliamson

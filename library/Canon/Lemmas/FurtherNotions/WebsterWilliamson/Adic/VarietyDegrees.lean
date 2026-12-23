import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceComponents
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TranslatedSheaves

/-!
# The degrees of a perverse complex on a variety and on its quotient

Let an affine algebraic group act on a variety. An equivariant complex that is perverse on the
variety satisfies the conditions on a perverse complex for all irreducible closed subvarieties. Then
it satisfies them also for the closed subvarieties that the group preserves, with open parts that
the group preserves. The group need not be connected.

## Main results

* `FurtherNotions.WebsterWilliamson.hasPerverseDegrees_of_inverseImage`: the degrees of a complex on the
  quotient, from those of the complex on the variety.
* `FurtherNotions.WebsterWilliamson.hasPerverseDegrees_toWeilRational`: the degrees of a perverse
  complex.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {R : Type} [CommRing R] {ℓ : ℕ}

section

variable [Algebra.IsAlgebraic k F] {U U' V : OpenPart S}

/-- The restriction of a sheaf to a closed substack, on an open part `V`, depends only on the points
of the substack in `V`. -/
theorem isTorsion_closedPartObj_of_inf_le (h : V.1 ⊓ U.1 ≤ U'.1) {Y : Charts.WeilSheaf S F R}
    (hY : IsTorsion ℓ ((Charts.restriction F R V).obj
      (closedPartObj (Charts.openSubstack_of_hom F U) Y))) :
    IsTorsion ℓ ((Charts.restriction F R V).obj
      (closedPartObj (Charts.openSubstack_of_hom F U') Y)) := by
  rw [isTorsion_restriction_iff] at hY ⊢
  obtain ⟨n, hn⟩ := hY
  refine ⟨n, fun p hp y ↦ ?_⟩
  have hs := isOpenQuotient_toClosedPart (Charts.openSubstack_of_hom F U) Y
  have hs' := isOpenQuotient_toClosedPart (Charts.openSubstack_of_hom F U') Y
  obtain ⟨T, hT, hy⟩ := exists_toClosedPart_eq y
  refine section_ext _ hT fun q f hf ↦ ?_
  obtain ⟨x, hx⟩ := hy f hf
  have hq : Charts.openSubstack F V q := Charts.openSubstack_of_hom F V f hp
  have h₁ := (hs.app_eq_zero_iff (ℓ ^ n • x)).1 ((map_nsmul _ _ _).trans (hn q hq _))
  rw [map_zero, map_nsmul, ← hx, ← map_nsmul]
  refine (hs'.app_eq_zero_iff _).2 ((etaleTopology S F).superset_covering ?_ h₁)
  exact fun r g hg ↦ hg.imp_left fun hr ↦ h _ _ _ ⟨Charts.openSubstack_of_hom F V g hq, hr⟩

/-- The cohomology sheaves of the restriction of a complex to a closed substack. -/
theorem nonempty_homology_closedPart_false_iso (U : OpenPart S) (j : ℤ)
    (K : Plus (Charts.WeilSheaf S F R)) :
    Nonempty ((Plus.homologyFunctor _ j).obj ((Charts.closedPart F R U false).obj K) ≅
      closedPartObj (Charts.openSubstack_of_hom F U) ((Plus.homologyFunctor _ j).obj K)) := by
  let adj := Charts.extensionByZeroAdjunction F R U
  obtain ⟨_, _⟩ := exact_cokernel_counit adj (Charts.restrictionAdjunction F R U)
  exact ⟨(homologyRightDerivedIso (cokernel adj.counit) j).app _ ≪≫
    ((isOpenQuotient_toClosedPart _ _).exists_iso (isOpenQuotient_cokernel_π U _)).choose.symm⟩

/-- The cohomology sheaves of the restrictions of a complex to a closed substack, on an open part
`V`, depend only on the points of the substack in `V`. -/
theorem isTorsion_closedPart_congr (h : V.1 ⊓ U.1 ≤ U'.1) (h' : V.1 ⊓ U'.1 ≤ U.1) {b : Bool} {j : ℤ}
    {K : Plus (Charts.WeilSheaf S F R)} (hK : IsTorsion ℓ ((Charts.restriction F R V).obj
      ((Plus.homologyFunctor _ j).obj ((Charts.closedPart F R U b).obj K)))) :
    IsTorsion ℓ ((Charts.restriction F R V).obj
      ((Plus.homologyFunctor _ j).obj ((Charts.closedPart F R U' b).obj K))) := by
  let G := Charts.restriction F R V
  obtain _ | _ := b
  · obtain ⟨e⟩ := nonempty_homology_closedPart_false_iso U j K
    obtain ⟨e'⟩ := nonempty_homology_closedPart_false_iso U' j K
    exact (isTorsion_closedPartObj_of_inf_le h (hK.of_iso (G.mapIso e.symm))).of_iso (G.mapIso e')
  · have key (Y : Plus (Charts.WeilSheaf S F R)) : IsTorsion ℓ (G.obj
        ((Plus.homologyFunctor _ j).obj Y)) ↔ IsTorsion ℓ ((Plus.homologyFunctor _ j).obj
          ((openRestriction F R V).mapDerivedPlus.obj Y)) := by
      have : (openSheaves F R V).Additive := { }
      exact (((IsTorsion ℓ).prop_iff_of_iso (((openRestriction F R V).mapDerivedPlusHomologyIso
        j).app _)).trans (IsTorsion.map_iff (openSheaves F R V))).symm
    have hU : V.restrict U = V.restrict U' := Subtype.ext (funext fun A ↦ funext fun _ ↦
      funext fun _ ↦ SetLike.ext fun x ↦ ⟨fun hx ↦ h _ _ _ ⟨x.2, hx⟩, fun hx ↦ h' _ _ _ ⟨x.2, hx⟩⟩)
    obtain ⟨e⟩ := nonempty_closedPart_openRestriction_iso F R V U
    obtain ⟨e'⟩ := nonempty_closedPart_openRestriction_iso F R V U'
    rw [key] at hK ⊢
    rw [← hU] at e'
    exact hK.of_iso ((Plus.homologyFunctor _ j).mapIso ((e' ≪≫ e.symm).app K))

end

variable [IsAlgClosure k F] [S.IsAlgebraic]

/-- **Perverse complexes on the variety and on the quotient.** An equivariant complex has the
degrees of a perverse complex on the quotient, where the conditions are those for the closed
subvarieties that the group preserves, if it has them on the variety, for all irreducible closed
subvarieties. -/
theorem hasPerverseDegrees_of_inverseImage {X : Plus (WeilSystem S F R)} (h : HasPerverseDegrees ℓ
    ((Weil.inverseImage F S.isSmooth_fromSpace R).mapDerivedPlus.obj X)) :
    HasPerverseDegrees ℓ X := by
  intro U d hU hd
  obtain ⟨U₀, V₁, h₁, h₂, h₃, h₄, h₅⟩ := exists_isIrreducibleComplement_spaceStack hd
  obtain ⟨V₀, hV₀, hle, hge⟩ := h U₀ d h₂ h₃
  obtain ⟨V, hVV₀, hVV₁, hVU₀⟩ := exists_le_of_isIrreducibleComplement h₂ hV₀ h₄
  obtain ⟨W, hVW, hW⟩ := exists_isTorsion_restriction_of_fromSpace F V
  have h₆ : V.1 ⊓ U₀.1 ≤ (openPreimage S.fromSpace U).1 := (inf_le_inf_right _ hVV₁).trans h₅
  have key {b : Bool} {j : ℤ} (hj : IsTorsion ℓ ((Weil.closedPart F R U₀ b ⋙
      Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U₀ ⋙ Weil.restriction F V₀ R).obj
        ((Weil.inverseImage F S.isSmooth_fromSpace R).mapDerivedPlus.obj X))) :
      IsTorsion ℓ ((Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U ⋙
        Weil.restriction F W R).obj X) := by
    let T := (toSystem S F R).mapDerivedPlus
    let e := (T.objObjPreimageIso X).symm
    obtain ⟨i⟩ := nonempty_homology_closedPart_inverseImage_iso F U S.isSmooth_fromSpace
      (b := b) (j := j) (T.objPreimage X)
    refine (isTorsion_homology_closedPart_iff e).2 (hW ?_)
    refine IsTorsion.of_iso ?_ ((Charts.restriction F R V).mapIso i.symm)
    refine isTorsion_closedPart_congr h₆ (inf_le_right.trans h₁) ?_
    exact (isTorsion_homology_closedPart_iff (Functor.mapIso _ e ≪≫ (derivedSquare
      (inverseImageSystemIso F S.isSmooth_fromSpace R).symm).app _)).1
        (isTorsion_restriction_of_le hVV₀ hj)
  exact ⟨W, fun h ↦ hVU₀ ((hVW.trans fun A _ _ x hx ↦ h A _ _ hx).trans h₁),
    fun j hj ↦ key (hle j hj), fun j hj ↦ key (hge j hj)⟩

variable [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- The complex of Weil systems has the degrees of a perverse complex, if the complex of `ℓ`-adic
systems is perverse. -/
theorem hasPerverseDegrees_toWeilRational {K : Adic.RationalComplex S F E}
    (h : Adic.IsPerverse K) :
    Weil.HasLattice (HasPerverseDegrees ℓ) ((toWeilRational S F E).obj K) := by
  rw [isPerverse_eq] at h
  exact hasLattice_toWeilRational (fun _ ↦ hasPerverseDegrees_of_inverseImage) h

end FurtherNotions.WebsterWilliamson

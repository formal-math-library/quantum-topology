import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenIntersection
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.ExactMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Maps

/-!
# Maps between `ℓ`-adic complexes

The `ℓ`-adic systems are Weil systems. Their complexes have the same maps, if an open part of every
closed substack has the following property: there the restriction of the source lies in degrees at
most `d`, and the sections of the target with support in the closed substack lie in degrees at least
`d`, for some number `d`.

## Main results

* `FurtherNotions.WebsterWilliamson.homBijectiveBelow_adicι`
* `FurtherNotions.WebsterWilliamson.bijective_map_adicι`: the degrees for sheaves on the charts.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack Pretriangulated
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

section

variable (F E) (U : OpenPart S)

/-- The sections of an `ℓ`-adic complex with support outside `U` are those of the complex of Weil
systems. -/
theorem nonempty_support_adicι_iso :
    Nonempty ((kernel (Adjunction.ofIsLeftAdjoint
        (Adic.restriction F E U)).unit).rightDerivedFunctorPlus ⋙ (adicι S F E).mapDerivedPlus ≅
      (adicι S F E).mapDerivedPlus ⋙ (kernel (Adjunction.ofIsLeftAdjoint
        (Weil.restriction F U (IntegerRing E))).unit).rightDerivedFunctorPlus) := by
  let _ := HasDerivedCategory.standard (Weil.restriction F U (IntegerRing E)).kernel.FullSubcategory
  obtain ⟨e⟩ := nonempty_closedSupport_iso F E U
  obtain ⟨e₁⟩ := nonempty_rightAdjoint_rightDerived_iso (.ofIsLeftAdjoint (Adic.restriction F E U))
  obtain ⟨e₂⟩ := nonempty_rightAdjoint_rightDerived_iso
    (.ofIsLeftAdjoint (Weil.restriction F U (IntegerRing E)))
  let i := (mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus (closedιIso F E U).symm ≪≫
    mapDerivedPlusComp _ _
  exact ⟨isoWhiskerRight e₁.symm _ ≪≫ Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ i ≪≫
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e _ ≪≫ Functor.associator _ _ _ ≪≫
      isoWhiskerLeft _ e₂⟩

/-- The restriction of an `ℓ`-adic complex to `U`, extended by zero, is that of the complex of Weil
systems. -/
def extensionAdicιIso : (Adic.restriction F E U ⋙
      (Adic.restriction F E U).leftAdjoint).rightDerivedFunctorPlus ⋙ (adicι S F E).mapDerivedPlus ≅
    (adicι S F E).mapDerivedPlus ⋙ (Weil.restriction F U (IntegerRing E) ⋙
      (Weil.restriction F U (IntegerRing E)).leftAdjoint).rightDerivedFunctorPlus :=
  isoWhiskerRight (rightDerivedExactIso _) _ ≪≫ (mapDerivedPlusComp _ _).symm ≪≫
    NatIso.mapDerivedPlus (restrictionExtensionIso F E U) ≪≫ mapDerivedPlusComp _ _ ≪≫
      isoWhiskerLeft _ (rightDerivedExactIso _).symm

end

/-- An `ℓ`-adic complex vanishes on an open substack if and only if the complex of Weil systems
does. -/
theorem isZero_restriction_adicι_iff {U : OpenPart S} {X : Plus (Adic.ModuleSystem S F E)} :
    IsZero ((Weil.restriction F U (IntegerRing E)).mapDerivedPlus.obj
      ((adicι S F E).mapDerivedPlus.obj X)) ↔
        ∀ n, IsZero ((Adic.restriction F E U).obj ((Plus.homologyFunctor _ n).obj X)) := by
  let L := Weil.restriction F U (IntegerRing E)
  refine (WebsterWilliamson.isZero_iff_homology _).trans (forall_congr' fun n ↦ ?_)
  let e := (L.mapDerivedPlusHomologyIso n).app ((adicι S F E).mapDerivedPlus.obj X) ≪≫
    L.mapIso (((adicι S F E).mapDerivedPlusHomologyIso n).app X)
  exact ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 ((adicι _ F E).map_injective
    ((h.of_iso e.symm).eq_of_src _ _)), fun h ↦ ((adicι _ F E).map_isZero h).of_iso e⟩

/-- Let `X` vanish on `U` and come from `V`. On `V` let it lie in degrees at most `d`, and let the
sections of `Y` with support outside `U` lie in degrees at least `d`. Then `X` has the same maps to
`Y` as complexes of Weil systems. -/
theorem homBijectiveBelow_adicι_of_degrees {U V : OpenPart S} {X Y : Plus (Adic.ModuleSystem S F E)}
    (hU : ∀ n, IsZero ((Adic.restriction F E U).obj ((Plus.homologyFunctor _ n).obj X)))
    (hV : IsZero ((cokernel (Adjunction.ofIsRightAdjoint
      (Adic.restriction F E V)).counit).rightDerivedFunctorPlus.obj X)) {d : ℤ} (hX : X.IsLE d)
    (hY : ∀ n < d, IsZero ((Adic.closedSupport F E U ⋙ Plus.homologyFunctor _ n ⋙
      Adic.closedImage F E U ⋙ Adic.restriction F E V).obj Y)) :
    homBijectiveBelow (adicι S F E).mapDerivedPlus Y X := by
  obtain ⟨e⟩ := nonempty_support_adicι_iso F E U
  let _ (G : Adic.ModuleSystem S F E ⥤ Adic.ModuleSystem S F E) [G.Additive] :=
    G.rightDerivedPlusCommShift
  have (G : Adic.ModuleSystem S F E ⥤ Adic.ModuleSystem S F E) [G.Additive] :=
    G.isTriangulated_rightDerivedFunctorPlus
  let adj (U : OpenPart S) := Adjunction.ofIsRightAdjoint (Adic.restriction F E U)
  let adj' (U : OpenPart S) := Adjunction.ofIsLeftAdjoint (Adic.restriction F E U)
  have h := isLocalisation_directImage (adj U) (adj' U)
  have h' := isLocalisation_directImage
    (.ofIsRightAdjoint (Weil.restriction F U (IntegerRing E))) (.ofIsLeftAdjoint _)
  have h₁ := isLocalisation_extension (adj V) (adj' V)
  have h₁' := isLocalisation_extension
    (.ofIsRightAdjoint (Weil.restriction F V (IntegerRing E))) (.ofIsLeftAdjoint _)
  refine homBijectiveBelow_of_isLocalisation h h' e ?_ (homBijectiveBelow_of_isLocalisation h₁ h₁'
    (extensionAdicιIso F E V) hV (homBijectiveBelow_mapDerivedPlus _ hX ?_))
  · obtain ⟨i⟩ := (nonempty_openExtension_comp_iso (adj U) (adj' U)).2.1
    exact (Functor.map_isZero _ ((isZero_extension_iff (adj U) (adj' U) X).2 hU)).of_iso
      (i.symm.app X)
  · obtain ⟨i⟩ := nonempty_rightAdjoint_rightDerived_iso (adj' U)
    obtain ⟨_, _⟩ := exact_comp_extension (adj V) (adj' V)
    rw [← Plus.isGE_ι_obj_iff, isGE_iff]
    intro n hn
    let e := (Plus.homologyFunctor _ n).mapIso (i.app Y).symm ≪≫
      ((Adic.closedImage F E U).mapDerivedPlusHomologyIso n).app _
    exact ((Adic.restriction F E V).leftAdjoint.map_isZero ((hY n hn).of_iso
      ((Adic.restriction F E V).mapIso e))).of_iso ((homologyRightDerivedIso _ n).app _)

/-- Let `f` be an epimorphism to a system that vanishes on `U`. If the restriction of the source to
the complement of `U` vanishes on `V`, then the target does. -/
theorem isZero_restriction_of_epi {U V : OpenPart S} {M N : Adic.ModuleSystem S F E} (f : M ⟶ N)
    [Epi f] (hN : IsZero ((Adic.restriction F E U).obj N))
    (hM : IsZero ((Adic.restriction F E V).obj
      ((Adic.closedImage F E U).obj ((Adic.closedImage F E U).leftAdjoint.obj M)))) :
    IsZero ((Adic.restriction F E V).obj N) := by
  let adj := Adjunction.ofIsRightAdjoint (Adic.closedImage F E U)
  let N' : Adic.ClosedSystem F E U := ⟨N, hN⟩
  let g := (adj.homEquiv M N').symm f
  have hg : adj.unit.app M ≫ (Adic.closedImage F E U).map g = f :=
    (adj.homEquiv_unit M N' g).symm.trans ((adj.homEquiv M N').apply_symm_apply f)
  have : Epi ((Adic.closedImage F E U).map g) := epi_of_epi_fac hg
  exact hM.of_epi ((Adic.restriction F E V).map ((Adic.closedImage F E U).map g))

/-- **Maps between `ℓ`-adic complexes.** On an open part of every closed substack, let the
restriction of `X` lie in degrees at most `d`, and the sections of `Y` with support in degrees at
least `d`. Then `X` has the same maps to `Y` as complexes of Weil systems. -/
theorem homBijectiveBelow_adicι (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {X Y : Plus (Adic.ModuleSystem S F E)}
    (h : ∀ U : OpenPart S, U.1 ≠ ⊤ → ∃ (V : OpenPart S) (d : ℤ), ¬ V.1 ≤ U.1 ∧
      (∀ n > d, IsZero ((Adic.closedRestriction F E U ⋙ Plus.homologyFunctor _ n ⋙
        Adic.closedImage F E U ⋙ Adic.restriction F E V).obj X)) ∧
      ∀ n < d, IsZero ((Adic.closedSupport F E U ⋙ Plus.homologyFunctor _ n ⋙
        Adic.closedImage F E U ⋙ Adic.restriction F E V).obj Y)) :
    homBijectiveBelow (adicι S F E).mapDerivedPlus Y X := by
  suffices ∀ (U : OpenPart S) (X' : Plus (Adic.ModuleSystem S F E)),
      (∀ n, IsZero ((Adic.restriction F E U).obj ((Plus.homologyFunctor _ n).obj X')) ∧
        ∃ p : (Plus.homologyFunctor _ n).obj X ⟶ (Plus.homologyFunctor _ n).obj X', Epi p) →
          homBijectiveBelow (adicι S F E).mapDerivedPlus Y X' by
    obtain ⟨O, -, hO⟩ := OpenPart.exists_union (∅ : Set (OpenPart S))
    exact this O X fun n ↦ ⟨isZero_restriction_adicι_iff.1
      (isZero_restriction_of_union hO fun U hU ↦ hU.elim) n, 𝟙 _, inferInstance⟩
  intro U
  induction U using hS.induction with
  | _ U ih =>
  intro X' hX'
  by_cases hT : U.1 = ⊤
  · have hU := isZero_of_restriction hT (isZero_restriction_adicι_iff.2 fun n ↦ (hX' n).1)
    exact homBijectiveBelow_of_isZero ((WebsterWilliamson.isZero_iff_homology _).2 fun n ↦
      (isZero_homology_mapDerivedPlus_iff _ n).1 ((WebsterWilliamson.isZero_iff_homology _).1 hU n))
  obtain ⟨V, d, hV, hX, hY⟩ := h U hT
  obtain ⟨W, hW, hW'⟩ := OpenPart.exists_union {U, V}
  let adj := Adjunction.ofIsRightAdjoint (Adic.restriction F E V)
  let adj' := Adjunction.ofIsLeftAdjoint (Adic.restriction F E V)
  have hloc := isLocalisation_extension adj adj'
  obtain ⟨_, _⟩ := exact_comp_extension adj adj'
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  obtain ⟨δ, hδ⟩ := hloc.1 X'
  refine homBijectiveBelow_of_triangle hδ (homBijectiveBelow_adicι_of_degrees (U := U) (V := V)
    (fun n ↦ isZero_homology_extension adj adj' (hX' n).1) (hloc.2.2 X') (d := d) ?_ hY)
    (ih W (lt_of_le_not_ge (hW U (.inl rfl)) fun h ↦ hV ((hW V (.inr rfl)).trans h)) _ fun n ↦ ?_)
  · rw [← Plus.isLE_ι_obj_iff, isLE_iff]
    intro n hn
    obtain ⟨h₀, p, hp⟩ := hX' n
    let i := ((Adic.closedImage F E U).leftAdjoint.mapDerivedPlusHomologyIso n).app X
    exact ((Adic.restriction F E V).leftAdjoint.map_isZero (isZero_restriction_of_epi p h₀
      ((hX n hn).of_iso ((Adic.closedImage F E U ⋙ Adic.restriction F E V).mapIso i.symm)))).of_iso
        ((homologyRightDerivedIso _ n).app _)
  · obtain ⟨h₀, p, hp⟩ := hX' n
    let i := (homologyRightDerivedIso (cokernel adj.counit) n).app X'
    let q := (cokernel.π adj.counit).app ((Plus.homologyFunctor _ n).obj X')
    have hq : Epi q := epi_of_isColimit_cofork (isColimitCokernelApp adj.counit _)
    have hi : Epi i.inv := inferInstance
    refine ⟨isZero_restriction_adicι_iff.1 (isZero_restriction_of_union hW' ?_) n,
      p ≫ q ≫ i.inv, epi_comp' hp (epi_comp' hq hi)⟩
    rintro T (rfl | rfl)
    · exact isZero_restriction_adicι_iff.2 fun n ↦ isZero_homology_closed adj adj' (hX' n).1
    · exact isZero_restriction_adicι_iff.2 ((isZero_extension_iff adj adj' _).1 (hloc.2.1 X'))

/-- The cohomology of the restriction of a complex to a closed substack, for sheaves on the charts
and for the complex of Weil systems. -/
theorem isZero_closedPart_of_closedCohomology {R : Type} [CommRing R] {U V : OpenPart S} {b : Bool}
    {j : ℤ} {K : Plus (Charts.WeilSheaf S F R)} {M : Plus (WeilSystem S F R)}
    (e : (toSystem S F R).mapDerivedPlus.obj K ≅ M)
    (h : IsZero ((closedCohomology F R U V b j).obj K)) :
    IsZero ((Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U ⋙
      Weil.restriction F V R).obj M) := by
  obtain ⟨i⟩ := nonempty_homology_closedPart_toSystem_iso F R U V b j
  exact ((toSystem _ F R).map_isZero (((openSheaves F R V).map_isZero h).of_iso
    (((openRestriction F R V).mapDerivedPlusHomologyIso j).app _))).of_iso
      (Functor.mapIso _ e.symm ≪≫ i.symm.app K)

/-- **Maps between `ℓ`-adic complexes, on charts.** Let `K` and `K'` be complexes of sheaves on the
charts that give the same complexes of Weil systems as the `ℓ`-adic complexes `L` and `L'`. On an
open part of every closed substack, let the restriction of `K` lie in degrees at most `d`, and the
sections of `K'` with support in degrees at least `d`. Then the maps of degree at most zero from `L`
to `L'` are those of complexes of Weil systems. -/
theorem bijective_map_adicι (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {K K' : Plus (Charts.WeilSheaf S F (IntegerRing E))} {L L' : Plus (Adic.ModuleSystem S F E)}
    (e : (toSystem S F _).mapDerivedPlus.obj K ≅ (adicι S F E).mapDerivedPlus.obj L)
    (e' : (toSystem S F _).mapDerivedPlus.obj K' ≅ (adicι S F E).mapDerivedPlus.obj L')
    (h : ∀ U : OpenPart S, U.1 ≠ ⊤ → ∃ (V : OpenPart S) (d : ℤ), ¬ V.1 ≤ U.1 ∧
      (∀ j > d, IsZero ((closedCohomology F _ U V false j).obj K)) ∧
      ∀ j < d, IsZero ((closedCohomology F _ U V true j).obj K')) {n : ℤ} (hn : n ≤ 0) :
    Function.Bijective ((adicι S F E).mapDerivedPlus.map : (L ⟶ L'⟦n⟧) → _) := by
  have h₀ {V : OpenPart S} {M : Adic.ModuleSystem (Weil.openSubstack V) F E}
      (hM : IsZero ((adicι _ F E).obj M)) : IsZero M :=
    (IsZero.iff_id_eq_zero _).2 ((adicι _ F E).map_injective (hM.eq_of_src _ _))
  have h₁ := homBijectiveBelow_adicι hS (X := L) (Y := L') (fun U hU ↦ by
    obtain ⟨V, d, hV, hK, hK'⟩ := h U hU
    exact ⟨V, d, hV, fun j hj ↦ h₀ ((isZero_closedPart_of_closedCohomology e (hK j hj)).of_iso
        ((nonempty_homology_closedRestriction_iso F E U V j).some.app L)),
      fun j hj ↦ h₀ ((isZero_closedPart_of_closedCohomology e' (hK' j hj)).of_iso
        ((nonempty_homology_closedSupport_iso F E U V j).some.app L'))⟩) (-n)
  exact map_bijective_of_iso _ ((shiftFunctorCompIsoId _ (-n) n (by lia)).app L) (Iso.refl _)
    (map_bijective_shift _ ⟨h₁.1 (by lia), h₁.2 (by lia)⟩ n)

end FurtherNotions.WebsterWilliamson

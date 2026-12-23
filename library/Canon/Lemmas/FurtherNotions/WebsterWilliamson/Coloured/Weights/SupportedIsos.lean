import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenVanishing
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.DerivedBasis
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SupportedMaps

/-!
# Maps that are isomorphisms on the sections with support

Let a map of complexes be bijective on the maps from the shifts of the sheaves with support in a
closed substack and in an open part `V`. Then on `V` it is an isomorphism on the sections with
support in the closed substack.

## Main results

* `StatementNotions.WebsterWilliamson.IsLocalisation.bijective_comp_app`,
  `StatementNotions.WebsterWilliamson.IsLocalisation.bijective_app_comp`: the maps from and to objects
  that the functors of a localisation kill.
* `StatementNotions.WebsterWilliamson.IsLocalisation.bijective_comp_of_isIso`,
  `StatementNotions.WebsterWilliamson.IsLocalisation.bijective_comp_of_isIso'`: these maps along a map
  that the other functor inverts.
* `FurtherNotions.WebsterWilliamson.isIso_openRestriction_closedPart_map`
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

namespace StatementNotions.WebsterWilliamson.IsLocalisation

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A C : D ⥤ D} {τ : A ⟶ 𝟭 D}
  {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)

include h

/-- The maps from an object that the second functor of a localisation kills. -/
theorem bijective_comp_app [A.CommShift ℤ] [A.IsTriangulated] {X : D} (hX : IsZero (C.obj X))
    (K : D) : Function.Bijective fun f : X ⟶ A.obj K ↦ f ≫ τ.app K := by
  obtain ⟨δ, hδ⟩ := h.1 X
  have : IsIso (τ.app X) := (Triangle.isZero₃_iff_isIso₁ _ hδ).1 hX
  have := h.isIso_map_left K
  refine ⟨fun f g hfg ↦ (cancel_epi (τ.app X)).1 (h.lift_unique (τ.app K) ?_), fun f ↦ ?_⟩
  · simpa only [Category.assoc] using congrArg (τ.app X ≫ ·) hfg
  · obtain ⟨b, hb⟩ := h.exists_lift (τ.app K) (τ.app X ≫ f)
    exact ⟨inv (τ.app X) ≫ b, by simp only [Category.assoc, hb, IsIso.inv_hom_id_assoc]⟩

/-- The maps to an object that the first functor of a localisation kills. -/
theorem bijective_app_comp [C.CommShift ℤ] [C.IsTriangulated] {Z : D} (hZ : IsZero (A.obj Z))
    (Y : D) : Function.Bijective fun f : C.obj Y ⟶ Z ↦ η.app Y ≫ f := by
  obtain ⟨δ, hδ⟩ := h.1 Z
  have : IsIso (η.app Z) := (Triangle.isZero₁_iff_isIso₂ _ hδ).1 hZ
  have := h.isIso_map_right Y
  refine ⟨fun f g hfg ↦ (cancel_mono (η.app Z)).1 (h.desc_unique (η.app Y) ?_), fun f ↦ ?_⟩
  · simpa only [Category.assoc] using congrArg (· ≫ η.app Z) hfg
  · obtain ⟨b, hb⟩ := h.exists_desc (η.app Y) (f ≫ η.app Z)
    exact ⟨b ≫ inv (η.app Z), by simp only [← Category.assoc, hb]; simp⟩

/-- The maps from an object that the second functor of a localisation kills do not change along a
map that the first functor inverts. -/
theorem bijective_comp_of_isIso [A.CommShift ℤ] [A.IsTriangulated] {X K L : D}
    (hX : IsZero (C.obj X)) {ν : K ⟶ L} (hν : IsIso (A.map ν)) :
    Function.Bijective fun f : X ⟶ K ↦ f ≫ ν := by
  refine (Function.Bijective.of_comp_iff _ (h.bijective_comp_app hX K)).1
    ((congrArg Function.Bijective (funext fun f ↦ ?_)).mpr
      ((h.bijective_comp_app hX L).comp (asIso (A.map ν)).homToEquiv.bijective))
  exact (Category.assoc ..).trans ((congrArg (f ≫ ·) (τ.naturality ν).symm).trans
    (Category.assoc ..).symm)

/-- The maps to an object that the first functor of a localisation kills do not change along a map
that the second functor inverts. -/
theorem bijective_comp_of_isIso' [C.CommShift ℤ] [C.IsTriangulated] {X Y Z : D}
    (hZ : IsZero (A.obj Z)) {s : X ⟶ Y} (hs : IsIso (C.map s)) :
    Function.Bijective fun f : Y ⟶ Z ↦ s ≫ f := by
  refine (Function.Bijective.of_comp_iff _ (h.bijective_app_comp hZ Y)).1
    ((congrArg Function.Bijective (funext fun f ↦ ?_)).mpr
      ((h.bijective_app_comp hZ X).comp (asIso (C.map s)).symm.homFromEquiv.bijective))
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ f) (η.naturality s)).trans
    (Category.assoc ..))

end StatementNotions.WebsterWilliamson.IsLocalisation

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V : OpenPart S}

section

open Charts

/-- The restriction of a complex to an open substack, extended by zero, agrees with the complex on
the smaller open substacks. -/
theorem isIso_openRestriction_counit (h : V.1 ≤ U.1) (X : Plus (WeilSheaf S F R)) :
    IsIso ((openRestriction F R V).mapDerivedPlus.map
      ((derivedMap (extensionByZeroAdjunction F R U).counit ≫
        (rightDerivedIdIso _).hom).app X)) := by
  let adj := extensionByZeroAdjunction F R U
  let adj' := restrictionAdjunction F R U
  have hU := isLocalisation_extension adj adj'
  obtain ⟨δ, hδ⟩ := hU.1 X
  exact (Triangle.isZero₃_iff_isIso₁ _ ((openRestriction F R V).mapDerivedPlus.map_distinguished _
    hδ)).1 (isZero_openRestriction_iff.2 fun n ↦ (isZero_restriction_iff_subsingleton _).2
      fun p hp ↦ (isZero_restriction_iff_subsingleton _).1
        ((isZero_extension_iff adj adj' _).1 (hU.2.1 X) n) p (h _ _ _ hp))

/-- Complexes that are isomorphic on an open substack are isomorphic on the smaller ones. -/
theorem nonempty_openRestriction_iso_of_le (h : V.1 ≤ U.1) {X Y : Plus (WeilSheaf S F R)}
    (e : (openRestriction F R U).mapDerivedPlus.obj X ≅
      (openRestriction F R U).mapDerivedPlus.obj Y) :
    Nonempty ((openRestriction F R V).mapDerivedPlus.obj X ≅
      (openRestriction F R V).mapDerivedPlus.obj Y) := by
  obtain ⟨G, -, ⟨i⟩⟩ := exists_extension_false_iso F U R
  let G' := (openRestriction F R V).mapDerivedPlus
  have e' (X) : G'.obj ((extension F R U false).obj X) ≅ G'.obj X :=
    @asIso _ _ _ _ _ (isIso_openRestriction_counit h X)
  exact ⟨(e' X).symm ≪≫ G'.mapIso (i.app X ≪≫ G.mapIso e ≪≫ i.symm.app Y) ≪≫ e' Y⟩

/-- Let a map of complexes be bijective on the maps from shifts of the sheaves with support outside
`U` and in `V`. Then on `V` it is an isomorphism on the sections with support outside `U`. -/
theorem isIso_openRestriction_closedPart_map
    {K L : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} R))} {φ : K ⟶ L}
    (hφ : ∀ X : Sheaf (etaleTopology S F) (ModuleCat.{0} R), IsZero ((restriction F R U).obj X) →
      IsZero ((cokernel (extensionByZeroAdjunction F R V).counit).obj X) → ∀ n : ℤ,
        Function.Bijective fun f : ((Plus.singleFunctor _ 0).obj X)⟦n⟧ ⟶ K ↦ f ≫ φ) :
    IsIso ((openRestriction F R V).mapDerivedPlus.map ((closedPart F R U true).map φ)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R V false
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V false
  let adj := extensionByZeroAdjunction F R V
  let adj' := Charts.restrictionAdjunction F R V
  have hU := isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  have hV := isLocalisation_extension adj adj'
  have := (extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
  have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  obtain ⟨C, p, δ, hT⟩ := distinguished_cocone_triangle φ
  let T := closedPart F R U true ⋙ extension F R V false
  let P : ObjectProperty (WeilSheaf S F R) := fun X ↦ IsZero ((restriction F R U).obj X) ∧
    IsZero ((cokernel adj.counit).obj X)
  have : P.IsClosedUnderSubobjects := ⟨fun f _ h ↦ ⟨h.1.of_mono ((restriction F R U).map f),
    h.2.of_mono ((cokernel adj.counit).map f)⟩⟩
  have hC₁ : IsZero ((extension F R U true).obj (T.obj C)) := (isZero_extension_true_iff _).2
    fun n ↦ isZero_homology_extension adj adj' ((isZero_extension_true_iff _).1 (hU.2.2 C) n)
  have hC : IsZero (T.obj C) := by
    refine isZero_of_homology P (fun n ↦ ⟨(isZero_extension_true_iff _).1 hC₁ n,
      (isZero_rightDerived_iff (cokernel adj.counit) _).1 (hV.2.2 _) n⟩) fun X hX n g ↦ ?_
    have h₁ : IsZero ((extension F R U true).obj (((Plus.singleFunctor _ 0).obj X)⟦n⟧)) :=
      ((shiftFunctor _ n).map_isZero (isZero_extension_true_single hX.1)).of_iso
        (((extension F R U true).commShiftIso n).app _)
    have h₂ : IsZero ((closedPart F R V false).obj (((Plus.singleFunctor _ 0).obj X)⟦n⟧)) :=
      ((shiftFunctor _ n).map_isZero (((Plus.singleFunctor _ 0).map_isZero hX.2).of_iso
        ((rightDerivedSingleIso (cokernel adj.counit)).app X))).of_iso
          (((closedPart F R V false).commShiftIso n).app _)
    refine (hV.bijective_comp_app (A := extension F R V false) h₂ _).1
      ((hU.bijective_comp_app (A := closedPart F R U true) h₁ C).1 ?_)
    exact (eq_zero_of_bijective_comp hT (hφ X hX.1 hX.2) _).trans
      ((congrArg (· ≫ _) zero_comp).trans zero_comp).symm
  have : IsIso ((extension F R V false).map ((closedPart F R U true).map φ)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (T.map_distinguished _ hT)).1 hC
  let G := (openRestriction F R V).mapDerivedPlus
  let s : extension F R V false ⟶ 𝟭 _ := derivedMap adj.counit ≫ (rightDerivedIdIso _).hom
  have hs (X) : IsIso (G.map (s.app X)) := isIso_openRestriction_counit le_rfl X
  have h : IsIso (G.map ((extension F R V false).map ((closedPart F R U true).map φ) ≫
      s.app ((closedPart F R U true).obj L))) := by
    rw [G.map_comp]
    infer_instance
  rw [s.naturality, G.map_comp] at h
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (G.map (s.app ((closedPart F R U true).obj K))) _ _ h

end

end FurtherNotions.WebsterWilliamson

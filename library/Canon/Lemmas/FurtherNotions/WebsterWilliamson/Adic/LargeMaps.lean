import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenVanishing

/-!
# Induction over the open substacks for maps of complexes

A map of complexes of Weil sheaves that vanishes on an open substack factors through the sections
with support outside. So a map is zero if all such factorisations vanish on larger open substacks.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_largeSupport_factor`: the factorisation.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_forall_largeSupport`: the induction.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A map that a functor kills factors through the first functor of a localisation, if it determines
the second one. -/
theorem exists_factor_of_isLocalisation {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A C G : D ⥤ D}
    [C.PreservesZeroMorphisms] {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η) (e : G ⋙ C ≅ C)
    {X Y : D} {f : X ⟶ Y} (hf : G.map f = 0) : ∃ g, f = g ≫ τ.app Y := by
  obtain ⟨δ, hδ⟩ := h.1 Y
  have h₁ : C.map f = 0 := by
    rw [← cancel_epi (e.hom.app X), ← e.hom.naturality f, Functor.comp_map, hf, C.map_zero,
      zero_comp, comp_zero]
  exact Triangle.coyoneda_exact₂ _ hδ f
    ((η.naturality f).trans ((congrArg (_ ≫ ·) h₁).trans comp_zero))

/-- A composition of three functors kills a direct summand of an object that comes from another
category, if the corresponding functors kill the object. -/
theorem isZero_of_retract_comp_comp {C D C' D' : Type*} [Category* C] [Category* D] [Category* C']
    [Category* D'] [HasZeroMorphisms D'] {T : C ⥤ D} {T' : C' ⥤ D'} {G₁ G₂ : D ⥤ D} {G₃ : D ⥤ D'}
    {H₁ H₂ : C ⥤ C} {H₃ : C ⥤ C'} {X : D} {K : C} (r : Retract X (T.obj K)) (e₁ : T ⋙ G₁ ≅ H₁ ⋙ T)
    (e₂ : T ⋙ G₂ ≅ H₂ ⋙ T) (e₃ : T ⋙ G₃ ≅ H₃ ⋙ T')
    (h : IsZero (T'.obj (H₃.obj (H₂.obj (H₁.obj K))))) : IsZero (G₃.obj (G₂.obj (G₁.obj X))) :=
  .of_mono (((r.map G₁).map G₂).map G₃).i
    (h.of_iso (G₃.mapIso (G₂.mapIso (e₁.app K) ≪≫ e₂.app _) ≪≫ e₃.app _))

/-- A functor kills a direct summand of an object that comes from another category, if the
corresponding functor kills the object. -/
theorem isZero_of_retract_comp₁ {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] {T : C ⥤ D} [T.PreservesZeroMorphisms] {G : D ⥤ D} {H : C ⥤ C} {X : D}
    {K : C}
    (r : Retract X (T.obj K)) (e : T ⋙ G ≅ H ⋙ T) (h : IsZero (H.obj K)) : IsZero (G.obj X) :=
  .of_mono (r.map G).i ((T.map_isZero h).of_iso (e.app K))

/-- Let the maps that the functor `G i` kills factor through `A i`. A map is zero, if each of its
factorisations vanishes or gives a smaller index `l`, so that `G l` kills the map. -/
theorem eq_zero_of_wellFounded {D ι : Type*} [Category* D] [Preadditive D] {r : ι → ι → Prop}
    (hr : WellFounded r) {A G : ι → D ⥤ D} [∀ i, (G i).PreservesZeroMorphisms] {τ : ∀ i, A i ⟶ 𝟭 D}
    (hτ : ∀ i (X Y : D) (f : X ⟶ Y), (G i).map f = 0 → ∃ g, f = g ≫ (τ i).app Y) {X Y : D}
    (hX : ∃ i, IsZero ((G i).obj X)) (h : ∀ i (g : X ⟶ (A i).obj Y), g = 0 ∨ ∃ j l, r l i ∧
      IsZero ((G l).obj ((A j).obj ((A i).obj Y))) ∧ (G j).map g = 0) (f : X ⟶ Y) : f = 0 := by
  obtain ⟨i, hi, hi'⟩ := hr.has_min {i | (G i).map f = 0} (hX.imp fun i hi ↦ hi.eq_of_src _ _)
  obtain ⟨g, rfl⟩ := hτ i _ _ f hi
  obtain rfl | ⟨j, l, hl, h₀, hg⟩ := h i g
  · exact zero_comp
  obtain ⟨g', rfl⟩ := hτ j _ _ g hg
  refine absurd hl (hi' l ?_)
  change (G l).map _ = 0
  rw [Functor.map_comp, Functor.map_comp, h₀.eq_of_tgt ((G l).map g') 0, zero_comp, zero_comp]

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- A map that vanishes on an open substack factors through the sections with support outside. -/
theorem exists_largeSupport_factor (U : OpenPart S) : ∃ τ : largeSupport (F := F) E U ⟶ 𝟭 _,
    ∀ {X Y : LargeComplex S F E} (f : X ⟶ Y), (largeOpen E U).map f = 0 →
      ∃ g, f = g ≫ τ.app Y := by
  let L := Weil.restriction F U (IntegerRing E)
  let adj : L.leftAdjoint ⊣ L := .ofIsRightAdjoint L
  let adj' : L ⊣ L.rightAdjoint := .ofIsLeftAdjoint L
  have : (L ⋙ L.rightAdjoint).Linear (IntegerRing E) := linear_of_adjunction (adj'.comp adj)
  let J := (L ⋙ L.rightAdjoint).rightDerivedFunctorPlus
  let _ : J.CommShift ℤ := (L ⋙ L.rightAdjoint).rightDerivedPlusCommShift
  have : J.IsTriangulated := Functor.isTriangulated_rightDerivedFunctorPlus _
  let J' := ScalarExtension.mapKaroubi (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) J
  obtain ⟨τ, η, h⟩ := ScalarExtension.exists_isLocalisation (A' := largeSupport E U) (C' := J')
    (isLocalisation_directImage adj adj') (ScalarExtension.ofKaroubiIso _ _)
      (ScalarExtension.ofKaroubiIso _ _)
  refine ⟨τ, fun {X Y} f hf ↦ ?_⟩
  obtain ⟨-, ⟨e⟩, -⟩ := nonempty_openExtension_comp_iso adj adj'
  let e' : largeOpen E U ⋙ J' ≅ J' := ScalarExtension.karoubiNatIso <|
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ScalarExtension.ofKaroubiIso _ _) J' ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (ScalarExtension.ofKaroubiIso _ J) ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫
            (ScalarExtension.ofKaroubiIso _ J).symm
  exact exists_factor_of_isLocalisation h e' hf

variable {E}

/-- The extension by zero of a complex that vanishes on an open substack. -/
theorem isZero_extendedPart {R : Type} [CommRing R] {U : OpenPart S} {K : Plus (WeilSystem S F R)}
    (h : IsZero ((Weil.restriction F U R).mapDerivedPlus.obj K)) :
    IsZero ((extendedPart F R U).rightDerivedFunctorPlus.obj K) :=
  ((Weil.restriction F U R).leftAdjoint.mapDerivedPlus.map_isZero h).of_iso
    ((nonempty_extension_false_iso F R U).some.symm.app K)

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The sections with support outside `U` and `V` vanish on the union of `U` and `V`. -/
theorem isZero_largeOpen_largeSupport {U V W : OpenPart S}
    (hW : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ W.1 L → x ∈ U.1 L ∨ x ∈ V.1 L)
    (X : LargeComplex S F E) :
    IsZero ((largeOpen E W).obj ((largeSupport E V).obj ((largeSupport E U).obj X))) := by
  obtain ⟨K, ⟨r⟩⟩ := ScalarExtension.exists_retract X
  refine isZero_of_retract_comp_comp r (ScalarExtension.ofKaroubiIso _ _)
    (ScalarExtension.ofKaroubiIso _ _) (ScalarExtension.ofKaroubiIso _ _)
      (Functor.map_isZero _ (isZero_extendedPart ?_))
  refine isZero_restriction_of_union (T := {U, V}) (fun L _ _ x hx ↦ ?_) fun Z hZ ↦ ?_
  · exact (hW L x hx).elim (⟨U, .inl rfl, ·⟩) (⟨V, .inr rfl, ·⟩)
  · obtain rfl | rfl := hZ
    · exact isZero_restriction_support (isZero_restriction_support_self _ K)
    · exact isZero_restriction_support_self _ _

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- **Induction over the open substacks**: a map is zero, if all its factorisations through sections
with support in a nonempty closed substack vanish on an open part that meets this substack. -/
theorem eq_zero_of_forall_largeSupport (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {X Y : LargeComplex S F E} (h : ∀ U : OpenPart S, U.1 ≠ ⊤ → ∀ g : X ⟶ (largeSupport E U).obj Y,
      ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ (largeOpen E V).map g = 0) (f : X ⟶ Y) : f = 0 := by
  choose τ hτ using fun U : OpenPart S ↦ exists_largeSupport_factor (F := F) E U
  obtain ⟨O, -, hO⟩ := OpenPart.exists_union (∅ : Set (OpenPart S))
  obtain ⟨K, ⟨r⟩⟩ := ScalarExtension.exists_retract X
  refine eq_zero_of_wellFounded hS (G := largeOpen E) (fun U _ _ f ↦ hτ U f) ⟨O,
    isZero_of_retract_comp₁ r (ScalarExtension.ofKaroubiIso _ _) (isZero_extendedPart
      (isZero_restriction_of_union hO fun U hU ↦ hU.elim))⟩ (fun U g ↦ ?_) f
  by_cases hT : U.1 = ⊤
  · obtain ⟨K, ⟨r⟩⟩ := ScalarExtension.exists_retract Y
    have hY : IsZero ((largeSupport E U).obj Y) := isZero_of_retract_comp₁ r
      (ScalarExtension.ofKaroubiIso _ _) (isZero_of_restriction hT
        (isZero_restriction_support_self _ K))
    exact .inl (hY.eq_of_tgt g 0)
  obtain ⟨V, hV, hg⟩ := h U hT g
  obtain ⟨W, hW, hW'⟩ := OpenPart.exists_union {U, V}
  refine .inr ⟨V, W, lt_of_le_not_ge (hW U (.inl rfl)) fun h ↦ hV ((hW V (.inr rfl)).trans h),
    isZero_largeOpen_largeSupport (fun L _ _ x hx ↦ ?_) Y, hg⟩
  obtain ⟨Z, hZ | hZ, hx'⟩ := hW' L x hx
  · exact .inl (hZ ▸ hx')
  · exact .inr ((show Z = V from hZ) ▸ hx')

end FurtherNotions.WebsterWilliamson

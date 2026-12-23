import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeTransport

/-!
# Functors and cones of natural maps

Let two functors to complexes be compared along an additive functor `P`, and two natural maps
between endofunctors as well. Then the cones of the values of these natural maps are compared along
`P`, by maps that are isomorphisms where the given comparisons are.
-/

open CategoryTheory Limits CochainComplex.mappingCone
open StatementNotions.WebsterWilliamson WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The map between mapping cones that two isomorphisms induce is an isomorphism. -/
theorem isIso_mappingCone_map {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {K L K' L' : CochainComplex C ℤ} {f : K ⟶ L} {f' : K' ⟶ L'} {a : K ⟶ K'} {b : L ⟶ L'}
    (h : f ≫ b = a ≫ f') [IsIso a] [IsIso b] : IsIso (map f f' a b h) := by
  have h' : f' ≫ inv b = inv a ≫ f := by
    rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]
  refine ⟨map f' f (inv a) (inv b) h', ?_, ?_⟩
  · rw [← map_comp]
    simp only [IsIso.hom_inv_id]
    exact map_id f
  · rw [← map_comp]
    simp only [IsIso.inv_hom_id]
    exact map_id f'

variable {D D' : Type*} [Category* D] [Category* D'] [Preadditive D] [Preadditive D'] {P : D ⥤ D'}
  [P.Additive] {V : D ⥤ CochainComplex D ℤ} {W : D' ⥤ CochainComplex D' ℤ}

variable (P) in
/-- Complexes with one term are compared along every additive functor. -/
theorem exists_single_comparison [HasZeroObject D] [HasZeroObject D'] :
    ∃ l : P ⋙ HomologicalComplex.single D' (ComplexShape.up ℤ) 0 ⟶
        HomologicalComplex.single D (ComplexShape.up ℤ) 0 ⋙ P.mapHomologicalComplex _,
      ∀ E, IsIso (l.app E) :=
  ⟨(HomologicalComplex.singleMapHomologicalComplex P _ 0).inv, fun _ ↦ inferInstance⟩

variable (l : P ⋙ W ⟶ V ⋙ P.mapHomologicalComplex _)

include l in
/-- A comparison of functors to complexes gives one of their shifts. -/
theorem exists_shift_comparison (n : ℤ) :
    ∃ m : P ⋙ W ⋙ shiftFunctor _ n ⟶ (V ⋙ shiftFunctor _ n) ⋙ P.mapHomologicalComplex _,
      ∀ E, IsIso (l.app E) → IsIso (m.app E) :=
  ⟨Functor.whiskerRight l (shiftFunctor _ n) ≫ Functor.whiskerLeft V
    ((P.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv, fun E _ ↦
      IsIso.comp_isIso' (Functor.map_isIso (shiftFunctor _ n) (l.app E)) inferInstance⟩

variable [HasBinaryBiproducts D] [HasBinaryBiproducts D'] {A B : D ⥤ D} (γ : A ⟶ B)
  {A' B' : D' ⥤ D'} (γ' : A' ⟶ B')

/-- Maps that compare two functors to complexes along a functor `P` give maps that compare the cones
of maps of functors. -/
theorem exists_coneFunctor_comparison (α : P ⋙ A' ⟶ A ⋙ P) (β : P ⋙ B' ⟶ B ⋙ P)
    (h : ∀ E, γ'.app (P.obj E) ≫ β.app E = α.app E ≫ P.map (γ.app E)) :
    ∃ m : P ⋙ coneFunctor (Functor.whiskerRight γ' W) ⟶
        coneFunctor (Functor.whiskerRight γ V) ⋙ P.mapHomologicalComplex _,
      ∀ E, IsIso (α.app E) → IsIso (β.app E) → IsIso (l.app (A.obj E)) → IsIso (l.app (B.obj E)) →
        IsIso (m.app E) := by
  let a : P ⋙ A' ⋙ W ⟶ (A ⋙ V) ⋙ P.mapHomologicalComplex _ :=
    Functor.whiskerRight α W ≫ Functor.whiskerLeft A l
  let b : P ⋙ B' ⋙ W ⟶ (B ⋙ V) ⋙ P.mapHomologicalComplex _ :=
    Functor.whiskerRight β W ≫ Functor.whiskerLeft B l
  have hab (E : D) : W.map (γ'.app (P.obj E)) ≫ b.app E =
      a.app E ≫ (P.mapHomologicalComplex _).map (V.map (γ.app E)) := by
    have h₁ := congrArg W.map (h E)
    have h₂ := l.naturality (γ.app E)
    simp only [Functor.map_comp] at h₁
    dsimp [a, b] at h₁ h₂ ⊢
    rw [Category.assoc, ← h₂, reassoc_of% h₁]
  refine ⟨coneFunctorMap (φ := Functor.whiskerLeft P (Functor.whiskerRight γ' W))
    (φ' := Functor.whiskerRight (Functor.whiskerRight γ V) (P.mapHomologicalComplex _)) a b hab ≫
      (coneMapIso P _).inv, fun E hα hβ hA hB ↦ ?_⟩
  have ha : IsIso (a.app E) := IsIso.comp_isIso' (Functor.map_isIso W _) hA
  have hb : IsIso (b.app E) := IsIso.comp_isIso' (Functor.map_isIso W _) hB
  exact IsIso.comp_isIso' (isIso_mappingCone_map (hab E)) inferInstance

/-- The comparison of cones if the second functors are the identity. -/
theorem exists_coneFunctor_comparison_toId (ε : B ≅ 𝟭 D) (ε' : B' ≅ 𝟭 D') (α : P ⋙ A' ⟶ A ⋙ P)
    (h : ∀ E, α.app E ≫ P.map ((γ ≫ ε.hom).app E) = (γ' ≫ ε'.hom).app (P.obj E)) :
    ∃ m : P ⋙ coneFunctor (Functor.whiskerRight γ' W) ⟶
        coneFunctor (Functor.whiskerRight γ V) ⋙ P.mapHomologicalComplex _,
      ∀ E, IsIso (α.app E) → IsIso (l.app (A.obj E)) → IsIso (l.app E) → IsIso (m.app E) := by
  obtain ⟨m, hm⟩ := exists_coneFunctor_comparison l γ γ' α
    (Functor.whiskerLeft P ε'.hom ≫ Functor.whiskerRight ε.inv P) fun E ↦ by
      have h₁ := h E
      dsimp at h₁ ⊢
      rw [← reassoc_of% h₁, ← P.map_comp, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  exact ⟨m, fun E hα hA hE ↦ hm E hα inferInstance hA
    ((NatTrans.isIso_app_iff_of_iso l (ε.app E)).2 hE)⟩

/-- The comparison of cones if the first functors are the identity. -/
theorem exists_coneFunctor_comparison_fromId (ε : A ≅ 𝟭 D) (ε' : A' ≅ 𝟭 D') (β : P ⋙ B' ⟶ B ⋙ P)
    (h : ∀ E, (ε'.inv ≫ γ').app (P.obj E) ≫ β.app E = P.map ((ε.inv ≫ γ).app E)) :
    ∃ m : P ⋙ coneFunctor (Functor.whiskerRight γ' W) ⟶
        coneFunctor (Functor.whiskerRight γ V) ⋙ P.mapHomologicalComplex _,
      ∀ E, IsIso (β.app E) → IsIso (l.app E) → IsIso (l.app (B.obj E)) → IsIso (m.app E) := by
  obtain ⟨m, hm⟩ := exists_coneFunctor_comparison l γ γ'
    (Functor.whiskerLeft P ε'.hom ≫ Functor.whiskerRight ε.inv P) β fun E ↦ by
      have h₁ := h E
      dsimp at h₁ ⊢
      rw [Category.assoc, ← P.map_comp, ← h₁, Category.assoc, Iso.hom_inv_id_app_assoc]
  exact ⟨m, fun E hβ hE hB ↦ hm E inferInstance hβ
    ((NatTrans.isIso_app_iff_of_iso l (ε.app E)).2 hE) hB⟩

end FurtherNotions.WebsterWilliamson

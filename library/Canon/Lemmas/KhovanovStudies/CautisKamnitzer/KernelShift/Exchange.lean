/-
Exchanges of shifts with functors of derived categories.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint
import Canon.Lemmas.Algebra.Homology.IteratedTotal
import Canon.Lemmas.Algebra.Homology.TotalisationDerived

/-!
# Exchanges of shifts with derived functors

Exchanges of exact functors with a functor of complexes commute with shifts on derived categories
when they do on complexes.  The statement for derived totalisations is about functors of arbitrary
abelian categories, so that at a given totalisation it applies without comparing functors of
complexes.

## Main results

* `KhovanovStudies.KernelShift.commShift_derivedTwistedTotalisation`
* `KhovanovStudies.KernelShift.exchange_comp`
-/

open CategoryTheory ComplexShape Limits

noncomputable section

namespace KhovanovStudies.KernelShift

universe w₁ w₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

section Functors

open Functor

/-- An isomorphism that commutes with shifts exchanges them. -/
theorem exchange_of_commShift {D E : Type*} [Category* D] [Category* E] [HasShift D ℤ]
    [HasShift E ℤ] {Φ : D ⥤ E} [Φ.CommShift ℤ] {T : D ⥤ D} [T.CommShift ℤ] {T' : E ⥤ E}
    [T'.CommShift ℤ] (q : T ⋙ Φ ≅ Φ ⋙ T') [NatTrans.CommShift q.hom ℤ] (y : ℤ) (Z : D) :
    q.hom.app (Z⟦y⟧) ≫ T'.map ((Φ.commShiftIso y).hom.app Z) ≫
        (T'.commShiftIso y).hom.app (Φ.obj Z) =
      Φ.map ((T.commShiftIso y).hom.app Z) ≫ (Φ.commShiftIso y).hom.app (T.obj Z) ≫
        (q.hom.app Z)⟦y⟧' := by
  have h := NatTrans.shift_app_comm q.hom y Z
  simp [commShiftIso_comp_hom_app] at h
  exact h.symm

/-- The shift isomorphisms of a functor for two numbers exchange. -/
theorem commShiftIso_exchange {D E : Type*} [Category* D] [Category* E] [HasShift D ℤ]
    [HasShift E ℤ] (Φ : D ⥤ E) [Φ.CommShift ℤ] (s y : ℤ) (Z : D) :
    (Φ.commShiftIso s).hom.app (Z⟦y⟧) ≫ ((Φ.commShiftIso y).hom.app Z)⟦s⟧' ≫
        (shiftFunctorComm E y s).hom.app (Φ.obj Z) =
      Φ.map ((shiftFunctorComm D y s).hom.app Z) ≫ (Φ.commShiftIso y).hom.app (Z⟦s⟧) ≫
        ((Φ.commShiftIso s).hom.app Z)⟦y⟧' := by
  simp [map_shiftFunctorComm_hom_app, ← Functor.map_comp]

/-- Exchanges of a bifunctor followed by a functor commute when both pairs do. -/
theorem exchange_comp {A B D E : Type*} [Category* A] [Category* B] [Category* D] [Category* E]
    (G : A ⥤ B ⥤ D) (Φ : D ⥤ E) {S₁ : A ⥤ A} {S₂ : B ⥤ B} {T₁ T₂ : D ⥤ D} {T₁' T₂' : E ⥤ E}
    (t : S₁ ⋙ G ⟶ G ⋙ (whiskeringRight _ _ _).obj T₁)
    (r : G ⋙ (whiskeringLeft _ _ _).obj S₂ ⟶ G ⋙ (whiskeringRight _ _ _).obj T₂)
    (c : T₂ ⋙ T₁ ⟶ T₁ ⋙ T₂) (q₁ : T₁ ⋙ Φ ⟶ Φ ⋙ T₁') (q₂ : T₂ ⋙ Φ ⟶ Φ ⋙ T₂')
    (c' : T₂' ⋙ T₁' ⟶ T₁' ⋙ T₂') (X : A) (K : B)
    (hG : (t.app X).app (S₂.obj K) ≫ T₁.map ((r.app X).app K) ≫ c.app ((G.obj X).obj K) =
      (r.app (S₁.obj X)).app K ≫ T₂.map ((t.app X).app K))
    (hΦ : ∀ Z, q₁.app (T₂.obj Z) ≫ T₁'.map (q₂.app Z) ≫ c'.app (Φ.obj Z) =
      Φ.map (c.app Z) ≫ q₂.app (T₁.obj Z) ≫ T₂'.map (q₁.app Z)) :
    (Φ.map ((t.app X).app (S₂.obj K)) ≫ q₁.app ((G.obj X).obj (S₂.obj K))) ≫
        T₁'.map (Φ.map ((r.app X).app K) ≫ q₂.app ((G.obj X).obj K)) ≫
          c'.app (Φ.obj ((G.obj X).obj K)) =
      (Φ.map ((r.app (S₁.obj X)).app K) ≫ q₂.app ((G.obj (S₁.obj X)).obj K)) ≫
        T₂'.map (Φ.map ((t.app X).app K) ≫ q₁.app ((G.obj X).obj K)) := by
  have h₁ := q₁.naturality ((r.app X).app K)
  have h₂ := q₂.naturality ((t.app X).app K)
  have hf := hΦ ((G.obj X).obj K)
  dsimp at h₁ h₂ hG hf ⊢
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, hf, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, Category.assoc, hG,
    Φ.map_comp, Category.assoc, reassoc_of% h₂]

end Functors

section Complexes

open CochainComplex

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (H : C ⥤ D) [H.Additive]
  [Limits.PreservesFiniteLimits H] [Limits.PreservesFiniteColimits H]

/-- Descended termwise functors are the derived ones compatibly with shifts. -/
instance commShift_descendMapIso : NatTrans.CommShift (descendMapIso H).hom ℤ := by
  apply commShift_of_whiskerLeft_Q
  rw [show Functor.whiskerLeft DerivedCategory.Q (descendMapIso H).hom =
    (descendFactors (H.mapHomologicalComplex (up ℤ))).hom ≫ H.mapDerivedCategoryFactors.inv from by
      ext K
      simp [descendMapIso, Localization.Lifting.iso, descendFactors]]
  infer_instance

/-- An exchange of a functor of complexes with exact functors applied termwise commutes with shifts
on derived categories when it does on complexes. -/
theorem commShift_descendExchange (H₁ : C ⥤ C) [H₁.Additive] [Limits.PreservesFiniteLimits H₁]
    [Limits.PreservesFiniteColimits H₁] (H₂ : D ⥤ D) [H₂.Additive]
    [Limits.PreservesFiniteLimits H₂] [Limits.PreservesFiniteColimits H₂]
    (G : CochainComplex C ℤ ⥤ CochainComplex D ℤ) [G.CommShift ℤ] [MapsQuasiIsos G]
    (e : H₁.mapHomologicalComplex (up ℤ) ⋙ G ≅ G ⋙ H₂.mapHomologicalComplex (up ℤ))
    [NatTrans.CommShift e.hom ℤ] :
    NatTrans.CommShift (Functor.isoWhiskerRight (descendMapIso H₁).symm (descend G) ≪≫
      (descendComp _ G).symm ≪≫ descendNatIso e ≪≫ descendComp G _ ≪≫
      Functor.isoWhiskerLeft _ (descendMapIso H₂)).hom ℤ := by
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

end Complexes

/-- An exchange of termwise functors with a totalisation commutes with shifts. -/
theorem commShift_twistedTotalisation {A B : Type*} [Category A] [Category B] [Preadditive A]
    [Preadditive B] [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
    (H₁ : A ⥤ A) [H₁.Additive] (H₂ : B ⥤ B) [H₂.Additive]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) H₂]
    (Γ : A ⥤ CochainComplex B ℤ) [Γ.Additive]
    (e : H₁ ⋙ Γ ≅ Γ ⋙ H₂.mapHomologicalComplex (up ℤ)) :
    NatTrans.CommShift ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso e (up ℤ)) _ ≪≫
        HomologicalComplex₂.totalisationMapIso H₂ Γ).hom ℤ := by
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- A functor of complexes that inverts quasi-isomorphisms maps them to quasi-isomorphisms. -/
theorem mapsQuasiIsos_of_isInvertedBy {A B : Type*} [Category A] [Category B] [Abelian A]
    [Abelian B] [HasDerivedCategory B] (F : CochainComplex A ℤ ⥤ CochainComplex B ℤ)
    (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (F ⋙ DerivedCategory.Q)) :
    CochainComplex.MapsQuasiIsos F :=
  ⟨fun f hf => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
    (h f ((HomologicalComplex.mem_quasiIso_iff _).2 hf))⟩

/-- The exchange of exact functors with a derived totalisation that comes from their exchange with
the functor of complexes commutes with shifts. -/
theorem commShift_derivedTwistedTotalisation {A B : Type*} [Category A] [Category B] [Abelian A]
    [Abelian B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
    [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
    (H₁ : A ⥤ A) [H₁.Additive] [PreservesFiniteLimits H₁] [PreservesFiniteColimits H₁]
    (H₂ : B ⥤ B) [H₂.Additive] [PreservesFiniteLimits H₂] [PreservesFiniteColimits H₂]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) H₂]
    (Γ : A ⥤ CochainComplex B ℤ) [Γ.Additive]
    (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      (@HomologicalComplex₂.totalisation A _ _ B _ _ _ Γ
        (Functor.preservesZeroMorphisms_of_additive Γ) ⋙ DerivedCategory.Q))
    (e : H₁ ⋙ Γ ≅ Γ ⋙ H₂.mapHomologicalComplex (up ℤ)) :
    haveI := mapsQuasiIsos_of_isInvertedBy (HomologicalComplex₂.totalisation Γ) h
    NatTrans.CommShift (Iso.hom
      (X := H₁.mapDerivedCategory ⋙ HomologicalComplex₂.derivedTotalisation Γ h)
      (Y := HomologicalComplex₂.derivedTotalisation Γ h ⋙ H₂.mapDerivedCategory)
      (Functor.isoWhiskerRight (CochainComplex.descendMapIso H₁).symm _ ≪≫
        (CochainComplex.descendComp _ (HomologicalComplex₂.totalisation Γ)).symm ≪≫
        CochainComplex.descendNatIso ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso e (up ℤ)) _ ≪≫
            HomologicalComplex₂.totalisationMapIso H₂ Γ) ≪≫
        CochainComplex.descendComp (HomologicalComplex₂.totalisation Γ) _ ≪≫
        Functor.isoWhiskerLeft _ (CochainComplex.descendMapIso H₂))) ℤ := by
  have := mapsQuasiIsos_of_isInvertedBy (HomologicalComplex₂.totalisation Γ) h
  have := commShift_twistedTotalisation H₁ H₂ Γ e
  exact commShift_descendExchange H₁ H₂ (HomologicalComplex₂.totalisation Γ) _

end KhovanovStudies.KernelShift

end

/-
The twist of the object of a transform, step by step on complexes.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalTwistShift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiComplexShift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural

/-!
# The twist of the object of a transform, on complexes

An exchange of endofunctors with a functor on complexes can correspond to one of the functor that it
induces on derived categories, and such exchanges compose.  So the twist of the object of a
transform is induced by those of its four steps on complexes.

## Main definitions and results

* `FloerLinks.ExchangesAt`, `FloerLinks.exchangeComp`
* `FloerLinks.complexTransformTwist`, `FloerLinks.exchangesAt_transform`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace FloerLinks

section Squares

variable {W W' U U' Z Z' : Type*} [Category* W] [Category* W'] [Category* U] [Category* U']
  [Category* Z] [Category* Z']
  {G : W ⥤ U} {G' : W' ⥤ U'} {H : U ⥤ Z} {H' : U' ⥤ Z'} {LW : W ⥤ W'} {LU : U ⥤ U'}
  {LZ : Z ⥤ Z'} {TW : W ⥤ W} {TW' : W' ⥤ W'} {TU : U ⥤ U} {TU' : U' ⥤ U'} {TZ : Z ⥤ Z}
  {TZ' : Z' ⥤ Z'}

/-- The exchanges of endofunctors `d` of a functor and `d'` of one that it induces correspond at
the object `z` under the comparisons. -/
def ExchangesAt (σW : LW ⋙ TW' ≅ TW ⋙ LW) (σU : LU ⋙ TU' ≅ TU ⋙ LU)
    (ψ : ∀ z, G'.obj (LW.obj z) ⟶ LU.obj (G.obj z))
    (d : ∀ z, G.obj (TW.obj z) ⟶ TU.obj (G.obj z))
    (d' : TW' ⋙ G' ⟶ G' ⋙ TU') (z : W) : Prop :=
  G'.map (σW.inv.app z) ≫ d'.app (LW.obj z) ≫ TU'.map (ψ z) ≫ σU.hom.app (G.obj z) =
    ψ (TW.obj z) ≫ LU.map (d z)

/-- Exchanges of two functors give one of the composite. -/
def exchangeComp (d : ∀ z, G.obj (TW.obj z) ⟶ TU.obj (G.obj z))
    (c : ∀ u, H.obj (TU.obj u) ⟶ TZ.obj (H.obj u)) (z : W) :
    (G ⋙ H).obj (TW.obj z) ⟶ TZ.obj ((G ⋙ H).obj z) :=
  H.map (d z) ≫ c (G.obj z)

/-- Exchanges that correspond can be composed. -/
theorem ExchangesAt.comp {σW : LW ⋙ TW' ≅ TW ⋙ LW} {σU : LU ⋙ TU' ≅ TU ⋙ LU}
    {σZ : LZ ⋙ TZ' ≅ TZ ⋙ LZ} {ψ : ∀ z, G'.obj (LW.obj z) ⟶ LU.obj (G.obj z)}
    {d : ∀ z, G.obj (TW.obj z) ⟶ TU.obj (G.obj z)} {d' : TW' ⋙ G' ⟶ G' ⋙ TU'}
    (χ : LU ⋙ H' ⟶ H ⋙ LZ) {c : ∀ u, H.obj (TU.obj u) ⟶ TZ.obj (H.obj u)} {c' : TU' ⋙ H' ⟶ H' ⋙
    TZ'} {z : W}
    (h₁ : ExchangesAt σW σU ψ d d' z)
    (h₂ : ExchangesAt σU σZ χ.app c c' (G.obj z)) :
    ExchangesAt (G := G ⋙ H) (G' := G' ⋙ H') σW σZ (fun z => H'.map (ψ z) ≫ χ.app (G.obj z))
      (exchangeComp d c)
      (Functor.whiskerRight d' H' ≫ Functor.whiskerLeft G' c') z := by
  unfold ExchangesAt exchangeComp at *
  have hc := c'.naturality (ψ z)
  have hd := χ.naturality (d z)
  dsimp at h₁ h₂ hc hd ⊢
  rw [← cancel_mono (σU.inv.app (G.obj z))] at h₁
  simp only [Category.assoc] at h₁
  erw [Iso.hom_inv_id_app] at h₁
  erw [Category.comp_id] at h₁
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hc, ← H'.map_comp_assoc, ← H'.map_comp_assoc, Category.assoc, h₁,
    H'.map_comp, H'.map_comp]
  simp only [Category.assoc]
  rw [h₂, ← reassoc_of% hd]

end Squares

section Descend

/-- Cancellation along a chain of maps. -/
private theorem cancelChain {V : Type*} [Category* V]
    {o₀ o₁ o₂ o₄ o₅ o₇ o₉ p₁ p₂ p₃ : V} {a₀ : o₀ ⟶ o₁} {x₁ : o₁ ⟶ o₀} {x₂ : o₀ ⟶ o₂}
    {x₃ : o₂ ⟶ o₀} {x₄ : o₀ ⟶ o₄} {x₅ : o₄ ⟶ o₅} {x₆ : o₅ ⟶ o₄} {x₇ : o₄ ⟶ o₇} {x₈ : o₇ ⟶ o₉}
    {x₉ : o₉ ⟶ o₇} {x₁₀ : o₇ ⟶ p₁} {x₁₁ : p₁ ⟶ p₂} {x₁₂ : p₂ ⟶ p₃} {q : V} {y₁ : p₃ ⟶ q}
    {y₂ : q ⟶ o₇} {g : p₂ ⟶ p₁} {h : p₁ ⟶ o₇} {m : o₇ ⟶ q}
    (e₀ : a₀ ≫ x₁ = 𝟙 _) (e₂ : x₂ ≫ x₃ = 𝟙 _) (e₅ : x₅ ≫ x₆ = 𝟙 _) (e₈ : x₈ ≫ x₉ = 𝟙 _)
    (e₁₀ : x₁₀ ≫ h = 𝟙 _) (e₁₁ : x₁₁ ≫ g = 𝟙 _) (e₁₂ : m ≫ y₂ = 𝟙 _)
    (hn : g ≫ h ≫ m = x₁₂ ≫ y₁) :
    a₀ ≫ x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆ ≫ x₇ ≫ x₈ ≫ x₉ ≫ x₁₀ ≫ x₁₁ ≫ x₁₂ ≫ y₁ ≫ y₂ =
      x₄ ≫ x₇ := by
  rw [← reassoc_of% hn, reassoc_of% e₀, reassoc_of% e₂, reassoc_of% e₅, reassoc_of% e₈,
    reassoc_of% e₁₁, reassoc_of% e₁₀, e₁₂, Category.comp_id]

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (T : CochainComplex C ℤ ⥤ CochainComplex D ℤ) [CochainComplex.MapsQuasiIsos T]
  (H : C ⥤ C) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (H' : D ⥤ D) [H'.Additive] [PreservesFiniteLimits H'] [PreservesFiniteColimits H']

open CochainComplex in
/-- An exchange of a functor of complexes with exact functors corresponds to the induced exchange
of derived functors. -/
theorem exchangesAt_descend
    (e : H.mapHomologicalComplex (up ℤ) ⋙ T ≅ T ⋙ H'.mapHomologicalComplex (up ℤ))
    (K : CochainComplex C ℤ) :
    ExchangesAt H.mapDerivedCategoryFactors H'.mapDerivedCategoryFactors
      (descendFactors T).hom.app e.hom.app
      (Functor.isoWhiskerRight (descendMapIso H).symm _ ≪≫ (descendComp _ T).symm ≪≫
        descendNatIso e ≪≫ descendComp T _ ≪≫
          Functor.isoWhiskerLeft _ (descendMapIso H')).hom K := by
  unfold ExchangesAt
  have hn := (descendMapIso H').hom.naturality ((descendFactors T).hom.app K)
  dsimp at hn ⊢
  simp only [descendNatIso, descendComp, descendMapIso, Localization.Lifting.iso,
    Localization.liftNatIso, Localization.liftNatTrans_app, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.assoc, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.map_comp, id_comp, comp_id] at hn ⊢
  dsimp at hn ⊢
  refine cancelChain ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn
  all_goals first
    | exact Iso.inv_hom_id_app _ _
    | (rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact CategoryTheory.Functor.map_id _ _)

end Descend

section Transform

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)
  (m : ℤ)

/-- Cancellation of the comparisons around a twist of an external product. -/
private theorem cancelExternal {V : Type*} [Category* V] {o₀ o₁ o₂ o₃ o₄ o₅ : V} {u : o₀ ⟶ o₁}
    {v : o₁ ⟶ o₀} {a : o₀ ⟶ o₂} {b : o₂ ⟶ o₃} {c : o₃ ⟶ o₄} {e : o₄ ⟶ o₅} {e' : o₅ ⟶ o₄}
    {f : o₄ ⟶ o₃} (h₁ : u ≫ v = 𝟙 _) (h₂ : e ≫ e' = 𝟙 _) (h₃ : c ≫ f = 𝟙 _) :
    u ≫ v ≫ a ≫ b ≫ c ≫ e ≫ e' ≫ f = a ≫ b := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.comp_id]

/-- The twist of a derived external product with a fixed second complex is induced by that of the
total external product. -/
theorem exchangesAt_external (K : CochainComplex X.Modules ℤ) (L : CochainComplex Y.Modules ℤ) :
    ExchangesAt (X.twist m).mapDerivedCategoryFactors ((X.prod Y).twist m).mapDerivedCategoryFactors
      (derivedExternalProductFlipIso X L).hom.app
      (fun K => ((externalTotalTwistLeftIso X Y m).hom.app K).app L)
      (G := (externalTotal X Y).flip.obj L)
      (G' := (derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L))
      (((flipFunctor _ _ _).map (derivedExternalProductTwistLeftIso X Y m).hom).app
        (DerivedCategory.Q.obj L)) K := by
  unfold ExchangesAt
  have hψ (M : CochainComplex X.Modules ℤ) : (derivedExternalProductFlipIso X L).hom.app M =
      ((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso X.Modules (up ℤ))
        (HomologicalComplex.quasiIso Y.Modules (up ℤ))
        (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
        (derivedExternalProduct X Y)).hom.app M).app L := rfl
  simp only [hψ]
  dsimp
  rw [derivedExternalProductTwistLeftIso_hom_app_app]
  simp only [Functor.whiskeringLeft₂CommIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc,
    Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskeringRight_obj_map,
    Functor.whiskeringRight_map_app_app]
  refine cancelExternal ?_ ?_ ?_
  · exact ((NatTrans.congr_app (((derivedExternalProduct X Y).mapIso
      ((X.twist m).mapDerivedCategoryFactors.app K).symm).hom_inv_id) (DerivedCategory.Q.obj L)))
  · exact ((((X.prod Y).twist m).mapDerivedCategory.mapIso
      ((((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso X.Modules (up ℤ))
        (HomologicalComplex.quasiIso Y.Modules (up ℤ))
        (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
        (derivedExternalProduct X Y)).app K).app L))).inv_hom_id)
  · exact Iso.inv_hom_id_app _ _

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (L : CochainComplex (X.prod Y).Modules ℤ)

/-- The transform of a fixed complex on complexes, step by step. -/
abbrev transformSteps : CochainComplex X.Modules ℤ ⥤ CochainComplex Y.Modules ℤ :=
  ((pullbackComplex (Map.fst X Y) ⋙ (externalTotal (X.prod Y) (X.prod Y)).flip.obj L) ⋙
    pullbackComplex (Map.diagonal (X.prod Y))) ⋙ pushforwardComplex X Y

/-- The twist of the object of a transform of a fixed complex, on complexes. -/
def complexTransformTwist (N : CochainComplex X.Modules ℤ) :
    (transformSteps Y X L).obj (((X.twist m).mapHomologicalComplex (up ℤ)).obj N) ⟶
      ((Y.twist m).mapHomologicalComplex (up ℤ)).obj ((transformSteps Y X L).obj N) :=
  exchangeComp (exchangeComp (exchangeComp (twistTotalisationBarIso (Map.fst X Y) m).hom.app
      (fun u => (((flipFunctor _ _ _).map
        (externalTotalTwistLeftIso (X.prod Y) (X.prod Y) m).hom).app L).app u))
      (twistTotalisationBarIso (Map.diagonal (X.prod Y)) m).hom.app)
      (twistPushforwardComplexIso m X Y).hom.app N

set_option maxHeartbeats 1600000 in
/-- **The twist of the object of a transform is induced by that of its steps on complexes.** -/
theorem exchangesAt_transform (N : CochainComplex X.Modules ℤ) :
    ExchangesAt (X.twist m).mapDerivedCategoryFactors (Y.twist m).mapDerivedCategoryFactors
      (fourierMukaiComplexNatIso X Y L).hom.app (complexTransformTwist Y m X L)
      ((fourierMukaiObjectTwistIso m X Y).hom.app (DerivedCategory.Q.obj L))
      (G := transformSteps Y X L) N := by
  have h := ((exchangesAt_descend (pullbackComplex (Map.fst X Y)) (X.twist m) ((X.prod Y).twist m)
      (twistTotalisationBarIso (Map.fst X Y) m) N).comp
    (derivedExternalProductFlipIso (X.prod Y) L).hom
    (exchangesAt_external (X.prod Y) (X.prod Y) m _ L)).comp
    (CochainComplex.descendFactors (pullbackComplex (Map.diagonal (X.prod Y)))).hom
    (exchangesAt_descend (pullbackComplex (Map.diagonal (X.prod Y)))
      (((X.prod Y).prod (X.prod Y)).twist m) ((X.prod Y).twist m)
      (twistTotalisationBarIso (Map.diagonal (X.prod Y)) m) _) |>.comp
    (CochainComplex.descendFactors (pushforwardComplex X Y)).hom
    (exchangesAt_descend (pushforwardComplex X Y) ((X.prod Y).twist m) (Y.twist m)
      (twistPushforwardComplexIso m X Y) _)
  have hψ (M : CochainComplex X.Modules ℤ) :
      (fourierMukaiComplexNatIso X Y L).hom.app M =
        (derivedPushforwardSnd X Y).map ((derivedPullback (Map.diagonal (X.prod Y))).map
            (((derivedExternalProduct (X.prod Y) (X.prod Y)).flip.obj (DerivedCategory.Q.obj L)).map
                ((pullbackFactors (Map.fst X Y)).hom.app M) ≫
              (derivedExternalProductFlipIso (X.prod Y) L).hom.app _) ≫
            (pullbackFactors (Map.diagonal (X.prod Y))).hom.app _) ≫
          (CochainComplex.descendFactors (pushforwardComplex X Y)).hom.app _ :=
    fourierMukaiComplexIso_hom X Y L M
  unfold ExchangesAt at h ⊢
  rw [hψ, hψ]
  refine Eq.trans ?_ h
  refine congrArg (fun t => _ ≫ t ≫ _) ?_
  have ht (A : DerivedCategory (X.prod Y).Modules) :
      ((derivedTensorTwistLeftIso (X.prod Y) m).hom.app A).app (DerivedCategory.Q.obj L) =
        (derivedPullback (Map.diagonal (X.prod Y))).map
            (((derivedExternalProductTwistLeftIso (X.prod Y) (X.prod Y) m).hom.app A).app
              (DerivedCategory.Q.obj L)) ≫
          (derivedTwistPullbackIso (Map.diagonal (X.prod Y)) m).hom.app
            (((derivedExternalProduct (X.prod Y) (X.prod Y)).obj A).obj (DerivedCategory.Q.obj
    L)) := by
    simp [derivedTensorTwistLeftIso, derivedTensorTwistIso, derivedExternalProductTwistLeftIso,
      derivedTensor]
  simp only [fourierMukaiObjectTwistIso, Functor.transformCommIso, NatIso.ofComponents_hom_app,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, ht]
  refine congrArg₂ (fun a b => (derivedPushforwardSnd X Y).map a ≫ b) ?_ rfl
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((derivedPullback (Map.diagonal (X.prod Y))).map_comp _ _).symm)).trans rfl

end Transform

end FloerLinks

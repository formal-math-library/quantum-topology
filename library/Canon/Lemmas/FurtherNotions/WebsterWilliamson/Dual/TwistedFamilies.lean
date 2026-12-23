import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleShift
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TwistedClasses

/-!
# Products with classes and functors that depend on an object

Let an exact functor `H` commute with exact functors `E X` that depend on an object `X`, and let all
of them commute with given exact endofunctors `W`. A map `H K ⟶ T (H K)` to the double shift `T` of
`W` and a map `T K ⟶ K'` give a map `H K ⟶ H K'`. The functors `E X` take these maps to such maps.

## Main results

* `FurtherNotions.WebsterWilliamson.map_twistedClass_comp`: functors that commute with twists.
* `FurtherNotions.WebsterWilliamson.exists_map_twistedClass_family`: functors that depend on an object.
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D} {T E : C ⥤ C} {T' E' : D ⥤ D}
  (t : T ⋙ U ≅ U ⋙ T') (s : T ⋙ E ≅ E ⋙ T) (s' : T' ⋙ E' ≅ E' ⋙ T') (i : U ⋙ E' ≅ E ⋙ U)
  {K K' : C}

/-- The maps that a map to a twist gives are compatible with functors that commute with twists. -/
theorem map_twistedClass_comp (h : E'.map (t.hom.app K) ≫ s'.hom.app (U.obj K) ≫
      T'.map (i.hom.app K) = i.hom.app (T.obj K) ≫ U.map (s.hom.app K) ≫ t.hom.app (E.obj K))
    {c : U.obj K ⟶ T'.obj (U.obj K)} {d : U.obj (E.obj K) ⟶ T'.obj (U.obj (E.obj K))}
    (hc : i.hom.app K ≫ d = E'.map c ≫ s'.hom.app (U.obj K) ≫ T'.map (i.hom.app K))
    (τ : T.obj K ⟶ K') : E'.map (twistedClass t c τ) ≫ i.hom.app K' =
      i.hom.app K ≫ twistedClass t d (s.inv.app K ≫ E.map τ) := by
  have h₁ := i.hom.naturality τ
  have h₂ : E'.map (t.inv.app K) ≫ E'.map (t.hom.app K) = 𝟙 _ := by
    rw [← E'.map_comp, Iso.inv_hom_id_app]
    exact E'.map_id _
  have h₃ : U.map (s.hom.app K) ≫ U.map (s.inv.app K) = 𝟙 _ := by
    rw [← U.map_comp, Iso.hom_inv_id_app]
    exact U.map_id _
  have h₄ : i.hom.app (T.obj K) = E'.map (t.hom.app K) ≫ s'.hom.app (U.obj K) ≫
      T'.map (i.hom.app K) ≫ t.inv.app (E.obj K) ≫ U.map (s.inv.app K) := by
    rw [reassoc_of% h, Iso.hom_inv_id_app_assoc, h₃]
    exact (Category.comp_id _).symm
  simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₄
  rw [twistedClass, twistedClass, reassoc_of% hc, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, h₁, h₄]
  simp only [Category.assoc]
  rw [reassoc_of% h₂]

end

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {W : A ⥤ A} {W' : B ⥤ B} [W.Additive] [W'.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W] [PreservesFiniteLimits W']
  [PreservesFiniteColimits W'] {H : A ⥤ B} [H.Additive] [PreservesFiniteLimits H]
  [PreservesFiniteColimits H] {e : W ⋙ H ≅ H ⋙ W'}

section

variable {E : A ⥤ A} {E' : B ⥤ B} [E.Additive] [E'.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] [PreservesFiniteLimits E'] [PreservesFiniteColimits E']
  {t : W ⋙ E ≅ E ⋙ W} {t' : W' ⋙ E' ≅ E' ⋙ W'} {i : H ⋙ E' ≅ E ⋙ H}

/-- Exact functors that commute with each other and with endofunctors, on derived categories. -/
theorem map_doubleShiftIso_comp (h : ∀ M, E'.map (e.hom.app M) ≫ t'.hom.app (H.obj M) ≫
      W'.map (i.hom.app M) = i.hom.app (W.obj M) ≫ H.map (t.hom.app M) ≫ e.hom.app (E.obj M))
    (K : Plus A) :
    E'.mapDerivedPlus.map ((doubleShiftIso e).hom.app K) ≫
        (doubleShiftIso t').hom.app (H.mapDerivedPlus.obj K) ≫
          (doubleShift W').map ((Functor.mapDerivedPlusSquare H E' E H i).hom.app K) =
      (Functor.mapDerivedPlusSquare H E' E H i).hom.app ((doubleShift W).obj K) ≫
        H.mapDerivedPlus.map ((doubleShiftIso t).hom.app K) ≫
          (doubleShiftIso e).hom.app (E.mapDerivedPlus.obj K) := by
  have i₁ : PreservesFiniteLimits (E ⋙ H) := comp_preservesFiniteLimits _ _
  have i₂ : PreservesFiniteColimits (E ⋙ H) := comp_preservesFiniteColimits _ _
  let e'' : W ⋙ E ⋙ H ≅ (E ⋙ H) ⋙ W' := Functor.isoWhiskerRight t H ≪≫ Functor.isoWhiskerLeft E e
  have h₁ : IsPasting e t' e'' i := fun M ↦ (h M).trans (by simp [e''])
  have h₂ : IsPasting t e e'' (Iso.refl (E ⋙ H)) := fun M ↦ by simp [e'']
  rw [← cancel_mono ((doubleShift W').map ((derivedPlusCompIso (Iso.refl (E ⋙ H))).hom.app K))]
  simp only [Category.assoc]
  rw [← Functor.map_comp, mapDerivedPlusSquare_comp_app i K, h₁.doubleShiftIso K,
    h₂.doubleShiftIso K]
  exact (congrArg (· ≫ (doubleShiftIso e'').hom.app K)
    (mapDerivedPlusSquare_comp_app i ((doubleShift W).obj K)).symm).trans (Category.assoc _ _ _)

end

variable {C : Type*} [Category* C] {E : C ⥤ A ⥤ A} {E' : C ⥤ B ⥤ B} [∀ X, (E.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]
  [∀ X, (E'.obj X).Additive] [∀ X, PreservesFiniteLimits (E'.obj X)]
  [∀ X, PreservesFiniteColimits (E'.obj X)] {X : C} {t : W ⋙ E.obj X ≅ E.obj X ⋙ W}
  {t' : W' ⋙ E'.obj X ≅ E'.obj X ⋙ W'} {θ : ∀ X, H ⋙ E'.obj X ≅ E.obj X ⋙ H}
  (hθ : ∀ {X Y : C} (f : X ⟶ Y), Functor.whiskerLeft H (E'.map f) ≫ (θ Y).hom =
    (θ X).hom ≫ Functor.whiskerRight (E.map f) H)

/-- Let exact functors that depend on an object commute with `H` and with endofunctors. They take
the maps that a map to a twist gives to such maps. -/
theorem exists_map_twistedClass_family (h : ∀ M, (E'.obj X).map (e.hom.app M) ≫
      t'.hom.app (H.obj M) ≫ W'.map ((θ X).hom.app M) = (θ X).hom.app (W.obj M) ≫
        H.map (t.hom.app M) ≫ e.hom.app ((E.obj X).obj M))
    {T : doubleShift W' ⋙ (E'.obj X).mapDerivedPlus ≅ (E'.obj X).mapDerivedPlus ⋙ doubleShift W'}
    (hT : doubleShiftIso t' = T) {K K' : Plus A} (τ : (doubleShift W).obj K ≅ K') :
    ∃ σ : (doubleShift W).obj (((derivedFamily E).obj X).obj K) ≅ ((derivedFamily E).obj X).obj K',
      ∀ (c : H.mapDerivedPlus.obj K ⟶ (doubleShift W').obj (H.mapDerivedPlus.obj K))
        (c' : ((derivedFamily E').obj X).obj (H.mapDerivedPlus.obj K) ⟶
          (doubleShift W').obj (((derivedFamily E').obj X).obj (H.mapDerivedPlus.obj K)))
        (d : H.mapDerivedPlus.obj (((derivedFamily E).obj X).obj K) ⟶
          (doubleShift W').obj (H.mapDerivedPlus.obj (((derivedFamily E).obj X).obj K))),
        ((derivedFamily E').obj X).map c ≫ T.hom.app _ = c' →
        ((derivedFamilySquareIso θ hθ).hom.app K).app X ≫ d = c' ≫ (doubleShift W').map
          (((derivedFamilySquareIso θ hθ).hom.app K).app X) →
        ((derivedFamily E').obj X).map (twistedClass (doubleShiftIso e) c τ.hom) ≫
            ((derivedFamilySquareIso θ hθ).hom.app K').app X =
          ((derivedFamilySquareIso θ hθ).hom.app K).app X ≫
            twistedClass (doubleShiftIso e) d σ.hom := by
  subst hT
  exact ⟨((doubleShiftIso t).app K).symm ≪≫ ((derivedFamily E).obj X).mapIso τ, fun _ _ _ hc hd ↦
    map_twistedClass_comp _ (doubleShiftIso t) (doubleShiftIso t')
      (H.mapDerivedPlusSquare (E'.obj X) (E.obj X) H (θ X)) (map_doubleShiftIso_comp h K)
        (hd.trans ((congrArg (· ≫ _) hc.symm).trans (Category.assoc _ _ _))) τ.hom⟩

end FurtherNotions.WebsterWilliamson

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyOpenModule
import Canon.Lemmas.LanglandsSatake.Fibre.FrameChartImmersion
import Canon.Lemmas.LanglandsSatake.Fibre.LineCuts
import Canon.Lemmas.LanglandsSatake.Fibre.LineParameter
import Canon.Lemmas.LanglandsSatake.Fibre.OpenChartSlice
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionCut

/-!
# The fibre at a generic point of a module on a product with the line

Let a holonomic module `L` on `W` times the line with constant direct image to the line restrict,
where the parameter is changed, to the direct image by `σ` of the inverse image of `N`, as the
module of the family of pairs does where the roots differ. Then at a point `c` below the new
parameters `t - c` has no torsion on `L`, following by the cut there is bijective on its classes,
and the cut is the slice of the direct image of `N` by the fibre of `σ`.

## Main results

* `LanglandsSatake.nonempty_holPull_iso_of_restrictDModules_iso`
* `LanglandsSatake.mono_localisationUnit_of_obj_eq`
* `LanglandsSatake.cut_of_restrictDModules_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open scoped Polynomial

open Polynomial (X C)

namespace LanglandsSatake

section Spelling

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- The injectivity criterion at a smooth variety with another spelling. -/
theorem mono_localisationUnit_of_obj_eq {T₀ T : SmoothVariety k}
    {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (h : T.obj = Y) (i : T₀.obj ⟶ Y)
    [IsClosedImmersion i.left] (s : Γ(Y.left, ⊤)) (hs : i.left ⁻¹ᵁ Y.left.basicOpen s = ⊥)
    (hscov : ∀ x : (point (k := k)).obj ⟶ Y,
      x.left default ∉ Y.left.basicOpen s → ∃ x', x' ≫ i = x)
    {K : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hK : IsHolonomicDModule K)
    {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
    (e : (shriekPullback i).obj ((singleFunctor _ 0).obj K) ≅
      (singleFunctor _ (1 : ℤ)).obj N) : Mono ((localisationUnit s).app K) := by
  subst h
  have : IsClosedImmersion (toSchemeHom (ObjectProperty.homMk i : T₀ ⟶ T)) := ‹_›
  exact mono_localisationUnit_of_shriekPullback I (ObjectProperty.homMk i : T₀ ⟶ T) s hs
    (fun x hx => by
      obtain ⟨x', hx'⟩ := hscov x.hom hx
      exact ⟨ObjectProperty.homMk x', ObjectProperty.hom_ext _ hx'⟩) hK e

omit [IsAlgClosed k] in
/-- The inverse image of a holonomic module, given at a variety with another spelling. -/
private theorem nonempty_shriekPullback_iso_of_holPull {T₀ T : SmoothVariety k}
    {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (h : T.obj = Y) {i : T₀ ⟶ T}
    {i' : T₀.obj ⟶ Y} (hi : HEq i.hom i')
    {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    {K : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hL : HEq L K)
    {hh : holonomicComplexes T.obj ((singleFunctor _ 0).obj L)} {d e : ℤ} (hd : d = e)
    {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
    (f : ((P.holPull i).obj ⟨(singleFunctor _ 0).obj L, hh⟩).obj ≅ (singleFunctor _ d).obj N) :
    Nonempty ((shriekPullback i').obj ((singleFunctor _ 0).obj K) ≅ (singleFunctor _ e).obj N) := by
  subst h hd
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hL
  exact ⟨f⟩

end Spelling

/-- An object of a full subcategory is the object it is given by. -/
private def fullObjectIso {C : Type*} [Category C] {P : ObjectProperty C} {X : C} (h : P X) :
    (⟨X, h⟩ : P.FullSubcategory).obj ≅ X :=
  Iso.refl X

section Chart

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {U T T₁ V : SmoothVariety k} (j : U ⟶ T)
  [IsOpenImmersion (toSchemeHom j)] [Smooth T.obj.hom] [Smooth V.obj.hom]
  (σ : T₁ ⟶ U) [IsClosedImmersion (toSchemeHom σ)] (q : T₁ ⟶ V) (d : ℕ)
  [SmoothOfRelativeDimension d (toSchemeHom q)]
  {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hL : IsHolonomicDModule L)
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hN : IsHolonomicDModule N)
  (e : (restrictDModules j.hom).obj L ≅
    (pushforwardDModule σ.hom).obj ((modulePullback q.hom).obj N))

include e in
/-- **Over an open a family given by modules is one of complexes**: a module whose restriction is
the direct image of an inverse image restricts, as a complex, to that of the module in the degree of
the fibres. -/
theorem nonempty_holPull_iso_of_restrictDModules_iso :
    Nonempty ((P.holPull j).obj ⟨(singleFunctor _ 0).obj L, holonomicComplexes_single _ hL⟩ ≅
      (P.holPush σ).obj ((P.holPull q).obj
        ⟨((singleFunctor _ 0).obj N)⟦-(d : ℤ)⟧,
          (holonomicComplexes V.obj).le_shift _ _ (holonomicComplexes_single _ hN)⟩)) := by
  have := T₁.property.1
  have := U.property.1
  have := U.property.2.2
  have : IsClosedImmersion σ.hom.left := ‹IsClosedImmersion (toSchemeHom σ)›
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  have : SmoothOfRelativeDimension 0 (toSchemeHom j) :=
    inferInstanceAs (SmoothOfRelativeDimension 0 j.hom.left)
  obtain ⟨ej⟩ := nonempty_shriekPullback_single_shift_iso j 0 L
  obtain ⟨eq⟩ := nonempty_shriekPullback_single_shift_iso q d N
  obtain ⟨s⟩ := nonempty_directImage_singleObj_iso σ.hom ((modulePullback q.hom).obj N)
  let b : (shriekPullback q.hom).obj (((singleFunctor _ 0).obj N)⟦-(d : ℤ)⟧) ≅
      (singleFunctor _ 0).obj ((modulePullback q.hom).obj N) :=
    ((shriekPullback q.hom).commShiftIso (-(d : ℤ))).app _ ≪≫ (shiftFunctor _ (-(d : ℤ))).mapIso eq
      ≪≫ ((shiftEquiv _ (d : ℤ)).unitIso.symm.app _)
  exact ⟨(holonomicComplexes U.obj).ι.preimageIso (ej ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫
    (singleFunctor _ 0).mapIso ((sheafTensorTransferIso j.hom).app L ≪≫ e) ≪≫ s.symm ≪≫
      (directImage σ.hom).mapIso b.symm)⟩

end Chart

section Ring

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {R R' : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing R'] [Algebra k R']
  [Algebra.Smooth k R'] (ι : R →ₐ[k] R') (ψ : R' →ₐ[k] k) (l : MvPolynomial (Fin 1) k ≃ₐ[k] R)
  {r : R} (hl : l (MvPolynomial.X 0) = r) (h0 : ψ (ι r) = 0)
  (huniq : ∀ φ : R →ₐ[k] k, φ r = 0 → φ = ψ.comp ι)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) (V W : SmoothVariety k)
  [Smooth W.obj.hom] [Smooth V.obj.hom] [Smooth (W.obj ⨯ baseOver k R).hom]
  [SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst V (parameterVariety k R')))]
  (σ : prodVariety V (parameterVariety k R') ⟶ prodVariety W (parameterVariety k R'))
  [IsClosedImmersion (toSchemeHom σ)] (hσ : σ.hom ≫ prod.snd = prod.snd)
  [IsOpenImmersion (prod.map (𝟙 W.obj) (baseMap k ι)).left]
  [Smooth (prodVariety V (parameterVariety k R')).obj.hom]
  [Smooth (prodVariety W (parameterVariety k R')).obj.hom]
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ baseOver k R))}
  (hN : IsHolonomicDModule N) (hL : IsHolonomicDModule L)
  (e : (restrictDModules (prod.map (𝟙 W.obj) (baseMap k ι))).obj L ≅
    (pushforwardDModule σ.hom).obj
      ((modulePullback (prodVarietyFst V (parameterVariety k R')).hom).obj N))
  {Q : SmoothVariety k} (hQ : Q = parameterVariety k R)
  {L' : SheafOfModules.{u} (differentialOperatorSheaf (prodVariety W Q).obj)} (hL' : HEq L' L)
  {hh : holonomicComplexes (prodVariety W Q).obj ((singleFunctor _ 0).obj L')}
  (hKc : constantObjects I.operations Q
    ((I.operations.push (prodVarietySnd W Q)).obj ⟨(singleFunctor _ 0).obj L', hh⟩))

include I hl h0 huniq hd hσ hN hL e hQ hL' hKc in
/-- **The cut at a generic point of a module on a product with parameters** on a line, the
parameters being given a second time for the direct image. -/
private theorem cut_of_restrictDModules_iso_of_coordinate :
    Nonempty ((cutTarget (parameterFunction W.obj r)).obj L ≅
        (sliceImage (prod.fst : W.obj ⨯ baseOver k R ⟶ _) (parameterFunction W.obj r)).obj
            ((pushforwardDModule (rationalSlice ψ V.obj ≫ σ.hom ≫ prod.fst)).obj N)) ∧
      Mono ((localisationUnit (parameterFunction W.obj r)).app L) ∧
      ∀ n, Function.Bijective fun x : Ext.{u} (structureModule (W.obj ⨯ baseOver k R)) L n =>
        x.comp (cut (parameterFunction W.obj r) L) rfl := by
  subst hQ
  obtain rfl := eq_of_heq hL'
  let j : prodVariety W (parameterVariety k R') ⟶ prodVariety W (parameterVariety k R) :=
    ObjectProperty.homMk (prod.map (𝟙 W.obj) (baseMap k ι))
  let q := prodVarietyFst V (parameterVariety k R')
  have : Smooth (prodVariety W (parameterVariety k R)).obj.hom :=
    ‹Smooth (W.obj ⨯ baseOver k R).hom›
  have : IsOpenImmersion (toSchemeHom j) :=
    ‹IsOpenImmersion (prod.map (𝟙 W.obj) (baseMap k ι)).left›
  obtain ⟨a⟩ := nonempty_holPull_iso_of_restrictDModules_iso P j σ q 1
    (T := prodVariety W (parameterVariety k R)) hL hN e
  refine ⟨nonempty_cutTarget_iso_sliceImage_of_parameterChange I ι ψ h0 huniq hd V W σ hσ hL
    (fullObjectIso _) (fullObjectIso _) a, ?_⟩
  let σ₀ : V ⟶ W := ObjectProperty.homMk (rationalSlice ψ V.obj ≫ σ.hom ≫ prod.fst)
  have h : rationalSlice ψ V.obj ≫ σ.hom = σ₀.hom ≫ rationalSlice ψ W.obj :=
    rationalSlice_comp_eq ψ _ hσ
  have hsq := isPullback_rationalSlice ψ σ.hom hσ σ₀.hom h
  have : IsClosedImmersion (toSchemeHom σ₀) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq ‹IsClosedImmersion (toSchemeHom σ)›
  let i : W ⟶ prodVariety W (parameterVariety k R) :=
    ObjectProperty.homMk (rationalSlice (ψ.comp ι) W.obj)
  let iU : W ⟶ prodVariety W (parameterVariety k R') :=
    ObjectProperty.homMk (rationalSlice ψ W.obj)
  let t : V ⟶ prodVariety V (parameterVariety k R') :=
    ObjectProperty.homMk (rationalSlice ψ V.obj)
  have hi : iU ≫ j = i := by
    refine ObjectProperty.hom_ext _ ?_
    change rationalSlice ψ W.obj ≫ parameterChange ι W.obj = rationalSlice (ψ.comp ι) _
    rw [rationalSlice, rationalSlice, parameterChange, prod.lift_map, Category.comp_id,
      Category.assoc]
    refine congrArg (prod.lift (𝟙 _)) (congrArg (toBaseOver _ ≫ ·) (Over.OverMorphism.ext ?_))
    simp [baseMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  obtain ⟨f⟩ := nonempty_shriekPullback_iso_of_openChart I i iU j hi σ q t
    (ObjectProperty.hom_ext _ (prod.lift_fst _ _)) σ₀ hsq (fullObjectIso _) a
  obtain ⟨f₁⟩ := nonempty_shriekPullback_iso_of_holPull (T := prodVariety W (parameterVariety k R))
    (Y := W.obj ⨯ baseOver k R) rfl (i' := rationalSlice (ψ.comp ι) W.obj) HEq.rfl
    (K := L') HEq.rfl Nat.cast_one f
  obtain ⟨f₂⟩ := nonempty_shriekPullback_iso_of_holPull rfl (i' := i.hom) HEq.rfl HEq.rfl
    Nat.cast_one f
  have := isClosedImmersion_rationalSlice (ψ.comp ι) W.obj
  have : IsClosedImmersion (toSchemeHom i) := this
  have h0' : ψ.comp ι r = 0 := h0
  refine ⟨mono_localisationUnit_of_obj_eq I (T₀ := W) (T := prodVariety W (parameterVariety k R))
    (Y := W.obj ⨯ baseOver k R) rfl (rationalSlice (ψ.comp ι) W.obj) (parameterFunction W.obj r)
    (preimage_rationalSlice_basicOpen _ h0' _) (fun x hx => ?_) hL f₁, fun n =>
      bijective_comp_cut_of_zeros I l (ψ.comp ι) (hl ▸ h0')
        (isPullback_prodVariety W (parameterVariety k R)) i
        (s := parameterFunction W.obj r) (by rw [hl]; rfl)
        (preimage_rationalSlice_basicOpen _ h0' _)
        (exists_comp_rationalSlice_eq (ψ.comp ι) huniq W) hL f₂ hKc
        (Y := W.obj ⨯ baseOver k R) rfl HEq.rfl HEq.rfl n⟩
  obtain ⟨x', hx'⟩ := exists_comp_rationalSlice_eq (ψ.comp ι) huniq W (ObjectProperty.homMk x) hx
  exact ⟨x'.hom, congrArg InducedCategory.Hom.hom hx'⟩

end Ring

attribute [local instance 10000] CommRing.toCommSemiring

attribute [local instance] SheafOfModules.hasExt standardDModuleDerived smooth_line

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R']
  (ι : k[X] →ₐ[k] R') (ψ : R' →ₐ[k] k) {c : k} (hψ : ψ (ι X) = c) (V W : SmoothVariety k)
  [Smooth W.obj.hom] [Smooth V.obj.hom] [Smooth (W.obj ⨯ baseOver k k[X]).hom]
  [SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst V (parameterVariety k R')))]
  (σ : prodVariety V (parameterVariety k R') ⟶ prodVariety W (parameterVariety k R'))
  [IsClosedImmersion (toSchemeHom σ)] (hσ : σ.hom ≫ prod.snd = prod.snd)
  [IsOpenImmersion (prod.map (𝟙 W.obj) (baseMap k ι)).left]
  [Smooth (prodVariety V (parameterVariety k R')).obj.hom]
  [Smooth (prodVariety W (parameterVariety k R')).obj.hom]
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ baseOver k k[X]))}
  (hN : IsHolonomicDModule N) (hL : IsHolonomicDModule L)
  (e : (restrictDModules (prod.map (𝟙 W.obj) (baseMap k ι))).obj L ≅
    (pushforwardDModule σ.hom).obj
      ((modulePullback (prodVarietyFst V (parameterVariety k R')).hom).obj N))
  (hKc : haveI : Smooth (prodVariety W (parameterVariety k k[X])).obj.hom :=
      ‹Smooth (W.obj ⨯ baseOver k k[X]).hom›
    constantObjects I.operations (parameterVariety k k[X])
    ((I.operations.push (prodVarietySnd W (parameterVariety k k[X]))).obj
      ⟨(singleFunctor (SheafOfModules.{u}
          (differentialOperatorSheaf (prodVariety W (parameterVariety k k[X])).obj)) 0).obj L,
        holonomicComplexes_single _ hL⟩))

include I hψ hσ hN hL e hKc in
/-- **The cut at a generic point of a module on a product with the line**: it is the slice of the
direct image of `N` by the fibre of `σ`, the parameter has no torsion, and following by the cut is
bijective on the classes. -/
theorem cut_of_restrictDModules_iso :
    Nonempty ((cutTarget (parameterFunction W.obj (X - C c : k[X]))).obj L ≅
        (sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _)
          (parameterFunction W.obj (X - C c : k[X]))).obj
            ((pushforwardDModule (rationalSlice ψ V.obj ≫ σ.hom ≫ prod.fst)).obj N)) ∧
      Mono ((localisationUnit (parameterFunction W.obj (X - C c : k[X]))).app L) ∧
      ∀ n, Function.Bijective fun x : Ext.{u} (structureModule (W.obj ⨯ baseOver k k[X])) L n =>
        x.comp (cut (parameterFunction W.obj (X - C c : k[X])) L) rfl := by
  obtain ⟨l, hl⟩ := exists_lineCoordinate c
  have hc : ψ.comp ι = Polynomial.aeval c := Polynomial.algHom_ext (by simp [hψ])
  exact cut_of_restrictDModules_iso_of_coordinate I ι ψ l hl
    (by simp [hψ, Polynomial.C_eq_algebraMap])
    (fun φ hφ => (eq_aeval_of_coordinate_eq_zero c φ hφ).trans hc.symm)
    (smoothOfRelativeDimension_line k) V W σ hσ hN hL e (Q := parameterVariety k k[X]) rfl
    (L' := L) HEq.rfl hKc

end LanglandsSatake

end

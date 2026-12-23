/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutFibre
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionClasses
import Canon.Lemmas.LanglandsSatake.Fibre.SliceImage

/-!
# Maps between the targets of cuts come from maps of the families

Let `L`, `M` be holonomic modules without torsion at the zeros of `s`, the image of the closed
immersion `i`. The targets of their cuts are, up to shift, their parts supported on the zeros, so
every map between these comes from a map `L ⟶ M` once every map of the inverse images along `i`
does. For the inverse images of modules on a slice this holds, so the direct image from the fibre
read by the cut is full on holonomic modules.

## Main results

* `LanglandsSatake.surjective_shift_precomp`
* `LanglandsSatake.exists_map_cutTarget_eq`
* `LanglandsSatake.exists_map_sliceImage_eq`: the direct image from the fibre is full.
* `LanglandsSatake.surjective_map_of_comp_iso`: fullness moved along isomorphisms.
-/

universe w w' u v

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry TopologicalSpace
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison SheafOfModules

noncomputable section

namespace LanglandsSatake

/-- **Surjectivity on maps moves along isomorphisms**: if `G ⋙ F` is a full functor, `F` is
surjective on the maps between objects isomorphic to values of `G`. -/
theorem surjective_map_of_comp_iso {A B C : Type*} [Category A] [Category B] [Category C]
    {G : A ⥤ B}
    {F : B ⥤ C} {J : A ⥤ C} (e : G ⋙ F ≅ J) [J.Full] {L M : B} {a b : A} (eL : L ≅ G.obj a)
    (eM : M ≅ G.obj b) : Function.Surjective fun x : L ⟶ M => F.map x := fun y => by
  obtain ⟨c, hc⟩ := J.map_surjective
    (e.inv.app a ≫ F.map eL.inv ≫ y ≫ F.map eM.hom ≫ e.hom.app b)
  refine ⟨eL.hom ≫ G.map c ≫ eM.inv, ?_⟩
  have h : F.map (G.map c) = e.hom.app a ≫ J.map c ≫ e.inv.app b := by
    rw [← Category.assoc, ← e.hom.naturality c, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
    rfl
  change F.map (eL.hom ≫ G.map c ≫ eM.inv) = y
  rw [Functor.map_comp, Functor.map_comp, h, hc]
  simp [← Functor.map_comp, ← Functor.map_comp_assoc]

section Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] {O : Operations H}
  {T₀ T : SmoothVariety k} {U : T.obj.left.Opens}

/-- Every map out of the part supported off `U` extends to `A` when every map of the inverse
images along `i` comes from one on `T`. -/
theorem surjective_precomp_supportPart (i : T₀ ⟶ T) {Γ A K : H T} {a : Γ ⟶ A}
    (ha : IsSupportPart O U a) (hi : IsSupportPart O U ((O.bangAdj i).counit.app A))
    (hK : Function.Surjective fun x : A ⟶ K => (O.pull i).map x) :
    Function.Surjective fun x : A ⟶ K => a ≫ x := fun y => by
  let e := ha.iso hi
  let adj := O.bangAdj i
  obtain ⟨x, hx⟩ := hK (adj.homEquiv _ _ (e.inv ≫ y))
  refine ⟨x, ?_⟩
  have ha' : e.hom ≫ adj.counit.app A = a := hi.lift_comp ha.vanishesOn a
  refine (cancel_epi e.inv).1 ((adj.homEquiv _ _).injective ?_)
  dsimp only at hx ⊢
  rw [← hx, ← ha', Category.assoc, e.inv_hom_id_assoc, adj.homEquiv_unit, Functor.map_comp,
    adj.right_triangle_components_assoc]

/-- In a triangle `A ⟶ G ⟶ C ⟶` with `C` vanishing on `U` and `G` receiving nothing from such
objects, every map from `C` to a shift of `K` passes through the third map once every map out of
the supported part of `A` extends. -/
theorem surjective_shift_precomp (D : Triangle (H T)) (hD : D ∈ distTriang _) {K : H T}
    (hC : O.vanishesOn T U D.obj₃) (hG : comesFrom O U D.obj₂)
    (hK : ∀ {Γ : H T} (a : Γ ⟶ D.obj₁), IsSupportPart O U a →
      Function.Surjective fun x : D.obj₁ ⟶ K => a ≫ x) :
    Function.Surjective fun x : D.obj₁ ⟶ K => D.mor₃ ≫ x⟦(1 : ℤ)⟧' := fun y => by
  let a : D.obj₃⟦(-1 : ℤ)⟧ ⟶ D.obj₁ := -((shiftFunctor (H T) (-1 : ℤ)).map D.mor₃ ≫
    (shiftFunctorCompIsoId (H T) (1 : ℤ) (-1) (by simp)).hom.app D.obj₁)
  have h : IsSupportPart O U a := by
    have h0 := isSupportPart_of_distTriang O _ (inv_rot_of_distTriang _ hD)
      (vanishesOn_shift O hC (-1)) hG
    exact h0
  let ε : (D.obj₃⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ D.obj₃ :=
    (shiftFunctorCompIsoId (H T) (-1 : ℤ) 1 (by simp)).app D.obj₃
  have ha : (shiftFunctor (H T) (1 : ℤ)).map a = -(ε.hom ≫ D.mor₃) := by
    simp only [a, Functor.map_neg, Functor.map_comp, shift_shiftFunctorCompIsoId_hom_app]
    exact congrArg Neg.neg
      ((shiftFunctorCompIsoId (H T) (-1 : ℤ) 1 (by simp)).hom.naturality D.mor₃)
  obtain ⟨z, hz⟩ := (shiftFunctor (H T) (1 : ℤ)).map_surjective (-(ε.hom ≫ y))
  obtain ⟨x, hx⟩ := hK a h z
  refine ⟨x, (cancel_epi ε.hom).1 (neg_injective ?_)⟩
  rw [← hz, ← hx, Functor.map_comp, ha, Preadditive.neg_comp, Category.assoc]

end Operations

/-- A map of the triangles of two short exact sequences given on the first and third terms is that
of a map of the sequences. -/
theorem exists_map_of_singleTriangle {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{w} C]
    (Q : ObjectProperty (DerivedCategory C)) [Q.IsTriangulated] {A B : ShortComplex C}
    {h₁ : Q ((singleFunctor C 0).obj A.X₁)} {h₂ : Q ((singleFunctor C 0).obj A.X₂)}
    {h₃ : Q ((singleFunctor C 0).obj A.X₃)} {h₁' : Q ((singleFunctor C 0).obj B.X₁)}
    {h₂' : Q ((singleFunctor C 0).obj B.X₂)} {h₃' : Q ((singleFunctor C 0).obj B.X₃)}
    {δ : (⟨_, h₃⟩ : Q.FullSubcategory) ⟶ (⟨_, h₁⟩ : Q.FullSubcategory)⟦(1 : ℤ)⟧}
    (hD : Triangle.mk (ObjectProperty.homMk ((singleFunctor C 0).map A.f) :
          (⟨_, h₁⟩ : Q.FullSubcategory) ⟶ ⟨_, h₂⟩)
        (ObjectProperty.homMk ((singleFunctor C 0).map A.g) : _ ⟶ (⟨_, h₃⟩ : Q.FullSubcategory))
        δ ∈ distTriang _)
    {δ' : (⟨_, h₃'⟩ : Q.FullSubcategory) ⟶ (⟨_, h₁'⟩ : Q.FullSubcategory)⟦(1 : ℤ)⟧}
    (hD' : Triangle.mk (ObjectProperty.homMk ((singleFunctor C 0).map B.f) :
          (⟨_, h₁'⟩ : Q.FullSubcategory) ⟶ ⟨_, h₂'⟩)
        (ObjectProperty.homMk ((singleFunctor C 0).map B.g) : _ ⟶ (⟨_, h₃'⟩ : Q.FullSubcategory))
        δ' ∈ distTriang _)
    (x : (⟨_, h₁⟩ : Q.FullSubcategory) ⟶ ⟨_, h₁'⟩) (ψ : A.X₃ ⟶ B.X₃)
    (hx : δ ≫ x⟦(1 : ℤ)⟧' = (ObjectProperty.homMk ((singleFunctor C 0).map ψ) :
      (⟨_, h₃⟩ : Q.FullSubcategory) ⟶ ⟨_, h₃'⟩) ≫ δ') :
    ∃ (f : A.X₁ ⟶ B.X₁) (g : A.X₂ ⟶ B.X₂), A.f ≫ g = f ≫ B.f ∧ A.g ≫ ψ = g ≫ B.g := by
  obtain ⟨b, hb₁, hb₂⟩ := complete_distinguished_triangle_morphism₂ _ _ hD hD' x _ hx
  obtain ⟨f, hf⟩ := (singleFunctor C 0).map_surjective x.hom
  obtain ⟨g, hg⟩ := (singleFunctor C 0).map_surjective b.hom
  refine ⟨f, g, (singleFunctor C 0).map_injective ?_, (singleFunctor C 0).map_injective ?_⟩
  · rw [Functor.map_comp, Functor.map_comp, hf, hg]
    have h := congrArg (fun t => Q.ι.map t) hb₁
    exact h
  · rw [Functor.map_comp, Functor.map_comp, hg]
    have h := congrArg (fun t => Q.ι.map t) hb₂
    exact h

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T₀ T : SmoothVariety k} (i : T₀ ⟶ T)
  [IsClosedImmersion (toSchemeHom i)] [Smooth T.obj.hom] (s : Γ(T.obj.left, ⊤))
  (hs : toSchemeHom i ⁻¹ᵁ T.obj.left.basicOpen s = ⊥)
  (hscov : ∀ x : point ⟶ T, pointImage x ∉ T.obj.left.basicOpen s → ∃ x', x' ≫ i = x)

include I hs hscov in
/-- **Every map between the targets of the cuts is that of a map of the modules**, once every map
between the inverse images along the zeros comes from one. -/
theorem exists_map_cutTarget_eq {L M : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (hL : IsHolonomicDModule L) (hM : IsHolonomicDModule M)
    [Mono ((localisationUnit s).app L)] [Mono ((localisationUnit s).app M)]
    (hsurj : Function.Surjective fun x :
      (⟨_, holonomicComplexes_single _ hL⟩ : Hol.{w} T) ⟶
        (⟨_, holonomicComplexes_single _ hM⟩ : Hol.{w} T) => (I.operations.pull i).map x)
    (ψ : (cutTarget s).obj L ⟶ (cutTarget s).obj M) :
    ∃ f : L ⟶ M, (cutTarget s).map f = ψ := by
  let Q := holonomicComplexes.{w} T.obj
  have := enoughInjectives_differentialOperatorSheaf T.obj
  let : HasExt (SheafOfModules.{u} (differentialOperatorSheaf T.obj)) := SheafOfModules.hasExt _
  obtain ⟨hG, hC⟩ := isHolonomicDModule_localisation_cutTarget s hL
  obtain ⟨hG', hC'⟩ := isHolonomicDModule_localisation_cutTarget s hM
  have := isIso_localisationUnit_localisation (K := L) s
  have := isIso_localisationUnit_localisation (K := M) s
  have hU := isZeroOn_basicOpen_of_isZero_localisation s (isZero_localisation_cutTarget (K := L) s)
  have hloc := isZero_localisation_of_isZeroOn s hC.1.1 hU
  have hE : ∀ K [IsIso ((localisationUnit s).app K)] (d : (cutTarget s).obj L ⟶ K), d = 0 :=
    fun K _ d => by
      have h := (localisationUnit s).naturality d
      rw [hloc.eq_of_tgt ((localisationUnit s).app ((cutTarget s).obj L)) 0, zero_comp] at h
      exact (cancel_mono ((localisationUnit s).app K)).1 (h.trans zero_comp.symm)
  obtain ⟨δ, hD, -⟩ := exists_singleTriangle Q (shortExact_cutSequence (K := L) s)
    (holonomicComplexes_single _ hL) (holonomicComplexes_single _ hG)
    (holonomicComplexes_single _ hC)
  obtain ⟨δ', hD', -⟩ := exists_singleTriangle Q (shortExact_cutSequence (K := M) s)
    (holonomicComplexes_single _ hM) (holonomicComplexes_single _ hG')
    (holonomicComplexes_single _ hC')
  obtain ⟨x, hx⟩ := surjective_shift_precomp _ hD
    (K := (⟨_, holonomicComplexes_single _ hM⟩ : Hol.{w} T))
    ((vanishesOn_single_iff I _ (⟨_, holonomicComplexes_single _ hC⟩ : Hol.{w} T) hC.1.1
      (Iso.refl _)).2 hU)
    (comesFrom_single I hG fun K hK hKU _ => subsingleton_of_forall_eq 0 fun e =>
      ext_eq_zero_of_isZero_obj (localisationUnit s)
        (isZero_localisation_of_isZeroOn s hK.1.1 hKU) e)
    (fun a ha => surjective_precomp_supportPart i ha
      (isSupportPart_counit I.operations i hs hscov (fun K hK =>
        IsZero.of_full_of_faithful_of_isZero (holonomicComplexes T.obj).ι K
          (isZero_of_shriekPullback_at_points K.property fun p =>
            (holonomicComplexes (point (k := k)).obj).ι.map_isZero
              (X := (I.operations.pull p).obj K) (hK p))) _) hsurj)
    (ObjectProperty.homMk ((singleFunctor _ 0).map ψ) ≫ δ')
  let cs := shortExact_cutSequence (K := L) s
  obtain ⟨f, g, hg₁, hg₂⟩ : ∃ (f : L ⟶ M) (g : (localisation s).obj L ⟶ (localisation s).obj M),
      (localisationUnit s).app L ≫ g = f ≫ (localisationUnit s).app M ∧
        (cutProjection s).app L ≫ ψ = g ≫ (cutProjection s).app M :=
    exists_map_of_singleTriangle Q hD hD' x ψ hx
  obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' cs.gIsCokernel (g - (localisation s).map f) (by
    change (localisationUnit s).app L ≫ _ = 0
    rw [Preadditive.comp_sub, hg₁, ← (localisationUnit s).naturality f]
    exact sub_self _)
  have hgl : g = (localisation s).map f := sub_eq_zero.1 (hd.symm.trans
    ((congrArg (_ ≫ ·) (hE _ d)).trans comp_zero))
  have : Epi ((cutProjection s).app L) := cs.epi_g
  refine ⟨f, (cancel_epi ((cutProjection s).app L)).1 ?_⟩
  rw [hg₂, hgl]
  exact ((cutProjection s).naturality f).symm

include I hs hscov in
/-- **The direct image from the fibre is full on holonomic modules**: a map between the targets of
the cuts of inverse images along a projection from the product with a line, a retraction of the
zeros, is that of a map on the slice. -/
theorem exists_map_sliceImage_eq (p : T ⟶ T₀) (hip : i ≫ p = 𝟙 T₀) [Smooth T₀.obj.hom]
    [SmoothOfRelativeDimension 1 (toSchemeHom p)]
    [PreservesFiniteLimits (modulePullback p.hom)]
    [PreservesFiniteColimits (modulePullback p.hom)]
    (hff : (P.holPull p).FullyFaithful)
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hN : IsHolonomicDModule N)
    (hN' : IsHolonomicDModule N')
    [Mono ((localisationUnit s).app ((modulePullback p.hom).obj N))]
    [Mono ((localisationUnit s).app ((modulePullback p.hom).obj N'))]
    (ψ : (sliceImage p.hom s).obj N ⟶ (sliceImage p.hom s).obj N') :
    ∃ b : N ⟶ N', (sliceImage p.hom s).map b = ψ := by
  have := T.property.2.2
  have : SmoothOfRelativeDimension 1 p.hom.left := ‹SmoothOfRelativeDimension 1 (toSchemeHom p)›
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth 1 _
  let Q := holonomicComplexes.{w} T.obj
  have hpull : ∀ {K} (hK : IsHolonomicDModule K),
      IsHolonomicDModule ((modulePullback p.hom).obj K) ∧
        ∀ h, Nonempty ((⟨(singleFunctor _ 0).obj ((modulePullback p.hom).obj K), h⟩ : Hol.{w} T) ≅
          ((P.holPull p).obj ⟨_, holonomicComplexes_single _ hK⟩)⟦(-1 : ℤ)⟧) := by
    intro K hK
    let K₀ : Hol.{w} T₀ := ⟨_, holonomicComplexes_single _ hK⟩
    let e : ((singleFunctor _ 0).obj ((modulePullback p.hom).obj K))⟦(1 : ℤ)⟧ ≅
        Q.ι.obj ((P.holPull p).obj K₀) :=
      ((shiftFunctor _ (1 : ℤ)).mapIso ((derivedInverseImageSingleIso p.hom 0).app K).symm ≪≫
        ((shriekPullbackSmoothIso p.hom 1).app _).symm)
    let e' : (singleFunctor _ 0).obj ((modulePullback p.hom).obj K) ≅
        Q.ι.obj (((P.holPull p).obj K₀)⟦(-1 : ℤ)⟧) :=
      ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by simp)).app _).symm ≪≫
        (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫ ((Q.ι.commShiftIso (-1 : ℤ)).app _).symm
    exact ⟨IsHolonomicDModule.prop_of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).app _)
      ((Q.prop_of_iso e'.symm (((P.holPull p).obj K₀)⟦(-1 : ℤ)⟧).property).2 0),
      fun h => ⟨Q.fullyFaithfulι.preimageIso e'⟩⟩
  obtain ⟨hp, eN⟩ := hpull hN
  obtain ⟨hp', eN'⟩ := hpull hN'
  obtain ⟨eN⟩ := eN (holonomicComplexes_single _ hp)
  obtain ⟨eN'⟩ := eN' (holonomicComplexes_single _ hp')
  let e : (P.holPull p ⋙ shiftFunctor (Hol.{w} T) (-1 : ℤ)) ⋙ I.operations.pull i ≅
      shiftFunctor (Hol.{w} T₀) (-1 : ℤ) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((I.operations.pull i).commShiftIso (-1 : ℤ)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((I.operations.pullComp i p).some ≪≫
        eqToIso (congrArg I.operations.pull hip) ≪≫ (I.operations.pull_id T₀).some)
        (shiftFunctor _ (-1 : ℤ)) ≪≫ Functor.leftUnitor _
  obtain ⟨f, hf⟩ := exists_map_cutTarget_eq I i s hs hscov hp hp'
    (surjective_map_of_comp_iso e eN eN') ψ
  have := enoughInjectives_differentialOperatorSheaf T.obj
  let : HasExt (SheafOfModules.{u} (differentialOperatorSheaf T.obj)) := SheafOfModules.hasExt _
  let : HasExt (SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)) := SheafOfModules.hasExt _
  obtain ⟨y, hy⟩ := (bijective_comp_mapExactFunctor_modulePullback P p hN hN'
    (𝟙 ((modulePullback p.hom).obj N)) 0 1 hff).2 (Abelian.Ext.mk₀ f)
  obtain ⟨b, rfl⟩ := (Abelian.Ext.mk₀_bijective N N').2 y
  refine ⟨b, ?_⟩
  simp only [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_id_comp] at hy
  rw [← hf, ← (Abelian.Ext.mk₀_bijective _ _).1 hy]
  rfl

end LanglandsSatake

end

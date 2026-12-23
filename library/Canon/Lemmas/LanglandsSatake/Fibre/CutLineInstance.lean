/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutConstantPush
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionParts
import Canon.Lemmas.LanglandsSatake.Fibre.LineParameter
import Canon.Lemmas.LanglandsSatake.Fibre.ProductCutField

/-!
# Restriction through the cut by the coordinate of a line

Let the parameters `R` be a polynomial algebra in one variable `r`. On the product of a smooth
variety `X`, of one or several dimensions, with the parameters the cut by the pullback of `r`
carries the classes of a holonomic module without `r`-torsion and with constant direct image to
the parameters bijectively to the classes of its cut.

## Main results

* `LanglandsSatake.bijective_comp_cut_of_isPullback`: on any product with the parameters.
* `LanglandsSatake.bijective_comp_cut_parameterFunction`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement Abelian DerivedCategory MvPolynomial

namespace LanglandsSatake

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  (e : MvPolynomial (Fin 1) k ≃ₐ[k] R)

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w'} k} (I : HolonomicInputs P)

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A product with the parameters is the product of varieties, over the parameters. -/
theorem exists_iso_prodVariety {V T : SmoothVariety k} {q : T ⟶ V} {π : T ⟶ parameterVariety k R}
    (H : IsPullback (toSchemeHom q) (toSchemeHom π) (toSchemeHom (toPoint V))
      (toSchemeHom (toPoint (parameterVariety k R)))) :
    ∃ σ : prodVariety V (parameterVariety k R) ≅ T,
      σ.hom ≫ π = prodVarietySnd V (parameterVariety k R) := by
  have h := isPullback_prodVariety V (parameterVariety k R)
  refine ⟨(smoothSeparated k).isoMk (Over.isoMk (h.isoIsPullback _ _ H) ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.isoIsPullback_hom_snd _ _ H))⟩
  rw [← Over.w π.hom, ← Over.w (prodVarietySnd V (parameterVariety k R)).hom]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (parameterVariety k R).obj.hom) (h.isoIsPullback_hom_snd _ _ H))

omit [Algebra.Smooth k R] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include e in
/-- The rational points of the line of parameters are separated by its coordinate. -/
theorem algHom_eq_of_coordinate {φ φ' : R →ₐ[k] k} (h : φ' (e (X 0)) = φ (e (X 0))) : φ' = φ := by
  have h' : φ'.comp e.toAlgHom = φ.comp e.toAlgHom := MvPolynomial.algHom_ext fun i => by
    rw [Subsingleton.elim i 0]
    exact h
  exact AlgHom.ext fun a => by simpa using DFunLike.congr_fun h' (e.symm a)

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A rational point of the parameters where a function vanishes is not where it is invertible. -/
theorem preimage_rationalPoint_basicOpen (φ : R →ₐ[k] k) {r : R} (h0 : φ r = 0) :
    toSchemeHom (X := point) (Y := parameterVariety k R)
      (ObjectProperty.homMk (toBaseOver _ ≫ baseMap k φ)) ⁻¹ᵁ
        (parameterVariety k R).obj.left.basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = ⊥ := by
  ext z
  refine iff_of_false (fun hz => ?_) (fun h => h)
  exact (SetLike.ext_iff.1 (basicOpen_eq_of_affine (R := CommRingCat.of R) r) _).1 hz (by
    change φ r ∈ ((toBaseOver (point (k := k)).obj).left z).asIdeal
    rw [h0]
    exact Submodule.zero_mem _)

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include e in
/-- The only rational point where the coordinate vanishes is its zero. -/
theorem eq_rationalPoint_of_notMem_basicOpen (φ : R →ₐ[k] k) (h0 : φ (e (X 0)) = 0)
    (y : point ⟶ parameterVariety k R)
    (hy : pointImage y ∉ (parameterVariety k R).obj.left.basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (e (X 0)))) :
    y = ObjectProperty.homMk (toBaseOver _ ≫ baseMap k φ) := by
  obtain ⟨φ', hφ'⟩ := exists_algHom_of_point (Z := (point (k := k)).obj)
    (x := (𝟙 _ : Spec (CommRingCat.of k) ⟶ (point (k := k)).obj.left)) (K := R)
    ((Category.id_comp _).trans (Spec.map_id (CommRingCat.of k)).symm) y.hom
  replace hφ' := (Category.id_comp _).symm.trans hφ'
  obtain rfl : φ' = φ := algHom_eq_of_coordinate e (by
    rw [h0]
    by_contra h
    refine hy ((SetLike.ext_iff.1 (basicOpen_eq_of_affine (R := CommRingCat.of R) (e (X 0)))
      _).2 ?_)
    refine Eq.subst (motive := fun z => z ∈ PrimeSpectrum.basicOpen (e (X 0)))
      (congrArg (fun f : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) =>
        f (default : PrimeSpectrum k)) hφ').symm ?_
    intro hm
    exact h (by simpa [Ideal.eq_bot_of_prime (default : PrimeSpectrum k).asIdeal] using
      (show φ' (e (X 0)) ∈ (default : PrimeSpectrum k).asIdeal from hm)))
  exact ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (hφ'.trans (Category.id_comp _).symm))

section Product

attribute [local instance] sectionsAlgebra

variable {V T : SmoothVariety k} [Smooth V.obj.hom] [Smooth T.obj.hom]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))]
  {q : T ⟶ V} {π : T ⟶ parameterVariety k R}
  (H : IsPullback (toSchemeHom q) (toSchemeHom π) (toSchemeHom (toPoint V))
    (toSchemeHom (toPoint (parameterVariety k R))))

include I H in
/-- **Restriction through the cut by the coordinate of the parameters is bijective** on any product
with the parameters, on the classes of a module with constant direct image. -/
theorem bijective_comp_cut_of_isPullback (φ : R →ₐ[k] k) (h0 : φ (e (X 0)) = 0)
    {s : Γ(T.obj.left, ⊤)}
    (hs : s = π.hom.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (e (X 0))))
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K)
    [Mono ((localisationUnit s).app K)]
    (hKc : constantObjects I.operations (parameterVariety k R) ((I.operations.push π).obj
      ⟨(singleFunctor _ 0).obj K, holonomicComplexes_single _ hK⟩))
    (m : ℕ) : Function.Bijective fun x : Ext.{w} (structureModule T.obj) K m =>
        x.comp (cut s K) rfl := by
  have : SmoothOfRelativeDimension 1 (parameterVariety k R).obj.hom :=
    smoothOfRelativeDimension_of_algEquiv e
  obtain ⟨hff⟩ := nonempty_fullyFaithful_holPull_toPoint_parameterVariety e P
  have : (I.operations.pull (toPoint (parameterVariety k R))).Full := hff.full
  have : (I.operations.pull (toPoint (parameterVariety k R))).Faithful := hff.faithful
  obtain ⟨σ, hσ⟩ := exists_iso_prodVariety H
  let j (n : PartIndex V) := dimensionPartMap V (parameterVariety k R) n ≫ σ.hom
  have : IsIso (toSchemeHom σ.hom) :=
    inferInstanceAs (IsIso ((Over.forget _).map ((smoothSeparated k).ι.map σ.hom)))
  have hj (n : PartIndex V) :
      j n ≫ π = prodVarietySnd (dimensionPart V n.1) (parameterVariety k R) := by
    rw [Category.assoc, hσ]
    exact dimensionPartMap_snd _ _ _
  have (n : PartIndex V) : SmoothOfRelativeDimension n.1 (j n ≫ π).hom.left := by
    rw [hj]
    exact smoothOfRelativeDimension_prodVarietySnd _ (parameterVariety k R) n
  have (n : PartIndex V) : IsOpenImmersion (toSchemeHom (j n)) :=
    inferInstanceAs (IsOpenImmersion (toSchemeHom (dimensionPartMap V _ n.1) ≫ toSchemeHom σ.hom))
  have hr (n : PartIndex V) : (toSchemeHom (j n)).opensRange = toSchemeHom σ.hom ''ᵁ
      (toSchemeHom (dimensionPartMap V (parameterVariety k R) n)).opensRange :=
    Scheme.Hom.opensRange_comp _ _
  have hs' : T.obj.left.basicOpen s = toSchemeHom π ⁻¹ᵁ (parameterVariety k R).obj.left.basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (e (X 0))) := by
    subst hs
    exact (Scheme.preimage_basicOpen_top _ _).symm
  subst hs
  exact bijective_comp_cut_of_constant_push.{w, w'} I π
    (ObjectProperty.homMk (toBaseOver _ ≫ baseMap k φ)) (preimage_rationalPoint_basicOpen φ h0)
    (eq_rationalPoint_of_notMem_basicOpen e φ h0) hs' j
    (fun n n' h => by
      change (toSchemeHom (j n)).opensRange ⊓ (toSchemeHom (j n')).opensRange = ⊥
      rw [hr, hr]
      exact Opens.ext ((Set.image_inter (toSchemeHom σ.hom).isOpenEmbedding.injective).symm.trans
        ((congrArg (fun U : (prodVariety V (parameterVariety k R)).obj.left.Opens =>
            toSchemeHom σ.hom '' (U : Set (prodVariety V (parameterVariety k R)).obj.left))
          (pairwise_disjoint_dimensionPartMap V (parameterVariety k R) h)).trans
            (Set.image_empty _))))
    (by
      simp only [hr]
      rw [← Scheme.Hom.image_iSup, iSup_opensRange_dimensionPartMap,
        Scheme.Hom.image_top_eq_opensRange]
      exact Scheme.Hom.opensRange_of_isIso _)
    (fun n => n.1) (fun n => pointSlice _ _)
    (fun n => by rw [hj]; exact isPullback_pointSlice _ _)
    (fun x => Or.inr <| by
      obtain ⟨U, v, hx, hv, hv1⟩ := exists_vectorField_apply_eq_one_snd H
        (isAffineOpen_top (Spec (CommRingCat.of R)))
        (.ofMvPolynomial (e.trans (baseSectionsEquiv k R))) x
      exact ⟨U, v, hx, hv, hv1⟩) hK hKc m

end Product

omit [Algebra.Smooth k R] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Bijectivity of a cut passes to an equal space. The equality is used, as the categories of
complexes behind the classes are dear to compare. -/
theorem bijective_comp_cut_of_eq {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (h : X = Y)
    {s : Γ(X.left, ⊤)} {s' : Γ(Y.left, ⊤)} (hs : HEq s s')
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hK : HEq K K') (m : ℕ)
    [Mono ((localisationUnit s').app K')]
    (H : ∀ (_ : HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X)))
      (_ : Mono ((localisationUnit s).app K)),
      Function.Bijective fun x : Ext.{w} (structureModule X) K m => x.comp (cut s K) rfl) :
    Function.Bijective fun x : Ext.{w} (structureModule Y) K' m => x.comp (cut s' K') rfl := by
  subst h
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hK
  exact H ‹_› ‹_›

variable (V : SmoothVariety k) [Smooth V.obj.hom] [Smooth (V.obj ⨯ baseOver k R).hom]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (V.obj ⨯ baseOver k R)))]

include I in
/-- **Restriction through the cut by the coordinate of the parameters is bijective** on the classes
of a module with constant direct image. -/
theorem bijective_comp_cut_parameterFunction (φ : R →ₐ[k] k) (h0 : φ (e (X 0)) = 0)
    {K : SheafOfModules.{u} (differentialOperatorSheaf (V.obj ⨯ baseOver k R))}
    (hK : IsHolonomicDModule K)
    [Mono ((localisationUnit (parameterFunction V.obj (e (X 0)))).app K)]
    (hKc : haveI : Smooth (prodVariety V (parameterVariety k R)).obj.hom := ‹_›
      constantObjects I.operations (parameterVariety k R)
      ((I.operations.push (prodVarietySnd V (parameterVariety k R))).obj
        ⟨(singleFunctor (SheafOfModules.{u}
            (differentialOperatorSheaf (prodVariety V (parameterVariety k R)).obj)) 0).obj K,
          holonomicComplexes_single _ hK⟩))
    (m : ℕ) : Function.Bijective fun x : Ext.{w} (structureModule (V.obj ⨯ baseOver k R)) K m =>
        x.comp (cut (parameterFunction V.obj (e (X 0))) K) rfl := by
  have : Smooth (prodVariety V (parameterVariety k R)).obj.hom :=
    ‹Smooth (V.obj ⨯ baseOver k R).hom›
  refine bijective_comp_cut_of_eq (Y := V.obj ⨯ baseOver k R)
    (X := (prodVariety V (parameterVariety k R)).obj) rfl
    (s := parameterFunction V.obj (e (X 0))) HEq.rfl (K := K) HEq.rfl m ?_
  intro _ _
  exact bijective_comp_cut_of_isPullback.{w, w'} e I
    (isPullback_prodVariety V (parameterVariety k R)) φ h0
    (s := parameterFunction V.obj (e (X 0))) rfl hK hKc m

end LanglandsSatake

end

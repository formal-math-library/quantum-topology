/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LatticeLevelZero
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.LanglandsSatake.Fibre.LinePointFibre
import Canon.Lemmas.LanglandsSatake.Fibre.ProductMember
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionCut
import Canon.Lemmas.LanglandsSatake.Fibre.SwapModule

/-!
# The fibre at the origin of the module of the product

On windows times the line the module of the family of a pair has at the origin the member of the
product.  Along the retraction onto the graphs of level zero, the projection followed by the
inverse of the lattice of a graph, this gives the fibre of the product on the window: the slice
of the retraction, with bijective Gysin maps, and a class through which all classes pass
bijectively where they do through the cut at the origin.

## Main results

* `LanglandsSatake.exact_sliceImage_fst_comp`
* `LanglandsSatake.bijective_comp_cut_modulePullback_fst_comp`
* `LanglandsSatake.bijective_gysinClass_fst_comp`
* `LanglandsSatake.nonempty_cutTarget_iso_sliceImage_fst_comp`
* `LanglandsSatake.nonempty_cutTarget_product_iso`
* `LanglandsSatake.bijective_gysinClass_productSlice`
* `LanglandsSatake.exists_productFibreClass`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  MonoidalCategory ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open scoped Polynomial
open Polynomial (X C)

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_baseOver smooth_line

/-- Following by a cut is bijective on a module where it is on an isomorphic one. -/
theorem bijective_comp_cut_of_iso {k : Type u} [Field k] [CharZero k]
    {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] (s : Γ(Z.left, ⊤))
    {O K K' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (e : K' ≅ K) {m : ℕ}
    (h : Function.Bijective fun x : Ext.{u} O K' m => x.comp (cut s K') rfl) :
    Function.Bijective fun x : Ext.{u} O K m => x.comp (cut s K) rfl := by
  let E₀ : Ext.{u} O K m ≃ Ext.{u} O K' m :=
    { toFun := fun y => y.comp (Ext.mk₀ e.inv) (add_zero m)
      invFun := fun y => y.comp (Ext.mk₀ e.hom) (add_zero m)
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  let E₁ : Ext.{u} O ((cutTarget s).obj K') (m + 1) ≃ Ext.{u} O ((cutTarget s).obj K) (m + 1) :=
    { toFun := fun y => y.comp (Ext.mk₀ ((cutTarget s).map e.hom)) (add_zero _)
      invFun := fun y => y.comp (Ext.mk₀ ((cutTarget s).map e.inv)) (add_zero _)
      left_inv := fun y => by simp [← Functor.map_comp]
      right_inv := fun y => by simp [← Functor.map_comp] }
  refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_))
    (E₁.bijective.comp (h.comp E₀.bijective))
  change ((x.comp (Ext.mk₀ e.inv) (add_zero m)).comp (cut s K') rfl).comp
    (Ext.mk₀ ((cutTarget s).map e.hom)) (add_zero _) = _
  rw [Ext.comp_assoc_of_third_deg_zero, ← cut_naturality, Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ e.inv), Ext.mk₀_comp_mk₀, e.inv_hom_id,
    Ext.mk₀_id_comp]

/-- Following by a cut and an isomorphism is bijective where following by the cut is. -/
theorem bijective_comp_cut_comp_iso {k : Type u} [Field k] [CharZero k]
    {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] (s : Γ(Z.left, ⊤))
    {O K D : SheafOfModules.{u} (differentialOperatorSheaf Z)} (θ : (cutTarget s).obj K ≅ D) {m : ℕ}
    (h : Function.Bijective fun x : Ext.{u} O K m => x.comp (cut s K) rfl) :
    Function.Bijective fun x : Ext.{u} O K m =>
      x.comp ((cut s K).comp (Ext.mk₀ θ.hom) (add_zero 1)) rfl :=
  bijective_comp_cutClass_iso (shortExact_localisationSequence s) (cutProjection s) θ h

/-- Gysin maps of the class of a slice are bijective on a space equal to a product with the
line. -/
theorem bijective_gysinClass_point_of_cut {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Z V : SmoothVariety k} {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom]
    [Smooth V.obj.hom] (hT : Z.obj = T) {p : Z ⟶ V} {p' : T ⟶ V.obj} (hp : p.hom ≍ p')
    {q : Z ⟶ affineLineVariety}
    (H : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint affineLineVariety))
      (toSchemeHom (toPoint V)))
    (s : Γ(T.left, ⊤)) [(sliceImage p' s).Additive] [PreservesFiniteLimits (sliceImage p' s)]
    [PreservesFiniteColimits (sliceImage p' s)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hM : IsHolonomicDModule M)
    (hcut : ∀ m, Function.Bijective fun x : Ext.{u} (structureModule T)
      ((modulePullback p').obj M) m => x.comp (cut s _) rfl) (m : ℕ) :
    Function.Bijective (gysinClass (sliceImage p' s) (sliceClass p' s) (N := M) (m := m) rfl) := by
  subst hT
  cases hp
  exact bijective_gysinClass_point (p := p) H s hM hcut m

/-- Gysin maps of the class of a slice are bijective along a map to an equal space. -/
theorem bijective_gysinClass_of_eq {k : Type u} [Field k] [CharZero k]
    {Z Y Y' : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth Y.hom] [Smooth Y'.hom]
    (hY : Y = Y') {p : Z ⟶ Y} {p' : Z ⟶ Y'} (hp : p ≍ p') (s : Γ(Z.left, ⊤))
    [(sliceImage p' s).Additive] [PreservesFiniteLimits (sliceImage p' s)]
    [PreservesFiniteColimits (sliceImage p' s)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hM : M ≍ M') (m : ℕ)
    (h : ∀ (_ : (sliceImage p s).Additive) (_ : PreservesFiniteLimits (sliceImage p s))
      (_ : PreservesFiniteColimits (sliceImage p s)),
      Function.Bijective (gysinClass (sliceImage p s) (sliceClass p s) (N := M) (m := m) rfl)) :
    Function.Bijective (gysinClass (sliceImage p' s) (sliceClass p' s) (N := M') (m := m) rfl) := by
  subst hY
  cases hp
  cases hM
  exact h ‹_› ‹_› ‹_›

/-- A comparison with the slice of an inverse image is one with the slice of the composite. -/
theorem nonempty_sliceImage_comp_iso {k : Type u} [Field k] [CharZero k]
    {Z Y Y' : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth Y.hom] [Smooth Y'.hom]
    {p : Z ⟶ Y} (r : Y ⟶ Y') (s : Γ(Z.left, ⊤))
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {N₀ : SheafOfModules.{u} (differentialOperatorSheaf Y)} (eN : (modulePullback r).obj M ≅ N₀)
    {D : SheafOfModules.{u} (differentialOperatorSheaf Z)} (θ : D ≅ (sliceImage p s).obj N₀) :
    Nonempty (D ≅ (sliceImage (p ≫ r) s).obj M) := by
  let q : (modulePullback p).obj N₀ ≅ (modulePullback (p ≫ r)).obj M :=
    (modulePullback p).mapIso eN.symm ≪≫ ((transferPullbackCompareIso p r rfl).app M).symm
  let d : (sliceImage p s).obj N₀ ≅ (cutTarget s).obj ((modulePullback p).obj N₀) := Iso.refl _
  let d' : (cutTarget s).obj ((modulePullback (p ≫ r)).obj M) ≅ (sliceImage (p ≫ r) s).obj M :=
    Iso.refl _
  exact ⟨θ ≪≫ d ≪≫ (cutTarget s).mapIso q ≪≫ d'⟩

/-- A comparison of a cut with a slice on an equal space. -/
theorem nonempty_cutTarget_iso_sliceImage_of_eq {k : Type u} [Field k] [CharZero k]
    {Z T Y : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth T.hom] [Smooth Y.hom]
    (hT : Z = T) {p : Z ⟶ Y} {p' : T ⟶ Y} (hp : p ≍ p') {s : Γ(Z.left, ⊤)} {s' : Γ(T.left, ⊤)}
    (hs : s ≍ s') {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {L' : SheafOfModules.{u} (differentialOperatorSheaf T)} (hL : L ≍ L')
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (θ : (cutTarget s).obj L ≅ (sliceImage p s).obj M) :
    Nonempty ((cutTarget s').obj L' ≅ (sliceImage p' s').obj M) := by
  subst hT
  cases hp
  cases hs
  cases hL
  exact ⟨θ⟩

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (W : SmoothVariety k) [Smooth W.obj.hom] [Smooth (W.obj ⨯ baseOver k k[X]).hom]
  {V : SmoothVariety k} [Smooth V.obj.hom] (r : W ⟶ V) [IsIso r]

omit [IsAlgClosed k] in
/-- Slices along the projection followed by an isomorphism are exact. -/
theorem exact_sliceImage_fst_comp (t : k[X]) :
    let J := sliceImage ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)
      (parameterFunction W.obj t)
    PreservesFiniteLimits J ∧ PreservesFiniteColimits J ∧ J.Additive ∧ J.Linear k := by
  have : Smooth r.hom.left := smooth_left_of_isIso r.hom
  have := preservesFiniteLimits_transferPullback r.hom
  have := preservesFiniteColimits_transferPullback r.hom
  have : (modulePullback r.hom).Linear k := linear_transferPullback r.hom
  have : Smooth (prodVariety W (parameterVariety k k[X])).obj.hom :=
    (prodVariety W (parameterVariety k k[X])).property.1
  obtain ⟨hl, hr, ha, hlin⟩ := exact_sliceImage_parameterFunction W t
  let J₀ := sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) (parameterFunction W.obj t)
  have : PreservesFiniteLimits J₀ := hl
  have : PreservesFiniteColimits J₀ := hr
  have : J₀.Additive := ha
  have : J₀.Linear k := hlin
  let e : modulePullback r.hom ⋙ J₀ ≅ sliceImage
      ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom) (parameterFunction W.obj t) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (transferPullbackCompareIso (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) r.hom rfl).symm _
  have : PreservesFiniteLimits (modulePullback r.hom ⋙ J₀) :=
    comp_preservesFiniteLimits _ _
  exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e,
    Functor.additive_of_iso e, Functor.linear_of_iso k e⟩

variable {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hM : IsHolonomicDModule M)

include hM in
/-- **Following by the cut at the origin is bijective** on the classes of an inverse image along
the projection followed by an isomorphism. -/
theorem bijective_comp_cut_modulePullback_fst_comp (m : ℕ) :
    Function.Bijective fun x : Ext.{u} (structureModule (W.obj ⨯ baseOver k k[X]))
      ((modulePullback ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)).obj M) m =>
        x.comp (cut (parameterFunction W.obj (X : k[X])) _) rfl := by
  have : Smooth r.hom.left := smooth_left_of_isIso r.hom
  have key : ∀ t : k[X], X - C (0 : k) = t → Function.Bijective
      fun x : Ext.{u} (structureModule (W.obj ⨯ baseOver k k[X]))
        ((modulePullback (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _)).obj
          ((modulePullback r.hom).obj M)) m => x.comp (cut (parameterFunction W.obj t) _) rfl := by
    rintro _ rfl
    exact bijective_comp_cut_modulePullback_fst W 0
      (isHolonomicDModule_transferPullback r.hom hM) m
  exact bijective_comp_cut_of_iso (parameterFunction W.obj (X : k[X]))
    ((transferPullbackCompareIso (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) r.hom rfl).app M).symm
    (key X (by simp))

include hM in
/-- The Gysin maps of the class of the slice are bijective. -/
theorem bijective_gysinClass_fst_comp
    [(sliceImage ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)
      (parameterFunction W.obj (X : k[X]))).Additive]
    [PreservesFiniteLimits (sliceImage ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)
      (parameterFunction W.obj (X : k[X])))]
    [PreservesFiniteColimits (sliceImage ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)
      (parameterFunction W.obj (X : k[X])))] (m : ℕ) :
    Function.Bijective (gysinClass (sliceImage ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)
      (parameterFunction W.obj (X : k[X])))
        (sliceClass ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)
          (parameterFunction W.obj (X : k[X]))) (N := M) (m := m) rfl) := by
  have : Smooth (prodVariety W (parameterVariety k k[X])).obj.hom :=
    (prodVariety W (parameterVariety k k[X])).property.1
  obtain ⟨q, H⟩ := exists_isPullback_polynomialLine (k := k) W
  have H' : IsPullback (toSchemeHom q)
      (toSchemeHom (prodVarietyFst W (parameterVariety k k[X]) ≫ r))
      (toSchemeHom (toPoint affineLineVariety)) (toSchemeHom (toPoint V)) :=
    H.of_iso (Iso.refl _) (Iso.refl _)
      ((Over.forget _).mapIso ((smoothSeparated k).ι.mapIso (asIso r))) (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans
        (congrArg toSchemeHom (hom_ext_point (toPoint _) (r ≫ toPoint V))))
  exact bijective_gysinClass_point_of_cut (T := W.obj ⨯ baseOver k k[X])
    (p := prodVarietyFst W (parameterVariety k k[X]) ≫ r)
    (p' := (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom) rfl HEq.rfl H'
    (parameterFunction W.obj (X : k[X])) hM (bijective_comp_cut_modulePullback_fst_comp W r hM) m

include hM in
/-- **The cut of a module is the slice of its fibre at the origin.** -/
theorem nonempty_cutTarget_iso_sliceImage_fst_comp
    {L : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ baseOver k k[X]))}
    (hL : IsHolonomicDModule L)
    {N₀ : SheafOfModules.{u} (differentialOperatorSheaf W.obj)}
    (eN : (modulePullback r.hom).obj M ≅ N₀) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    haveI : Smooth (prodVariety W (parameterVariety k k[X])).obj.hom :=
      ‹Smooth (W.obj ⨯ baseOver k k[X]).hom›
    ((shriekPullback (originSlice W).hom).obj ((singleFunctor _ 0).obj L) ≅
        (singleFunctor _ (1 : ℤ)).obj N₀) →
      Nonempty ((cutTarget (parameterFunction W.obj (X : k[X]))).obj L ≅
        (sliceImage ((prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)
          (parameterFunction W.obj (X : k[X]))).obj M) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  intro e
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  let φ : k[X] →ₐ[k] k := Polynomial.aeval (0 : k)
  have h0 : φ X = 0 := by simp [φ]
  have huniq : ∀ φ' : k[X] →ₐ[k] k, φ' X = 0 → φ' = φ := fun φ' h =>
    Polynomial.algHom_ext (by simpa [φ] using h)
  have : Smooth (prodVariety W (parameterVariety k k[X])).obj.hom :=
    (prodVariety W (parameterVariety k k[X])).property.1
  have : IsClosedImmersion (toSchemeHom (originSlice W)) := isClosedImmersion_rationalSlice φ _
  have : SmoothOfRelativeDimension 1
      (toSchemeHom (prodVarietyFst W (parameterVariety k k[X]))) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_prodVariety W _).flip (smoothOfRelativeDimension_line k)
  have : Smooth r.hom.left := smooth_left_of_isIso r.hom
  have hN₀ : IsHolonomicDModule N₀ :=
    IsHolonomicDModule.prop_of_iso eN (isHolonomicDModule_transferPullback r.hom hM)
  obtain ⟨θ⟩ := nonempty_cutTarget_iso_sliceImage I (originSlice W)
    (parameterFunction W.obj (X : k[X])) (preimage_rationalSlice_basicOpen φ h0 W.obj)
    (exists_comp_rationalSlice_eq φ huniq W) (prodVarietyFst W _) (originSlice_fst W) hL hN₀ e
  obtain ⟨θ'⟩ := nonempty_sliceImage_comp_iso
    (p := (prodVarietyFst W (parameterVariety k k[X])).hom)
    r.hom (parameterFunction W.obj (X : k[X])) eN θ
  exact nonempty_cutTarget_iso_sliceImage_of_eq
    (Z := (prodVariety W (parameterVariety k k[X])).obj) (T := W.obj ⨯ baseOver k k[X])
    (p := (prodVarietyFst W (parameterVariety k k[X])).hom ≫ r.hom)
    (p' := (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom) rfl HEq.rfl HEq.rfl HEq.rfl θ'

end Generic

section Product

attribute [local instance] smooth_graphAmbient smooth_latticeAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_ambientPair smooth_graph_prod_lattice
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (ρ : MatrixRealisation k H) (B : HopfAlgebra.BorelTorus k H Λ) {a b : ℕ}

/-- The inverse of the lattice of a graph of level zero. -/
abbrev inverseLattice (b : ℕ) : ρ.latticeAmbient b k ⟶ graphAmbient ρ 0 b :=
  (@inv _ _ (graphAmbient ρ 0 b) (ρ.latticeAmbient b k)
    (graphLattice ρ 0 b) (isIso_graphLattice_zero ρ b))

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
theorem isIso_inverseLattice (b : ℕ) :
    IsIso (ObjectProperty.homMk (inverseLattice ρ b) :
      ambientVariety ρ b ⟶ graphVariety ρ 0 b) := by
  have := isIso_graphLattice_zero ρ b
  exact ⟨⟨ObjectProperty.homMk (graphLattice ρ 0 b),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id (graphLattice ρ 0 b)),
    ObjectProperty.hom_ext _ (IsIso.hom_inv_id (graphLattice ρ 0 b))⟩⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The module on the window of level zero read on the windows. -/
theorem nonempty_pullback_inverseLattice_windowObj_iso {T : ρ.SatakeCategory B}
    (hT : satakeLevel ρ B T ≤ b) :
    Nonempty ((modulePullback (inverseLattice ρ b)).obj (windowObj ρ B T 0 b) ≅
      StableSystem.obj T.obj b) := by
  have hq := isIso_graphLattice_zero ρ b
  have hw := windowModules_member (ρ := ρ) (P := B) (Nat.zero_le b) hT
  let P₀ : ObjectProperty
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
    fun M => IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  obtain ⟨e⟩ := nonempty_graphLift_zero_iso ρ b P₀ fun _ h => h
  let t : P₀.FullSubcategory := ⟨StableSystem.obj T.obj b, hw.2.1.isZeroOn_compl⟩
  let i : (modulePullback (inv (graphLattice ρ 0 b))).obj
      ((modulePullback (graphLattice ρ 0 b)).obj t.obj) ≅ t.obj :=
    ((transferPullbackCompareIso (inv (graphLattice ρ 0 b)) (graphLattice ρ 0 b)
      (IsIso.inv_hom_id _)).app t.obj).symm ≪≫
      (sheafTensorTransferIdIso (ρ.latticeAmbient b k)).app t.obj
  exact ⟨(modulePullback (inv (graphLattice ρ 0 b))).mapIso (e.app t) ≪≫ i⟩

variable [MonoidalCategory (ρ.SatakeCategory B)]
  (ψ : ∀ (A C : ρ.SatakeCategory B) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ C).obj c))) (liftPair ρ B A C a b c) n)

include hG in
/-- **The cut at the origin of the module of the family is the slice of the product.** -/
theorem nonempty_cutTarget_product_iso (A C : ρ.SatakeCategory B)
    (huniv : IsUniversalFromZero ψ A C a b)
    {L : SheafOfModules.{u} (differentialOperatorSheaf
      ((ambientVariety ρ b).obj ⨯ baseOver k k[X]))} (hL : IsHolonomicDModule L) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    haveI : Smooth (prodVariety (ambientVariety ρ b) (parameterVariety k k[X])).obj.hom :=
      smooth_latticeAmbient_baseOver ρ b
    haveI : Smooth (graphVariety ρ 0 b).obj.hom := smooth_graphAmbient ρ 0 b
    ∀ (P : HolonomicPreservation.{u + 1} k)
      (E : Hol.{u + 1} (prodVariety (graphVariety ρ a b) (ambientVariety ρ a)))
      (_ : E.obj ≅ (singleFunctor _ 0).obj (((externalProduct (graphAmbient ρ a b)
        (ρ.latticeAmbient a k)).obj (windowObj ρ B A a b)).obj (StableSystem.obj C.obj a)))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
      (_ : ((P.holPush (pairSnd ρ b b)).obj (pushHomology (P := P)
        (ObjectProperty.homMk (graphPair ρ a b) :
          prodVariety (graphVariety ρ a b) (ambientVariety ρ a) ⟶ ambientPair ρ b b) E
        (-(jetsDimension k H (2 * a) : ℤ)))).obj ≅ (singleFunctor _ 0).obj N₀)
      (_ : (shriekPullback (originSlice (ambientVariety ρ b)).hom).obj
        ((singleFunctor _ 0).obj L) ≅ (singleFunctor _ (1 : ℤ)).obj N₀),
      Nonempty ((cutTarget (parameterFunction (ambientVariety ρ b).obj (X : k[X]))).obj L ≅
        (sliceImage ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫
          (inverseLattice ρ b)) (parameterFunction (ambientVariety ρ b).obj (X : k[X]))).obj
            (windowObj ρ B (A ⊗ C) 0 b)) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  intro P E eE N₀ eN e
  have : Smooth (graphVariety ρ 0 b).obj.hom := smooth_graphAmbient ρ 0 b
  have := isIso_inverseLattice ρ b
  have hT : satakeLevel ρ B (A ⊗ C) ≤ b := huniv.level_tensor
  obtain ⟨i₁⟩ := nonempty_member_iso_of_pairFibre hG ρ B ψ A C huniv P E eE N₀ eN
  obtain ⟨i₂⟩ := nonempty_pullback_inverseLattice_windowObj_iso ρ B hT
  exact nonempty_cutTarget_iso_sliceImage_fst_comp (ambientVariety ρ b)
    (ObjectProperty.homMk (inverseLattice ρ b) : ambientVariety ρ b ⟶ graphVariety ρ 0 b)
    (isHolonomicDModule_graphLift ρ
      (windowModules_member (ρ := ρ) (P := B) (Nat.zero_le b) hT).1.1)
    hL (i₂ ≪≫ i₁.symm) e

omit [ConnectedSpace (PrimeSpectrum H)] [MonoidalCategory (ρ.SatakeCategory B)] in
/-- The Gysin maps of the slice at a module of a window of level zero are bijective. -/
theorem bijective_gysinClass_productSlice [ha : (sliceImage
      ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
      (parameterFunction (ambientVariety ρ b).obj (X : k[X]))).Additive]
    [hl : PreservesFiniteLimits (sliceImage
      ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
      (parameterFunction (ambientVariety ρ b).obj (X : k[X])))]
    [hr : PreservesFiniteColimits (sliceImage
      ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
      (parameterFunction (ambientVariety ρ b).obj (X : k[X])))]
    {T : ρ.SatakeCategory B} (hT : satakeLevel ρ B T ≤ b) (m : ℕ) :
    Function.Bijective (gysinClass (sliceImage
      ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
      (parameterFunction (ambientVariety ρ b).obj (X : k[X])))
      (sliceClass ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫
        inverseLattice ρ b) (parameterFunction (ambientVariety ρ b).obj (X : k[X])))
      (N := windowObj ρ B T 0 b) (m := m) rfl) := by
  have : Smooth (graphVariety ρ 0 b).obj.hom := smooth_graphAmbient ρ 0 b
  have := isIso_inverseLattice ρ b
  have hM := isHolonomicDModule_graphLift ρ (a := 0)
    (windowModules_member (ρ := ρ) (P := B) (Nat.zero_le b) hT).1.1
  let r : ambientVariety ρ b ⟶ graphVariety ρ 0 b := ObjectProperty.homMk (inverseLattice ρ b)
  exact bijective_gysinClass_of_eq (Y := (graphVariety ρ 0 b).obj) (Y' := graphAmbient ρ 0 b)
    (p := (prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ r.hom)
    (p' := (prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
    rfl HEq.rfl (parameterFunction (ambientVariety ρ b).obj (X : k[X]))
    (M := windowObj ρ B T 0 b) HEq.rfl m
    fun _ _ _ => bijective_gysinClass_fst_comp (ambientVariety ρ b) r hM m

include hG in
/-- **The class of the fibre at the origin of the module of the product**: all classes pass
through it bijectively when they do through the cut at the origin. -/
theorem exists_productFibreClass (A C : ρ.SatakeCategory B)
    (huniv : IsUniversalFromZero ψ A C a b)
    {L : SheafOfModules.{u} (differentialOperatorSheaf
      ((ambientVariety ρ b).obj ⨯ baseOver k k[X]))} (hL : IsHolonomicDModule L)
    (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule _) L n =>
      x.comp (cut (parameterFunction (ambientVariety ρ b).obj (X : k[X])) L) rfl) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    haveI : Smooth (prodVariety (ambientVariety ρ b) (parameterVariety k k[X])).obj.hom :=
      smooth_latticeAmbient_baseOver ρ b
    ∀ (P : HolonomicPreservation.{u + 1} k)
      (E : Hol.{u + 1} (prodVariety (graphVariety ρ a b) (ambientVariety ρ a)))
      (_ : E.obj ≅ (singleFunctor _ 0).obj (((externalProduct (graphAmbient ρ a b)
        (ρ.latticeAmbient a k)).obj (windowObj ρ B A a b)).obj (StableSystem.obj C.obj a)))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
      (_ : ((P.holPush (pairSnd ρ b b)).obj (pushHomology (P := P)
        (ObjectProperty.homMk (graphPair ρ a b) :
          prodVariety (graphVariety ρ a b) (ambientVariety ρ a) ⟶ ambientPair ρ b b) E
        (-(jetsDimension k H (2 * a) : ℤ)))).obj ≅ (singleFunctor _ 0).obj N₀)
      (_ : (shriekPullback (originSlice (ambientVariety ρ b)).hom).obj
        ((singleFunctor _ 0).obj L) ≅ (singleFunctor _ (1 : ℤ)).obj N₀),
      ∃ c₁ : Ext.{u} L ((sliceImage
      ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
      (parameterFunction (ambientVariety ρ b).obj (X : k[X]))).obj
          (windowObj ρ B (A ⊗ C) 0 b)) 1,
        ∀ n, Function.Bijective fun x : Ext.{u} (structureModule _) L n =>
          x.comp c₁ rfl := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  intro P E eE N₀ eN e
  obtain ⟨θ⟩ := nonempty_cutTarget_product_iso hG ρ B ψ A C huniv hL P E eE N₀ eN e
  let t := parameterFunction (ambientVariety ρ b).obj (X : k[X])
  exact ⟨(cut t L).comp (Ext.mk₀ θ.hom) (add_zero 1), fun n =>
    bijective_comp_cut_comp_iso t θ (hcut n)⟩

end Product

end LanglandsSatake

end

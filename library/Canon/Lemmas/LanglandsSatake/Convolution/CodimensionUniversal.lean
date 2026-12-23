import Canon.Lemmas.ClassicalLanglands.DerivedTensor.DerivedHom
import Canon.Lemmas.LanglandsSatake.Convolution.ProductBounds
import Canon.Lemmas.LanglandsSatake.Convolution.ProductFamily
import Canon.Lemmas.LanglandsSatake.Convolution.RepresentingClasses
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamilyConverse
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle

/-!
# Universal families graded by codimension along squares

Universality of a family of classes among those graded by codimension does not depend on the
parts used to express it. Let `θ : a ⋙ g^* ⟶ μ^* ⋙ b` be a square of exact functors over smooth
maps, `b`
carrying the projections of the parts of relative dimension of `μ` to those of `g`, and let the
derived mate of `θ` be invertible at the shifted parts of a module `K`. Then the image of a family
`ψ` universal along `μ` among those graded by codimension is universal along `g`, and the
cohomology of `g_* (b K)` is the image under `a` of that of `μ_* K`.

## Main results

* `LanglandsSatake.bijOn_gradedPre_gradedMap_of_bijOn`
* `LanglandsSatake.nonempty_homology_directImage_of_square`
* `LanglandsSatake.bijOn_gradedPre_codimensionClasses_of_square`
-/

noncomputable section

universe e w w' v v' u u'

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands

namespace LanglandsSatake

section Image

variable {A : Type u'} [Category.{v'} A] [Abelian A] [HasDerivedCategory.{w'} A]
  {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{e} B] [HasDerivedCategory.{w} B]
  {A' : Type u'} [Category.{v'} A'] [Abelian A'] [HasDerivedCategory.{w'} A']
  {B' : Type u} [Category.{v} B'] [Abelian B'] [HasExt.{e} B'] [HasDerivedCategory.{w} B']
  {F : A ⥤ B} {G : B ⥤ A} {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F.Additive] [G.Additive]
  [F'.Additive] [G'.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint]
  (adj : F ⊣ G) (adj' : F' ⊣ G')
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : B ⥤ B'} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ F' ⟶ F ⋙ b) {κ : Type} [Fintype κ] {N : κ → B} {bN : Bicone N} (j : κ → ℤ)

/-- **The image of a universal family is universal** where the derived mate is invertible at the
shifted parts. -/
theorem bijOn_gradedPre_gradedMap_of_bijOn (hbN : bN.IsBilimit)
    (hbN' : (b.mapBicone bN).IsBilimit)
    (hθ : ∀ k, IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj (N k))⟦j k⟧)))
    [((kInjectiveDerived G).obj (⨁ fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧)).IsGE 0] {bd : ℤ}
    [((kInjectiveDerived G).obj (⨁ fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧)).IsLE bd]
    {V : A} (z : ∀ n, Abelian.Ext (F.obj V) bN.pt n) (hz : z ∈ partsClasses bN j (F.obj V))
    (h : ∀ Y, Set.BijOn (fun f : Y ⟶ V => gradedPre (F.map f) z) Set.univ
      (partsClasses bN j (F.obj Y))) (Y : A') :
    Set.BijOn (fun f : Y ⟶ a.obj V =>
        gradedPre (F'.map f) (gradedPre (θ.app V) (gradedMap b z))) Set.univ
      (partsClasses (b.mapBicone bN) j (F'.obj Y) :
        Set (∀ n, Abelian.Ext (F'.obj Y) (b.mapBicone bN).pt n)) := by
  have hiso := isIso_homology_of_bijOn F adj.mapDerivedCategory j hbN (b := bd) z hz h
  have hiso' := isIso_homology_homEquiv_productFamily adj adj' θ j z hθ hiso
  have : ((kInjectiveDerived G').obj
      (⨁ fun k => ((singleFunctor B' 0).obj ((b.obj ∘ N) k))⟦j k⟧)).IsGE 0 :=
    isGE_kInjectiveDerived_parts adj adj' θ N j hθ 0
  have : ((kInjectiveDerived G').obj
      (⨁ fun k => ((singleFunctor B' 0).obj ((b.obj ∘ N) k))⟦j k⟧)).IsLE bd :=
    isLE_kInjectiveDerived_parts adj adj' θ N j hθ bd
  exact bijOn_gradedPre_partsClasses F' adj'.mapDerivedCategory hbN' j
    (gradedPre (θ.app V) (gradedMap b z))
    (gradedPre_gradedMap_mem_partsClasses b j (θ.app V) hz) (b := bd) hiso' Y

end Image

attribute [local instance 10000] sheafToPresheaf_isRightAdjoint
  RelativeBimodule.instAdditiveSheafOfModulesOpensCarrierSheafHom
attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback HasFiniteBiproducts.of_hasFiniteProducts

/-- The images of the parts of a covering decompose the image of a module. -/
def isBilimitMapPartBicone {k : Type u} [Field k] {P U : Over (Spec (CommRingCat.of k))}
    [Smooth P.hom] [Smooth U.hom] {μ : P ⟶ U} [Fintype (PartIndex μ)] {C : Type*} [Category C]
    [Preadditive C] (b : SheafOfModules.{u} (differentialOperatorSheaf P) ⥤ C) [b.Additive]
    (hcμ : ⨆ r : PartIndex μ, relativeDimensionPart μ r.1 = ⊤)
    (K : SheafOfModules.{u} (differentialOperatorSheaf P)) :
    (b.mapBicone (partBicone (isClosed_relativeDimensionIndex μ)
      (pairwise_disjoint_relativeDimensionIndex μ) K)).IsBilimit :=
  isBilimitOfTotal _ <| by
    have h := congrArg b.map (IsBilimit.total (isBilimitPartBicone
      (isClosed_relativeDimensionIndex μ) (pairwise_disjoint_relativeDimensionIndex μ) hcμ K))
    rw [Functor.map_sum, CategoryTheory.Functor.map_id] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    exact (b.map_comp _ _).symm

/-- A functor carries a retract to the retract cut by the image of its projection. -/
private theorem nonempty_iso_of_retract {C : Type*} [Category C] {D : Type*} [Category D]
    (b : C ⥤ D) {K N : C} {N' : D} (σ : N ⟶ K) (v : K ⟶ N) (hs : σ ≫ v = 𝟙 N)
    (σ' : N' ⟶ b.obj K) (v' : b.obj K ⟶ N') (hs' : σ' ≫ v' = 𝟙 N')
    (h : b.map (v ≫ σ) = v' ≫ σ') : Nonempty (b.obj N ≅ N') :=
  ⟨{ hom := b.map σ ≫ v'
     inv := σ' ≫ b.map v
     hom_inv_id := by
      rw [Category.assoc, ← Category.assoc v', ← h, ← b.map_comp, ← b.map_comp, Category.assoc,
        hs, Category.comp_id, hs, b.map_id]
     inv_hom_id := by
      rw [Category.assoc, ← Category.assoc (b.map v), ← b.map_comp, h, Category.assoc, hs',
        Category.comp_id, hs'] }⟩

section Square

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {P U P' U' : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth U.hom] [Smooth P'.hom] [Smooth U'.hom] [CompactSpace P.left]
  {μ : P ⟶ U} [Smooth μ.left] {g : P' ⟶ U'} [Smooth g.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P'))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U'))]
  {a : SheafOfModules.{u} (differentialOperatorSheaf U) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf U')}
  [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : SheafOfModules.{u} (differentialOperatorSheaf P) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf P')}
  [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ (transferBimodule g).sheafTensorOnSheaves ⟶
    (transferBimodule μ).sheafTensorOnSheaves ⋙ b)
  (δ : ℕ) {K : SheafOfModules.{u} (differentialOperatorSheaf P)}
  (hp : ∀ r : ℤ, b.map ((clopenProjection (differentialOperatorSheaf P)
      (isClosed_relativeDimensionPart μ r)).app K) =
    (clopenProjection (differentialOperatorSheaf P')
      (isClosed_relativeDimensionPart g r)).app (b.obj K))
  (hθ : ∀ r : PartIndex μ, IsIso ((derivedMate (transferBimodule μ).sheafTensorHomAdjunction
    (transferBimodule g).sheafTensorHomAdjunction θ).app (((singleFunctor _ 0).obj ((extendFromOpen
      (relativeDimensionPart μ r.1) (differentialOperatorSheaf P)).obj K))⟦r.1 - (δ : ℤ)⟧)))

omit [IsAlgClosed k] [Smooth μ.left] [Smooth g.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P'))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U'))]
  [CompactSpace P.left] [CharZero k] in
/-- The parts of relative dimension of a given degree add up to the part of that codimension. -/
theorem sum_partBicone_eq_clopenProjection [Fintype (PartIndex μ)] (n : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : PartIndex μ => i.1 - (δ : ℤ) = n),
      (partBicone (isClosed_relativeDimensionIndex μ) (pairwise_disjoint_relativeDimensionIndex μ)
        K).π i ≫ (partBicone (isClosed_relativeDimensionIndex μ)
          (pairwise_disjoint_relativeDimensionIndex μ) K).ι i) =
      (clopenProjection (differentialOperatorSheaf P)
        (isClosed_relativeDimensionPart μ (δ + n))).app K := by
  classical
  by_cases h : relativeDimensionPart μ ((δ : ℤ) + n) = ⊥
  · rw [Finset.sum_eq_zero fun i hi => absurd h (by
      have e : i.1 = (δ : ℤ) + n := by
        have := (Finset.mem_filter.1 hi).2
        omega
      exact e ▸ i.2), clopenProjection_congr h _ (by rw [TopologicalSpace.Opens.coe_bot]
                                                     exact isClosed_empty), clopenProjection_bot]
    rfl
  · rw [Finset.sum_eq_single (⟨_, h⟩ : PartIndex μ)]
    · rfl
    · intro i hi hne
      exact absurd (Subtype.ext (show i.1 = (δ : ℤ) + n by
        have := (Finset.mem_filter.1 hi).2
        omega)) hne
    · intro hn
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by change ((δ : ℤ) + n) - δ = _; omega⟩)
        hn

omit [IsAlgClosed k] [CharZero k] [CompactSpace P.left] [Smooth μ.left] [Smooth g.left]
  [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P'))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U'))]
  [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a] in
include hp in
/-- The families graded by codimension into the image of a module are those with the degrees of
the images of its parts. -/
theorem mem_codimensionClasses_iff_mapPartBicone [Fintype (PartIndex μ)]
    (hcμ : ⨆ r : PartIndex μ, relativeDimensionPart μ r.1 = ⊤)
    {W : SheafOfModules.{u} (differentialOperatorSheaf U')}
    {x : ∀ n, Abelian.Ext ((transferBimodule g).sheafTensorOnSheaves.obj W) (b.obj K) n} :
    x ∈ codimensionClasses g δ W (b.obj K) ↔ x ∈ partsClasses
      (b.mapBicone (partBicone (isClosed_relativeDimensionIndex μ)
        (pairwise_disjoint_relativeDimensionIndex μ) K)) (fun r => r.1 - (δ : ℤ))
      ((transferBimodule g).sheafTensorOnSheaves.obj W) := by
  have h₁ := mem_codimensionClasses_iff_post (f := g) (δ := δ) (M := W) (N := b.obj K) (x := x)
  have h₂ := mem_partsClasses_iff_sum (isBilimitMapPartBicone b hcμ K)
    (fun r : PartIndex μ => r.1 - (δ : ℤ))
    (P := (transferBimodule g).sheafTensorOnSheaves.obj W) (x := x)
  refine h₁.trans (Iff.trans (forall_congr' fun n => ?_) h₂.symm)
  have e : (clopenProjection (differentialOperatorSheaf P')
      (isClosed_codimensionLocus g δ n)).app (b.obj K) =
      ∑ i ∈ Finset.univ.filter (fun i : PartIndex μ => i.1 - (δ : ℤ) = n),
        b.map ((partBicone (isClosed_relativeDimensionIndex μ)
          (pairwise_disjoint_relativeDimensionIndex μ) K).π i) ≫
        b.map ((partBicone (isClosed_relativeDimensionIndex μ)
          (pairwise_disjoint_relativeDimensionIndex μ) K).ι i) := by
    rw [clopenProjection_congr (codimensionLocus_eq_relativeDimensionPart g δ n) _
      (isClosed_relativeDimensionPart g _), ← hp, ← sum_partBicone_eq_clopenProjection δ n]
    exact (b.map_sum _ _).trans (Finset.sum_congr rfl fun i _ => b.map_comp _ _)
  rw [e]
  rfl

include hθ hp in
/-- **The cohomology of the direct image along the second map is the image of that along the
first.** -/
theorem nonempty_homology_directImage_of_square
    (hne : ∀ r, relativeDimensionPart g r ≠ ⊥ → relativeDimensionPart μ r ≠ ⊥) (i : ℤ) :
    Nonempty ((homologyFunctor _ i).obj ((directImage g).obj
        ((singleFunctor _ 0).obj (b.obj K))) ≅
      a.obj ((homologyFunctor _ i).obj ((directImage μ).obj ((singleFunctor _ 0).obj K)))) := by
  have := finite_partIndex μ
  let := Fintype.ofFinite (PartIndex μ)
  let N : PartIndex μ → SheafOfModules.{u} (differentialOperatorSheaf P) := fun r =>
    (extendFromOpen (relativeDimensionPart μ r.1) (differentialOperatorSheaf P)).obj K
  let j : PartIndex μ → ℤ := fun r => r.1 - δ
  let V : PartIndex μ → P'.left.Opens := fun r => relativeDimensionPart g r.1
  have hc : ⨆ r, V r = ⊤ := eq_top_iff.2 fun x hx => by
    obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_relativeDimensionPart g).ge hx)
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨r, hne r ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨x, hr⟩)⟩, hr⟩
  have hcμ : ⨆ r : PartIndex μ, relativeDimensionPart μ r.1 = ⊤ := eq_top_iff.2 fun x hx => by
    obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_relativeDimensionPart μ).ge hx)
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨r, (TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨x, hr⟩⟩, hr⟩
  obtain ⟨E⟩ := nonempty_kInjectiveDerived_subparts_iso g
    (fun r : PartIndex μ => isClosed_relativeDimensionPart g r.1) (r := fun r => r.1)
    (fun _ => le_rfl) (δ : ℤ) (b.obj K)
    (fun r s h => pairwise_disjoint_relativeDimensionPart g fun e => h (Subtype.ext e)) hc
  obtain ⟨E₀⟩ := nonempty_kInjectiveDerived_subparts_iso μ (isClosed_relativeDimensionIndex μ)
    (r := fun r => r.1) (fun _ => le_rfl) (δ : ℤ) K
    (pairwise_disjoint_relativeDimensionIndex μ) hcμ
  let e : ∀ r, b.obj (N r) ≅
      (extendFromOpen (V r) (differentialOperatorSheaf P')).obj (b.obj K) := fun r =>
    (nonempty_iso_of_retract b (extendFromClopenSection _ (isClosed_relativeDimensionPart μ r.1) K)
      ((extendFromOpenUnit (relativeDimensionPart μ r.1) _).app K)
      (extendFromClopenSection_unit _ (isClosed_relativeDimensionPart μ r.1) K)
      (extendFromClopenSection _ (isClosed_relativeDimensionPart g r.1) (b.obj K))
      ((extendFromOpenUnit (V r) _).app (b.obj K))
      (extendFromClopenSection_unit _ (isClosed_relativeDimensionPart g r.1) (b.obj K))
      (hp r.1)).some
  have hθ' : ∀ r, IsIso ((derivedMate (transferBimodule μ).sheafTensorHomAdjunction
      (transferBimodule g).sheafTensorHomAdjunction θ).app
        (((singleFunctor _ 0).obj (N r))⟦j r⟧)) := fun r =>
    -- through an equation, as unfolding `N` under the mate is expensive
    have e : ((singleFunctor _ 0).obj (N r))⟦j r⟧ = ((singleFunctor _ 0).obj ((extendFromOpen
      (relativeDimensionPart μ r.1) (differentialOperatorSheaf P)).obj K))⟦r.1 - (δ : ℤ)⟧ := rfl
    Eq.mpr (congrArg (fun X => IsIso ((derivedMate (transferBimodule μ).sheafTensorHomAdjunction
      (transferBimodule g).sheafTensorHomAdjunction θ).app X)) e) (hθ r)
  let R := kInjectiveDerived (transferBimodule g).sheafHom
  exact ⟨(((homologyFunctor _ 0).shiftIso (-(δ : ℤ)) (i + δ) i (by omega)).app _).symm ≪≫
    (homologyFunctor _ _).mapIso E.symm ≪≫
    (homologyFunctor _ _).mapIso (R.mapIso (biproduct.mapIso fun r =>
      (shiftFunctor _ (j r)).mapIso ((singleFunctor _ 0).mapIso (e r).symm))) ≪≫
    homologyMapDerivedPartsIso (transferBimodule μ).sheafTensorHomAdjunction
      (transferBimodule g).sheafTensorHomAdjunction θ N j hθ' (i + δ) ≪≫
    a.mapIso ((homologyFunctor _ _).mapIso E₀ ≪≫
      ((homologyFunctor _ 0).shiftIso (-(δ : ℤ)) (i + δ) i (by omega)).app _)⟩

include hθ hp in
/-- The bound below of the direct image passes along the square. -/
theorem isGE_directImage_of_square
    (hne : ∀ r, relativeDimensionPart g r ≠ ⊥ → relativeDimensionPart μ r ≠ ⊥) (m : ℤ)
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsGE m] :
    ((directImage g).obj ((singleFunctor _ 0).obj (b.obj K))).IsGE m :=
  (isGE_iff _ m).2 fun i hi =>
    (a.map_isZero (isZero_of_isGE _ m i hi)).of_iso
      (nonempty_homology_directImage_of_square θ δ hp hθ hne i).some

include hθ hp in
/-- The bound above of the direct image passes along the square. -/
theorem isLE_directImage_of_square
    (hne : ∀ r, relativeDimensionPart g r ≠ ⊥ → relativeDimensionPart μ r ≠ ⊥) (m : ℤ)
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsLE m] :
    ((directImage g).obj ((singleFunctor _ 0).obj (b.obj K))).IsLE m :=
  (isLE_iff _ m).2 fun i hi =>
    (a.map_isZero (isZero_of_isLE _ m i hi)).of_iso
      (nonempty_homology_directImage_of_square θ δ hp hθ hne i).some

include hθ hp in
/-- **Images of universal families graded by codimension are universal**: if `h ↦ μ^* h · ψ` is a
bijection onto the families graded by codimension along `μ`, so is `h ↦ g^* h · (θ · b ψ)` along
`g`. -/
theorem bijOn_gradedPre_codimensionClasses_of_square
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ : ℤ))] {bd : ℤ}
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsLE bd]
    {V : SheafOfModules.{u} (differentialOperatorSheaf U)}
    {ψ : ∀ n, Abelian.Ext ((transferBimodule μ).sheafTensorOnSheaves.obj V) K n}
    (hψ : ψ ∈ codimensionClasses μ δ V K)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V =>
      gradedPre ((transferBimodule μ).sheafTensorOnSheaves.map h) ψ) Set.univ
        (codimensionClasses μ δ W K : Set _))
    (W : SheafOfModules.{u} (differentialOperatorSheaf U')) :
    Set.BijOn (fun h : W ⟶ a.obj V =>
      gradedPre ((transferBimodule g).sheafTensorOnSheaves.map h)
        (gradedPre (θ.app V) (gradedMap b ψ))) Set.univ
      (codimensionClasses g δ W (b.obj K) : Set _) := by
  classical
  have := finite_partIndex μ
  let := Fintype.ofFinite (PartIndex μ)
  have hcμ : ⨆ r : PartIndex μ, relativeDimensionPart μ r.1 = ⊤ := eq_top_iff.2 fun x hx => by
    obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_relativeDimensionPart μ).ge hx)
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨r, (TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨x, hr⟩⟩, hr⟩
  have := isGE_kInjectiveDerived_subparts μ (isClosed_relativeDimensionIndex μ)
    (r := fun r => r.1) (fun _ => le_rfl) (δ : ℤ) K
    (pairwise_disjoint_relativeDimensionIndex μ) hcμ
  have := isLE_kInjectiveDerived_subparts μ (isClosed_relativeDimensionIndex μ)
    (r := fun r => r.1) (fun _ => le_rfl) (δ : ℤ) K
    (pairwise_disjoint_relativeDimensionIndex μ) hcμ bd
  have hset : ∀ {M : SheafOfModules.{u} (differentialOperatorSheaf U)}
      (x : ∀ n, Abelian.Ext ((transferBimodule μ).sheafTensorOnSheaves.obj M) K n),
      x ∈ codimensionClasses μ δ M K ↔ x ∈ partsClasses
        (partBicone (isClosed_relativeDimensionIndex μ) (pairwise_disjoint_relativeDimensionIndex μ)
          K) (fun r : PartIndex μ => r.1 - (δ : ℤ))
        ((transferBimodule μ).sheafTensorOnSheaves.obj M) := fun {M} x =>
    mem_codimensionClasses_iff_partsClasses (f := μ) (δ := δ) (M := M) (N := K) (x := x)
  let N : PartIndex μ → SheafOfModules.{u} (differentialOperatorSheaf P) := fun r =>
    (extendFromOpen (relativeDimensionPart μ r.1) (differentialOperatorSheaf P)).obj K
  let j : PartIndex μ → ℤ := fun r => r.1 - (δ : ℤ)
  let bN : Bicone N :=
    partBicone (isClosed_relativeDimensionIndex μ) (pairwise_disjoint_relativeDimensionIndex μ) K
  have hθ' : ∀ r, IsIso ((derivedMate (transferBimodule μ).sheafTensorHomAdjunction
      (transferBimodule g).sheafTensorHomAdjunction θ).app
        (((singleFunctor _ 0).obj (N r))⟦j r⟧)) := fun r =>
    -- through an equation, as unfolding `N` under the mate is expensive
    have e : ((singleFunctor _ 0).obj (N r))⟦j r⟧ = ((singleFunctor _ 0).obj ((extendFromOpen
      (relativeDimensionPart μ r.1) (differentialOperatorSheaf P)).obj K))⟦r.1 - (δ : ℤ)⟧ := rfl
    Eq.mpr (congrArg (fun X => IsIso ((derivedMate (transferBimodule μ).sheafTensorHomAdjunction
      (transferBimodule g).sheafTensorHomAdjunction θ).app X)) e) (hθ r)
  have hB := bijOn_gradedPre_gradedMap_of_bijOn (transferBimodule μ).sheafTensorHomAdjunction
    (transferBimodule g).sheafTensorHomAdjunction θ (N := N) (bN := bN) j
    (isBilimitPartBicone _ _ hcμ K)
    (isBilimitMapPartBicone b hcμ K) hθ' (bd := bd + δ) (V := V) ψ ((hset ψ).1 hψ)
    (fun M => ⟨fun h hh => (hset _).1 ((huniv M).mapsTo hh), (huniv M).injOn,
      fun x hx => (huniv M).surjOn ((hset x).2 hx)⟩) W
  refine ⟨fun h hh => ?_, hB.injOn, fun x hx => hB.surjOn ?_⟩
  · exact (mem_codimensionClasses_iff_mapPartBicone (g := g) δ hp hcμ).2 (hB.mapsTo hh)
  · exact (mem_codimensionClasses_iff_mapPartBicone (g := g) δ hp hcμ).1 hx

end Square

end LanglandsSatake

end

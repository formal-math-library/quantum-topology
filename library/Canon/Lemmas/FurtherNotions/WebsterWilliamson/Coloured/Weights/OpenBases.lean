import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SplitBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Restriction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SupportedIsos
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidUnique

/-!
# Bases of maps that restrict to an open substack

Let some maps from inverse images to a complex be a basis of all such maps, and let a part of them
be a basis on an open substack. Then the other coefficients determine the maps to the sections with
support in the complement of the open substack.

The powers of a Chern class are such a basis, if they are a basis of extensions on the open
substack.

## Main results

* `FurtherNotions.WebsterWilliamson.bijective_coefficient`: localisations in general.
* `FurtherNotions.WebsterWilliamson.exists_bijective_directImage`: the direct image of the sections with
  support in the complement of an open substack.
* `FurtherNotions.WebsterWilliamson.bijective_map_inclusion`: powers of Chern classes.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian Pretriangulated ZeroObject
open WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Coefficients

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {M L N : D} {i : M ⟶ L} {q : L ⟶ N}
  {δ : N ⟶ M⟦(1 : ℤ)⟧} (hT : Triangle.mk i q δ ∈ distTriang D) {U : C ⥤ D} [U.Additive]
  [U.CommShift ℤ] {J : D ⥤ E} [J.Additive] [IsIso (J.map q)]
  (hJ : ∀ {K : D} (g : K ⟶ N), J.map g = 0 → g = 0) {κ : Type} [Fintype κ] {Q : κ → C}
  {ζ : ∀ a, U.obj (Q a) ⟶ L} (hζ : IsImageBasis U ζ) (p : κ → Prop) [DecidablePred p] {X : C}
  (hX : ∀ n : ℤ, Function.Bijective fun y : ∀ a : {a // p a}, X⟦n⟧ ⟶ Q a ↦
    J.map (∑ a, U.map (y a) ≫ ζ a))

include hT hJ hX

/-- Let some elements of a basis of the maps to `L` be a basis after a localisation. Then the other
coefficients determine the maps to the kernel of the localisation. -/
theorem bijective_coefficient (n : ℤ) : Function.Bijective
    fun (f : U.obj (X⟦n⟧) ⟶ M) (a : {a // ¬ p a}) ↦ hζ.coefficient (f ≫ i) a := by
  have h₁ : i ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₂ : q ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have h₃ : J.map i = 0 := by
    rw [← cancel_mono (J.map q), ← J.map_comp, h₁, J.map_zero, zero_comp]
  have key (g : U.obj (X⟦n⟧) ⟶ L) :
      (∑ a : {a // p a}, U.map (hζ.coefficient g a) ≫ ζ a) +
        ∑ a : {a // ¬ p a}, U.map (hζ.coefficient g a) ≫ ζ a = g :=
    (Fintype.sum_subtype_add_sum_subtype p fun a ↦ U.map (hζ.coefficient g a) ≫ ζ a).trans
      (hζ.sum_coefficient g)
  have hq (n : ℤ) (g : U.obj (X⟦n⟧) ⟶ N) :
      ∃ y : ∀ a : {a // p a}, X⟦n⟧ ⟶ Q a, (∑ a, U.map (y a) ≫ ζ a) ≫ q = g := by
    obtain ⟨y, hy⟩ := (hX n).2 (J.map g ≫ inv (J.map q))
    refine ⟨y, sub_eq_zero.1 (hJ _ ?_)⟩
    rw [J.map_sub, J.map_comp, sub_eq_zero]
    exact (congrArg (· ≫ J.map q) hy).trans (by simp)
  constructor
  · intro f f' hf
    have h₃ : ∑ a : {a // ¬ p a}, U.map (hζ.coefficient (f ≫ i) a) ≫ ζ a =
        ∑ a : {a // ¬ p a}, U.map (hζ.coefficient (f' ≫ i) a) ≫ ζ a :=
      Finset.sum_congr rfl fun a _ ↦ congrArg (U.map · ≫ ζ a) (congrFun hf a)
    have h₄ : (fun a : {a // p a} ↦ hζ.coefficient (f ≫ i) a) =
        fun a : {a // p a} ↦ hζ.coefficient (f' ≫ i) a := (hX n).1 (by
      change J.map (∑ a : {a // p a}, U.map (hζ.coefficient (f ≫ i) a) ≫ ζ a) =
        J.map (∑ a : {a // p a}, U.map (hζ.coefficient (f' ≫ i) a) ≫ ζ a)
      rw [eq_sub_of_add_eq (key (f ≫ i)), eq_sub_of_add_eq (key (f' ≫ i)), h₃]
      simp_all)
    have h₅ : f ≫ i = f' ≫ i := by
      rw [← key (f ≫ i), ← key (f' ≫ i), h₃]
      exact congrArg (· + _) (Finset.sum_congr rfl fun a _ ↦ congrArg (U.map · ≫ ζ a)
        (congrFun h₄ a))
    obtain ⟨g, hg⟩ : ∃ g : (U.obj (X⟦n⟧))⟦(1 : ℤ)⟧ ⟶ N, (f - f')⟦(1 : ℤ)⟧' = g ≫ δ :=
      Triangle.coyoneda_exact₁ _ hT _ (by
        change (f - f')⟦(1 : ℤ)⟧' ≫ i⟦(1 : ℤ)⟧' = 0
        rw [← Functor.map_comp, Preadditive.sub_comp, h₅, sub_self, Functor.map_zero])
    let e : U.obj (X⟦n + 1⟧) ≅ (U.obj (X⟦n⟧))⟦(1 : ℤ)⟧ :=
      U.mapIso ((shiftFunctorAdd C n 1).app X) ≪≫ (U.commShiftIso 1).app _
    obtain ⟨y, hy⟩ := hq (n + 1) (e.hom ≫ g)
    have h₆ : g ≫ δ = 0 := by
      rw [← cancel_epi e.hom, comp_zero, ← Category.assoc, ← hy, Category.assoc, h₂, comp_zero]
    exact sub_eq_zero.1 ((shiftFunctor D (1 : ℤ)).map_injective
      ((hg.trans h₆).trans (Functor.map_zero _ _ _).symm))
  · intro z
    let g : U.obj (X⟦n⟧) ⟶ L := ∑ a : {a // ¬ p a}, U.map (z a) ≫ ζ a
    obtain ⟨y, hy⟩ := hq n (g ≫ q)
    obtain ⟨f, hf⟩ : ∃ f : U.obj (X⟦n⟧) ⟶ M, g - ∑ a : {a // p a}, U.map (y a) ≫ ζ a = f ≫ i :=
      Triangle.coyoneda_exact₂ _ hT _ ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 hy.symm))
    refine ⟨f, funext fun a ↦ ?_⟩
    have h₃ : hζ.coefficient (f ≫ i) = fun a ↦ if h : p a then -y ⟨a, h⟩ else z ⟨a, h⟩ :=
      hζ.coefficient_eq (by
        refine (Fintype.sum_subtype_add_sum_subtype p fun a ↦
          U.map (if h : p a then -y ⟨a, h⟩ else z ⟨a, h⟩ : X⟦n⟧ ⟶ Q a) ≫ ζ a).symm.trans ?_
        rw [← hf, sub_eq_neg_add, ← Finset.sum_neg_distrib]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
          (Finset.sum_congr rfl fun a _ ↦ ?_)
        · rw [dif_pos a.2, U.map_neg, Preadditive.neg_comp]
        · rw [dif_neg a.2])
    exact (congrFun h₃ a).trans (dif_neg a.2)

end Coefficients

/-- Some maps in a sum are a basis after a functor, if isomorphisms take them to a basis. -/
theorem bijective_map_sum {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
    (G : D ⥤ E) [G.Additive] {K L : D} {K' L' : E} (u : G.obj K ⟶ K') [IsIso u] (v : G.obj L ⟶ L')
    [IsIso v] {r d : ℕ} (hr : r ≤ d) {P : Fin d → Type*} (f : ∀ a, P a → (K ⟶ L))
    {g : ∀ j : Fin r, P (j.castLE hr) → (K' ⟶ L')} (h : ∀ j y, G.map (f _ y) ≫ v = u ≫ g j y)
    (hg : ∀ z, ∃! y : ∀ j, P (j.castLE hr), ∑ j, g j (y j) = z) :
    Function.Bijective fun y : ∀ a : {a : Fin d // (a : ℕ) < r}, P a ↦
      G.map (∑ a, f a.1 (y a)) := by
  let σ : Fin r ≃ {a : Fin d // (a : ℕ) < r} :=
    ⟨fun j ↦ ⟨j.castLE hr, j.2⟩, fun a ↦ ⟨a.1, a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have key (y : ∀ a : {a : Fin d // (a : ℕ) < r}, P a) :
      G.map (∑ a, f a.1 (y a)) ≫ v = u ≫ ∑ j, g j (y ⟨j.castLE hr, j.2⟩) := by
    rw [G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    exact (σ.sum_comp _).symm.trans (Finset.sum_congr rfl fun j _ ↦ h j _)
  constructor
  · intro y y' hy
    have h₁ := (cancel_epi u).1 ((key y).symm.trans ((congrArg (· ≫ v) hy).trans (key y')))
    exact funext fun a ↦ congrFun ((hg _).unique h₁ rfl) ⟨a.1, a.2⟩
  · intro z
    obtain ⟨y, hy, -⟩ := hg (inv u ≫ z ≫ v)
    exact ⟨fun a ↦ y ⟨a.1, a.2⟩, (cancel_mono v).1 ((key _).trans ((congrArg (u ≫ ·) hy).trans
      (IsIso.hom_inv_id_assoc u _)))⟩

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {U : OpenPart S}

section Supports

variable {R : Type} [CommRing R]

/-- The restriction to an open substack is faithful on the maps to a direct image. -/
theorem eq_zero_of_map_openRestriction {K L : Plus (WeilSheaf S F R)}
    {g : K ⟶ (extension F R U true).obj L}
    (hg : (inverseImage U.isSmooth_inclusion R).mapDerivedPlus.map g = 0) : g = 0 := by
  let i := NatIso.mapDerivedPlus (openRestrictionIso F R U)
  have hg : (openRestriction F R U).mapDerivedPlus.map g = 0 := by
    rw [← cancel_mono (i.hom.app _), i.hom.naturality, hg, zero_comp, comp_zero]
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  have hT := isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  have hF := isLocalisation_extension (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_extension_false_iso F U R
  have h₀ {X Y} : E.map (0 : X ⟶ Y) = 0 := by
    rw [← zero_comp (X := X) (f := (0 : 0 ⟶ Y)), E.map_comp,
      (hE _ (isZero_zero _)).eq_of_tgt (E.map 0) 0, zero_comp]
  have h₁ : (extension F R U false).map g = 0 := by
    rw [← cancel_mono (e.hom.app _), e.hom.naturality, zero_comp]
    exact (congrArg (e.hom.app K ≫ E.map ·) hg).trans ((congrArg _ h₀).trans comp_zero)
  let s : extension F R U false ⟶ 𝟭 _ :=
    derivedMap (extensionByZeroAdjunction F R U).counit ≫ (rightDerivedIdIso _).hom
  have h₂ : s.app K ≫ g = 0 := (s.naturality g).symm.trans ((congrArg (· ≫ _) h₁).trans zero_comp)
  obtain ⟨δ, hδ⟩ := hF.1 K
  obtain ⟨g', rfl⟩ : ∃ g' : (closedPart F R U false).obj K ⟶ (extension F R U true).obj L,
    g = (toClosed F R U).app K ≫ g' := Triangle.yoneda_exact₂ _ hδ g h₂
  have h₃ : g' = 0 := by
    obtain ⟨b, rfl⟩ := (hT.bijective_comp_app (A := closedPart F R U true)
      (isZero_extension_true_iff_false.2 (hF.2.1 K)) _).2 g'
    exact (congrArg (· ≫ _) ((hT.2.1 L).eq_of_tgt b 0)).trans zero_comp
  rw [h₃, comp_zero]

/-- The map to a direct image is an isomorphism on the open substack. -/
theorem isIso_map_unit (L : Plus (WeilSheaf S F R)) :
    IsIso ((inverseImage U.isSmooth_inclusion R).mapDerivedPlus.map (((rightDerivedIdIso _).inv ≫
      derivedMap (Charts.restrictionAdjunction F R U).unit).app L)) := by
  refine (NatIso.isIso_map_iff (NatIso.mapDerivedPlus (openRestrictionIso F R U)) _).1 ?_
  have hT := isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  obtain ⟨δ, hδ⟩ := hT.1 L
  exact (Triangle.isZero₁_iff_isIso₂ _
    ((openRestriction F R U).mapDerivedPlus.map_distinguished _ hδ)).1
      (isZero_openRestriction_iff.2 ((isZero_extension_true_iff _).1 (hT.2.2 L)))

/-- Let an object have the same maps to it as a part of a basis. The direct image of the sections
with support in the complement of an open substack has a map to this object. It is bijective on the
maps from a complex, if the other members of the basis are a basis on the open substack. -/
theorem exists_bijective_directImage {φ : Map S T} (hφ : φ.IsSmooth)
    {L : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} R))} {κ : Type} [Fintype κ]
    {Q : κ → Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} R))}
    {ζ : ∀ a, (inverseImage hφ R).mapDerivedPlus.obj (Q a) ⟶ L}
    (hζ : IsImageBasis (inverseImage hφ R).mapDerivedPlus ζ) (p : κ → Prop) [DecidablePred p]
    {B : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} R))} {π : ∀ a : {a // ¬ p a}, B ⟶ Q a}
    (hπ : ∀ X, Function.Bijective fun (g : X ⟶ B) a ↦ g ≫ π a) :
    ∃ f : (inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj
        ((closedPart F R U true).obj L) ⟶ B,
      ∀ X : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} R)),
        (∀ n : ℤ, Function.Bijective fun y : ∀ a : {a // p a}, X⟦n⟧ ⟶ Q a ↦
          (inverseImage U.isSmooth_inclusion R).mapDerivedPlus.map
            (∑ a, (inverseImage hφ R).mapDerivedPlus.map (y a) ≫ ζ a)) →
        ∀ n : ℤ, Function.Bijective fun g : X⟦n⟧ ⟶ _ ↦ g ≫ f := by
  let adj := (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ R)).derivedPlus
  obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)).1 L
  have := isIso_map_unit (U := U) L
  obtain ⟨f, hf⟩ := (hπ _).2 fun a ↦
    hζ.coefficient (adj.counit.app _ ≫ (fromSupport F R U).app L) a
  refine ⟨f, fun X hX n ↦ ?_⟩
  have h := bijective_coefficient hδ (J := (inverseImage U.isSmooth_inclusion R).mapDerivedPlus)
    (fun g ↦ eq_zero_of_map_openRestriction) hζ p hX n
  refine (Function.Bijective.of_comp_iff' (hπ _) _).1 ((congrArg Function.Bijective ?_).mpr
    (h.comp (adj.homEquiv _ _).symm.bijective))
  funext g a
  refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (congrFun hf a)).trans ?_)
  exact (hζ.coefficient_comp g _ a).symm.trans (congrArg (hζ.coefficient · a)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (adj.homEquiv_counit ..).symm)))

end Supports

section Powers

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {φ : Map S T} (hφ : φ.IsSmooth) (V : OpenPart S) (χ : Character S)
  {b : ℤ} (hπ : (φ.comp V.inclusion).IsSmooth)

/-- The inverse image of a product with a power of a Chern class on an open substack. -/
theorem map_inclusion_chernPow {i : ℕ} {t : ℤ} (ht : t + i = b)
    {X : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))} (y : X ⟶ constantTwist F ℓ T t) :
    (inverseImage V.isSmooth_inclusion ℤ_[ℓ]).mapDerivedPlus.map
        ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map y ≫
          (twistIso (constantIso F hφ ℓ) t).hom ≫ chernPow c χ i ht) ≫
      (twistIso (constantIso F V.isSmooth_inclusion ℓ) b).hom =
        (derivedPlusCompIso (compositeIso F ℓ hφ V.isSmooth_inclusion hπ rfl)).hom.app X ≫
          (inverseImage hπ ℤ_[ℓ]).mapDerivedPlus.map y ≫ (twistIso (constantIso F hπ ℓ) t).hom ≫
            chernPow c (χ.pullback V.inclusion) i ht := by
  have h₁ := derivedPlusCompIso_comp_twistIso
    (map_constantIso_comp F ℓ hφ V.isSmooth_inclusion hπ rfl t)
  have h₂ := map_chernPow c χ V.isSmooth_inclusion rfl ht
  have h₃ := (derivedPlusCompIso (compositeIso F ℓ hφ V.isSmooth_inclusion hπ rfl)).hom.naturality y
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h₂, reassoc_of% h₃.symm,
    reassoc_of% h₁]

/-- Let powers of a Chern class be a basis of the extensions of the image of one object, on an open
substack. Then they are a basis of the maps there. -/
theorem bijective_map_inclusion {d r : ℕ} (hr : r ≤ d) {t : Fin d → ℤ}
    (ht : ∀ i, t i + (i : ℕ) = b) {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    (h : ∀ m : ℕ, IsExtBasis (inverseImage hπ ℤ_[ℓ]) (fun i : Fin r ↦
      c.inverseImagePow (χ.pullback V.inclusion) hπ b i) X m) (m : ℤ) :
    Function.Bijective fun y : ∀ a : {a : Fin d // (a : ℕ) < r},
      ((Plus.singleFunctor _ 0).obj X)⟦m⟧ ⟶ constantTwist F ℓ T (t a) ↦
        (inverseImage V.isSmooth_inclusion ℤ_[ℓ]).mapDerivedPlus.map
          (∑ a, (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (y a) ≫
            (twistIso (constantIso F hφ ℓ) (t a)).hom ≫ chernPow c χ a (ht a)) :=
  bijective_map_sum (inverseImage V.isSmooth_inclusion ℤ_[ℓ]).mapDerivedPlus
    ((derivedPlusCompIso (compositeIso F ℓ hφ V.isSmooth_inclusion hπ rfl)).hom.app _)
      (twistIso (constantIso F V.isSmooth_inclusion ℓ) b).hom hr
        (P := fun a ↦ ((Plus.singleFunctor _ 0).obj X)⟦m⟧ ⟶ constantTwist F ℓ T (t a))
        (fun a y ↦ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map y ≫
          (twistIso (constantIso F hφ ℓ) (t a)).hom ≫ chernPow c χ a (ht a))
        (fun j y ↦ map_inclusion_chernPow c @hφ V χ @hπ (ht (j.castLE hr)) y)
        (existsUnique_chernPow c (fun i : Fin r ↦ ht (i.castLE hr)) hπ (χ.pullback V.inclusion) h m)

end Powers

end FurtherNotions.WebsterWilliamson

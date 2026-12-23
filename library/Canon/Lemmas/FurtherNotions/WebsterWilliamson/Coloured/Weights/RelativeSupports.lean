import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Correspondences
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportPairs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.DirectSupports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.OpenBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.RelativeBases

/-!
# Direct images for two supports

Let `P` be a smooth quotient stack over `Q` and over `Q'`, and let both have closed supports in it.
The support for `Q'` is the part of the support for `Q` outside an open substack `D`. Let the powers
of a Chern class up to some exponent be a basis for the map to `Q'`, and let those below `n` be a
basis for the map from `D` to `Q`. Then every map to the direct image of `P` is uniquely a sum of
products of these powers with inverse images of maps to the direct images of `Q'` and of `Q`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.supportRestrict`: the sections with support in a closed part have
  support in a larger one.

## Main results

* `FurtherNotions.WebsterWilliamson.isRelativeBasis_mapSupport`: relative bases for the sections with
  support in a closed part.
* `FurtherNotions.WebsterWilliamson.ClosedOver.Hom.isRelativeBasis_pull`: relative bases for direct
  images.
* `FurtherNotions.WebsterWilliamson.bijective_fromPullback_add_pull`: the sums of products with powers.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_pull_eq_sum`: the maps with small powers only.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Squares

variable {C : Type*} [Category* C]

/-- Composition with a map is bijective if it is so for the other maps of a square. -/
private theorem bijective_comp_of_square {Y K N K' N' : C} {ν : K ⟶ N} {ν' : K' ⟶ N'}
    {i : K' ⟶ K} {j : N' ⟶ N} (w : ν' ≫ j = i ≫ ν)
    (hi : Function.Bijective fun f : Y ⟶ K' ↦ f ≫ i)
    (hj : Function.Bijective fun f : Y ⟶ N' ↦ f ≫ j) (h : IsIso ν') :
    Function.Bijective fun f : Y ⟶ K ↦ f ≫ ν := by
  have h' : Function.Bijective fun f : Y ⟶ K' ↦ f ≫ ν' := (asIso ν').homToEquiv.bijective
  refine (Function.Bijective.of_comp_iff _ hi).1
    ((congrArg Function.Bijective (funext fun f ↦ ?_)).mpr (hj.comp h'))
  change (f ≫ i) ≫ ν = (f ≫ ν') ≫ j
  rw [Category.assoc, Category.assoc, w]

/-- Composition after a map is bijective if it is so for the other maps of a square. -/
private theorem bijective_comp_of_square' {X Y X' Y' Z : C} {s : X ⟶ Y} {s' : X' ⟶ Y'}
    {p : X ⟶ X'} {q : Y ⟶ Y'} (w : s ≫ q = p ≫ s')
    (hp : Function.Bijective fun f : X' ⟶ Z ↦ p ≫ f)
    (hq : Function.Bijective fun f : Y' ⟶ Z ↦ q ≫ f) (h : IsIso s') :
    Function.Bijective fun f : Y ⟶ Z ↦ s ≫ f := by
  have h' : Function.Bijective fun f : Y' ⟶ Z ↦ s' ≫ f :=
    (asIso s').symm.homFromEquiv.bijective
  refine (Function.Bijective.of_comp_iff _ hq).1
    ((congrArg Function.Bijective (funext fun f ↦ ?_)).mpr (hp.comp h'))
  change s ≫ q ≫ f = p ≫ s' ≫ f
  rw [← Category.assoc, w, Category.assoc]

end Squares

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section Restrict

variable {R : Type} [CommRing R] {U V : OpenPart S}

/-- The sections with support in a closed part vanish on the smaller open parts. -/
theorem isZero_extension_closedPart_true (h : U.1 ≤ V.1) (K : Plus (WeilSheaf S F R)) :
    IsZero ((extension F R U true).obj ((closedPart F R V true).obj K)) :=
  (isZero_extension_true_iff _).2 fun n ↦ isZero_sheafRestriction_of_le h
    ((isZero_extension_true_iff _).1 ((isLocalisation_fromSupport F R V).2.2 K) n)

variable (F R) in
/-- The sections with support in a closed part have support in a larger one. -/
def supportRestrict (h : U.1 ≤ V.1) : closedPart F R V true ⟶ closedPart F R U true where
  app K := supportLift (isZero_extension_closedPart_true h K) ((fromSupport F R V).app K)
  naturality K L f := by
    refine hom_ext_fromSupport (isZero_extension_closedPart_true h K) ?_
    have h₁ := (fromSupport F R V).naturality f
    have h₂ := (fromSupport F R U).naturality f
    rw [Category.assoc, Category.assoc, supportLift_comp, h₁, h₂, supportLift_comp_assoc]

/-- The inclusion of the sections with support in the larger closed part. -/
theorem supportRestrict_comp (h : U.1 ≤ V.1) (K : Plus (WeilSheaf S F R)) :
    (supportRestrict F R h).app K ≫ (fromSupport F R U).app K = (fromSupport F R V).app K :=
  supportLift_comp (isZero_extension_closedPart_true h K) _

/-- The restriction to a closed part is the given complex, if its complement has no points. -/
theorem isIso_toClosed_app_of_notMem
    (hU : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∉ U.1 L)
    (K : Plus (WeilSheaf S F R)) : IsIso ((toClosed F R U).app K) :=
  isIso_toClosed_app_of_isZero ((isZero_extension_false_iff _).2 fun _ ↦
    isZero_restriction_of_cover (T := ∅) (fun L _ _ x hx ↦ (hU L x hx).elim) fun _ h ↦ h.elim)

end Restrict

section Supports

variable {R : Type} [CommRing R] {φ : Map S T} (hφ : φ.IsSmooth) {U D U₀ : OpenPart S}
  {V : OpenPart T} (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    x ∈ U.1 A ↔ φ.onPoints x ∈ V.1 A) (hU : IsUnion U₀ U D) {ι : Type*} [Fintype ι]
  {M : ι → Plus (WeilSheaf T F R)} {N : Plus (WeilSheaf S F R)}
  {ξ : ∀ i, (inverseImage hφ R).mapDerivedPlus.obj (M i) ⟶ N} {X : Plus (WeilSheaf T F R)}

/-- A basis for the restriction of a complex to a closed part, relative to the maps that come from
the sections with support in another one, gives a relative basis for the sections with support in
the first one. -/
theorem isRelativeBasis_mapSupport
    (H : IsRelativeBasis (inverseImage hφ R).mapDerivedPlus ξ ((fromSupport F R D).app N)
      ((closedPart F R V false).obj X)) :
    IsRelativeBasis (inverseImage hφ R).mapDerivedPlus
      (fun i ↦ mapSupport hφ (fun A _ _ x ↦ (h A x).1) (ξ i))
        ((supportRestrict F R hU.left_le).app N) X := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V false
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U false
  let G := (inverseImage (F := F) hφ R).mapDerivedPlus
  have hT (U : OpenPart T) := isLocalisation_fromSupport F R U
  have hS (U : OpenPart S) := isLocalisation_fromSupport F R U
  have hV : IsZero ((extension F R V true).obj ((closedPart F R V false).obj X)) :=
    isZero_extension_true_iff_false.2 ((isLocalisation_toClosed F R V).2.1 X)
  have hG : IsZero ((extension F R U true).obj (G.obj ((closedPart F R V false).obj X))) :=
    isZero_extension_true_iff_false.2
      (isZero_extension_inverseImage_closedPart hφ (fun A _ _ x ↦ (h A x).1) X)
  let ν := (supportRestrict F R hU.right_le).app N
  have hν : ν ≫ (fromSupport F R D).app N = (fromSupport F R U₀).app N :=
    supportRestrict_comp hU.right_le N
  have hν' : IsIso ((closedPart F R U true).map ν) := by
    refine hU.isIso_closedPart_map
      ((isZero_extension_true_iff _).1 (isZero_extension_closedPart_true hU.right_le N))
        ((isZero_extension_true_iff _).1 ((hS D).2.2 N)) ?_
    have := isIso_closedPart_map_fromSupport (F := F) (R := R) hU.right_le N
    have := isIso_closedPart_map_fromSupport (F := F) (R := R) (le_refl U₀.1) N
    exact IsIso.of_isIso_fac_right (f := (closedPart F R U₀ true).map ((fromSupport F R D).app N))
      (h := (closedPart F R U₀ true).map ((fromSupport F R U₀).app N))
      (((closedPart F R U₀ true).map_comp _ _).symm.trans (congrArg _ hν))
  have h₁ := (isRelativeBasis_iff (L := G) (m := fun i ↦ (fromSupport F R V).app (M i))
    (n := (fromSupport F R U).app N) (n' := ν)
    (ξ := fun i ↦ mapSupport hφ (fun A _ _ x ↦ (h A x).1) (ξ i))
    (fun i ↦ (mapSupport_comp hφ (fun A _ _ x ↦ (h A x).1) (ξ i)).symm)
    (hν.trans (supportRestrict_comp hU.left_le N).symm)
    (fun i ↦ (hT V).bijective_comp_app (A := closedPart F R V true) hV _)
    (bijective_comp_of_square ((fromSupport F R U).naturality ν)
      ((hS U).bijective_comp_app (A := closedPart F R U true) hG _)
      ((hS U).bijective_comp_app (A := closedPart F R U true) hG _) hν')
    ((hS U).bijective_comp_app (A := closedPart F R U true) hG _)).2 H
  have h₂ : IsIso ((closedPart F R U false).map (G.map ((toClosed F R V).app X))) :=
    (respectsLocalisation_closed hφ fun A _ _ x ↦ (h A x).2).isIso_map_map X
  have h₃ {Z : Plus (WeilSheaf S F R)} (hZ : IsZero ((extension F R U false).obj Z)) :
      Function.Bijective fun f : G.obj ((closedPart F R V false).obj X) ⟶ Z ↦
        G.map ((toClosed F R V).app X) ≫ f :=
    bijective_comp_of_square' ((toClosed F R U).naturality (G.map ((toClosed F R V).app X)))
      ((isLocalisation_toClosed F R U).bijective_app_comp (C := closedPart F R U false) hZ _)
      ((isLocalisation_toClosed F R U).bijective_app_comp (C := closedPart F R U false) hZ _) h₂
  exact h₁.precomp (s := (toClosed F R V).app X)
    (fun i ↦ (isLocalisation_toClosed F R V).bijective_app_comp (C := closedPart F R V false)
      (isZero_extension_true_iff_false.1 ((hT V).2.2 _)) X)
    (h₃ (isZero_extension_true_iff_false.1 (isZero_extension_closedPart_true hU.left_le N)))
    (h₃ (isZero_extension_true_iff_false.1 ((hS U).2.2 _)))

end Supports

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {P Q Q' : ClosedOver S}

section Support

/-- The same map with a smaller support on its source. -/
def ClosedOver.Hom.toSupport (g : P.Hom Q') :
    ClosedOver.Hom { P with support := openPreimage g.toMap Q'.support } Q' :=
  { g with mem_support := fun _ _ _ _ ↦ id }

/-- The inverse image of direct images comes from the sections with the smaller support. -/
theorem ClosedOver.Hom.pull_toSupport_comp (g : P.Hom Q')
    (h : P.support.1 ≤ (openPreimage g.toMap Q'.support).1) (b : ℤ) :
    g.toSupport.pull F ℓ b ≫ (P.direct F ℓ).map ((supportRestrict F ℤ_[ℓ] h).app
      ((closedPart F ℤ_[ℓ] P.closed false).obj (constantTwist F ℓ P.source b))) =
        g.pull F ℓ b := by
  refine (adjunctMap_map (adj' := P.directAdjunction F ℓ) ..).trans (congrArg (adjunctMap _ _ _) ?_)
  refine eq_mapSupport g.isSmooth g.mem_support ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (supportRestrict_comp h _)).trans ?_))
  exact mapSupport_comp ..

end Support

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

section General

variable (f : P.Hom Q) (hs : ∀ (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A),
    f.toMap.onPoints x ∈ Q.support.1 A → x ∈ P.support.1 A) {D V : OpenPart P.source}
  {χ : Character P.source} {n d : ℕ} {t : Fin n → ℤ} {s : Fin d → ℤ} {b : ℤ}
  (ht : ∀ i, t i + (i : ℕ) = b) (hs' : ∀ i, s i + (i : ℕ) = b)
  (hP : ∀ (L : Type) [Field L] [Algebra k L] (x : P.source.Points L), x ∉ P.closed.1 L)
  (hQ : ∀ (L : Type) [Field L] [Algebra k L] (x : Q.source.Points L), x ∉ Q.closed.1 L)
  (hπ : (f.toMap.comp D.inclusion).IsSmooth)
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  (h : ∀ m : ℕ, IsExtBasis (inverseImage hπ ℤ_[ℓ])
    (fun i : Fin n ↦ c.inverseImagePow (χ.pullback D.inclusion) hπ b i)
      ((cokernel (extensionByZeroAdjunction F _ Q.support).counit).obj
        ((inverseImage Q.isSmooth ℤ_[ℓ]).obj X)) m)

include hs hP hQ h

/-- Let powers of a Chern class be a basis on an open part `D`, for the restriction of the inverse
image of a sheaf to the support. Then they are a basis of the maps from this sheaf to a direct
image, relative to the maps that come from the sections with support outside `D`. -/
theorem ClosedOver.Hom.isRelativeBasis_pull (hV : IsUnion V P.support D) (m : ℤ) :
    IsRelativeBasis (𝟭 (Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))))
      (fun i ↦ f.pull F ℓ (t i) ≫ mulPow c χ (ht i))
        ((P.direct F ℓ).map ((supportRestrict F ℤ_[ℓ] hV.left_le).app
          ((closedPart F ℤ_[ℓ] P.closed false).obj (constantTwist F ℓ P.source b))))
        (((Plus.singleFunctor _ 0).obj X)⟦m⟧) := by
  let G := (inverseImage (F := F) f.isSmooth ℤ_[ℓ]).mapDerivedPlus
  have hP' := isIso_toClosed_app_of_notMem (F := F) (R := ℤ_[ℓ]) hP (constantTwist F ℓ P.source b)
  have hQ' (i) := isIso_toClosed_app_of_notMem (F := F) (R := ℤ_[ℓ]) hQ
    (constantTwist F ℓ Q.source (t i))
  obtain ⟨e⟩ := nonempty_closedPart_inverseImage_single_iso Q.isSmooth Q.support X m
  have h₁ := (isRelativeBasis_iff
    (m := fun i ↦ (toClosed F ℤ_[ℓ] Q.closed).app (constantTwist F ℓ Q.source (t i)))
    (n := (toClosed F ℤ_[ℓ] P.closed).app (constantTwist F ℓ P.source b))
    (n' := (closedPart F ℤ_[ℓ] D true).map
      ((toClosed F ℤ_[ℓ] P.closed).app (constantTwist F ℓ P.source b)))
    (fun i ↦ comp_mapClosed f.isSmooth f.mem_closed _) ((fromSupport F ℤ_[ℓ] D).naturality _)
    (fun i ↦ (@asIso _ _ _ _ _ (hQ' i)).homToEquiv.bijective)
    (asIso ((closedPart F ℤ_[ℓ] D true).map _)).homToEquiv.bijective
    (@asIso _ _ _ _ _ hP').homToEquiv.bijective).1
      (isRelativeBasis_chernPow c f.isSmooth D χ @hπ ht h m)
  have h₂ := h₁.precomp (s := e.hom) (fun _ ↦ e.symm.homFromEquiv.bijective)
    (G.mapIso e).symm.homFromEquiv.bijective (G.mapIso e).symm.homFromEquiv.bijective
  have h₃ := (isRelativeBasis_mapSupport f.isSmooth
    (fun A _ _ x ↦ ⟨f.mem_support A x, hs A x⟩) hV h₂).adjunctMap (Q.directAdjunction F ℓ)
    (P.directAdjunction F ℓ)
    (derivedPlusCompIso (compositeIso F ℓ Q.isSmooth f.isSmooth P.isSmooth f.comp_toMap))
  exact (congrArg (IsRelativeBasis _ · _ _) (funext fun i ↦ (adjunctMap_map ..).trans
    (congrArg (adjunctMap _ _ _) (f.sectionsMap_comp ..)))).mpr h₃

/-- The sums of products with powers of a Chern class, for the inverse images under two maps. -/
theorem bijective_pull_add_pull (g : P.Hom Q')
    (hD : ∀ (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A), x ∈ D.1 A →
      g.toMap.onPoints x ∈ Q'.support.1 A)
    (hD' : ∀ (L : Type) [Field L] [Algebra k L] (x : P.source.Points L),
      g.toMap.onPoints x ∈ Q'.support.1 L → x ∈ P.support.1 L ∨ x ∈ D.1 L)
    (h' : ∀ (X : Sheaf (etaleTopology Q'.source F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
      IsExtBasis (inverseImage g.isSmooth ℤ_[ℓ])
        (fun i : Fin d ↦ c.inverseImagePow χ g.isSmooth b i) X m) (m : ℤ) :
    Function.Bijective fun x :
      (∀ i, ((Plus.singleFunctor _ 0).obj X)⟦m⟧ ⟶ Q'.image F ℓ (s i)) ×
        (∀ i, ((Plus.singleFunctor _ 0).obj X)⟦m⟧ ⟶ Q.image F ℓ (t i)) ↦
      ∑ i, x.1 i ≫ g.pull F ℓ (s i) ≫ ClosedOver.mulPow c χ (hs' i) +
        ∑ i, x.2 i ≫ f.pull F ℓ (t i) ≫ ClosedOver.mulPow c χ (ht i) := by
  have hV : IsUnion (openPreimage g.toMap Q'.support) P.support D := ⟨g.mem_support, hD, hD'⟩
  have h₁ := f.isRelativeBasis_pull c hs ht hP hQ @hπ h hV m
  have hN := isIso_toClosed_app_of_notMem (F := F) (R := ℤ_[ℓ]) hP (constantTwist F ℓ P.source b)
  have h₂ := g.toSupport.isImageBasis_pull c hs' (fun _ _ _ _ ↦ id) (fun A _ _ x hx ↦
    OpenPart.mem_of_forall_field fun L _ _ f ↦ (hP L _ (OpenPart.map f hx)).elim) χ h' inferInstance
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr (h₁.comp
    (((Function.bijective_iff_existsUnique _).2 (h₂ (((Plus.singleFunctor _ 0).obj X)⟦m⟧))).prodMap
      Function.bijective_id))
  refine congrArg (· + _) ((Preadditive.sum_comp ..).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)).symm
  have h₃ := g.pull_toSupport_comp (F := F) (ℓ := ℓ) hV.left_le (s i)
  have h₄ := congrArg (P.direct F ℓ).map ((supportRestrict F ℤ_[ℓ] hV.left_le).naturality
    ((closedPart F ℤ_[ℓ] P.closed false).map (chernPow c χ i (hs' i))))
  rw [(P.direct F ℓ).map_comp, (P.direct F ℓ).map_comp] at h₄
  exact (Category.assoc _ _ _).trans (congrArg (x.1 i ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₄).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃)))))

end General

section Pullback

variable {φ : Map T Q.source} (hφ : φ.IsSmooth) (g : (Q.pullback hφ).Hom Q') {D : OpenPart T}
  {χ : Character T} {n d : ℕ} {t : Fin n → ℤ} {s : Fin d → ℤ} {b : ℤ}
  (ht : ∀ i, t i + (i : ℕ) = b) (hs : ∀ i, s i + (i : ℕ) = b)
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}

/-- **Direct images for two supports.** Let a map `φ` to `Q` have an open part `D`, where powers of
a Chern class are a basis for the restriction of the inverse image of a sheaf to the support. Let
the support for a map `φ'` to `Q'` be the part outside `D`. Then the maps from this sheaf to the
direct image have unique coefficients for the powers over `Q'` and for those over `Q`. -/
theorem bijective_fromPullback_add_pull
    (hQ : ∀ (L : Type) [Field L] [Algebra k L] (x : Q.source.Points L), x ∉ Q.closed.1 L)
    (hπ : (φ.comp D.inclusion).IsSmooth)
    (h : ∀ m : ℕ, IsExtBasis (inverseImage hπ ℤ_[ℓ])
      (fun i : Fin n ↦ c.inverseImagePow (χ.pullback D.inclusion) hπ b i)
        ((cokernel (extensionByZeroAdjunction F _ Q.support).counit).obj
          ((inverseImage Q.isSmooth ℤ_[ℓ]).obj X)) m)
    (hD : ∀ (A : Type) [CommRing A] [Algebra k A] (x : T.Points A), x ∈ D.1 A →
      g.toMap.onPoints x ∈ Q'.support.1 A)
    (hD' : ∀ (L : Type) [Field L] [Algebra k L] (x : T.Points L),
      g.toMap.onPoints x ∈ Q'.support.1 L → φ.onPoints x ∈ Q.support.1 L ∨ x ∈ D.1 L)
    {φ' : Map T Q'.source} (hφ' : φ'.IsSmooth) (hg : g.toMap = φ')
    (h' : ∀ (X : Sheaf (etaleTopology Q'.source F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
      IsExtBasis (inverseImage hφ' ℤ_[ℓ]) (fun i : Fin d ↦ c.inverseImagePow χ hφ' b i) X m)
    (m : ℤ) : Function.Bijective fun x :
      (∀ i, ((Plus.singleFunctor _ 0).obj X)⟦m⟧ ⟶ Q'.image F ℓ (s i)) ×
        (∀ i, ((Plus.singleFunctor _ 0).obj X)⟦m⟧ ⟶ Q.image F ℓ (t i)) ↦
      ∑ i, x.1 i ≫ g.pull F ℓ (s i) ≫ ClosedOver.mulPow (P := Q.pullback hφ) c χ (hs i) +
        ∑ i, x.2 i ≫ (Q.fromPullback hφ).pull F ℓ (t i) ≫
          ClosedOver.mulPow (P := Q.pullback hφ) c χ (ht i) := by
  subst hg
  exact bijective_pull_add_pull c (Q.fromPullback hφ) (fun _ _ _ _ ↦ id) ht hs
    (fun L _ _ _ ↦ hQ L _) hQ hπ h g hD hD' h' m

end Pullback

section Coefficients

variable {c} {f : P.Hom Q} {g : P.Hom Q'} {χ : Character P.source} {n d r : ℕ} {b : ℤ}
  {Y : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}

/-- Let the coefficients for the powers below `n + 1` over `Q'` and for those below `r` over `Q` be
unique. If the inverse image of a map has only powers below `r`, then the map is zero. -/
theorem eq_zero_of_pull_eq_sum (H : ∀ {s : Fin (n + 1) → ℤ} (hs : ∀ i, s i + (i : ℕ) = b)
      {t : Fin r → ℤ} (ht : ∀ i, t i + (i : ℕ) = b), Function.Injective fun x :
        (∀ i, Y ⟶ Q'.image F ℓ (s i)) × (∀ i, Y ⟶ Q.image F ℓ (t i)) ↦
          ∑ i, x.1 i ≫ g.pull F ℓ (s i) ≫ ClosedOver.mulPow c χ (hs i) +
            ∑ i, x.2 i ≫ f.pull F ℓ (t i) ≫ ClosedOver.mulPow c χ (ht i))
    {t : Fin d → ℤ} (ht : ∀ i, t i + (i : ℕ) = b) {a : ∀ i, Y ⟶ Q.image F ℓ (t i)}
    (ha : ∀ i : Fin d, r ≤ i → a i = 0) {u : Y ⟶ Q'.image F ℓ b}
    (hu : u ≫ g.pull F ℓ b = ∑ i, a i ≫ f.pull F ℓ (t i) ≫ ClosedOver.mulPow c χ (ht i)) :
    u = 0 := by
  obtain rfl : t = fun i : Fin d ↦ b - ((i : ℕ) : ℤ) := funext fun i ↦ eq_sub_of_add_eq (ht i)
  let s : Fin (n + 1) → ℤ := Fin.cons b fun i : Fin n ↦ b - ((i.succ : ℕ) : ℤ)
  have hs (i) : s i + (i : ℕ) = b := by
    induction i using Fin.cases with
    | zero => exact add_zero b
    | succ i => exact sub_add_cancel b _
  let G (i : ℕ) : Y ⟶ P.image F ℓ b := if h : i < d then
    a ⟨i, h⟩ ≫ f.pull F ℓ (b - i) ≫ ClosedOver.mulPow c χ (sub_add_cancel b _) else 0
  let v (i : Fin r) : Y ⟶ Q.image F ℓ (b - ((i : ℕ) : ℤ)) :=
    if h : (i : ℕ) < d then -a ⟨i, h⟩ else 0
  have hG {i : ℕ} (hi : i < d → r ≤ i) : G i = 0 := by
    by_cases h : i < d
    · exact (dif_pos h).trans (by rw [ha ⟨i, h⟩ (hi h), zero_comp])
    · exact dif_neg h
  have h₁ : ∑ i, a i ≫ f.pull F ℓ (b - ((i : ℕ) : ℤ)) ≫ ClosedOver.mulPow c χ (ht i) =
      ∑ i : Fin r, G i := by
    rw [Fin.sum_univ_eq_sum_range G r, Finset.sum_subset
      (Finset.range_subset_range.2 (le_max_right d r)) fun i _ hi ↦ hG fun _ ↦ by simpa using hi,
      ← Finset.sum_subset (Finset.range_subset_range.2 (le_max_left d r)) fun i _ hi ↦ hG fun h ↦
        (hi (Finset.mem_range.2 h)).elim, ← Fin.sum_univ_eq_sum_range G d]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [G]
  have h₂ (i : Fin r) : v i ≫ f.pull F ℓ (b - ((i : ℕ) : ℤ)) ≫
      ClosedOver.mulPow c χ (sub_add_cancel b _) = -G i := by
    by_cases h : (i : ℕ) < d <;> simp [v, G, h]
  have h₃ : ClosedOver.mulPow (P := P) c χ (hs 0) = 𝟙 _ :=
    (congrArg (P.direct F ℓ).map ((congrArg (P.sections F ℓ).map (chernPow_zero c χ (hs 0))).trans
      ((P.sections F ℓ).map_id _))).trans ((P.direct F ℓ).map_id _)
  let w : ∀ i, Y ⟶ Q'.image F ℓ (s i) := Function.update (fun _ ↦ 0) 0 u
  have hw : w 0 = u := Function.update_self ..
  have hw' {i : Fin (n + 1)} (hi : i ≠ 0) : w i = 0 := Function.update_of_ne hi ..
  have h₄ : ∑ i, w i ≫ g.pull F ℓ (s i) ≫ ClosedOver.mulPow c χ (hs i) = ∑ i : Fin r, G i := by
    refine (Finset.sum_eq_single 0 (fun i _ hi ↦ ?_) (by simp)).trans ?_
    · rw [hw' hi, zero_comp]
    · rw [hw, h₃, ← h₁, ← hu]
      exact congrArg (u ≫ ·) (Category.comp_id _)
  have h₅ := H hs (fun i : Fin r ↦ sub_add_cancel b _) (a₁ := (w, v)) (a₂ := (0, 0)) (by
    simp only [h₂, h₄]
    simp)
  exact hw.symm.trans (congrFun (congrArg Prod.fst h₅) 0)

end Coefficients

end FurtherNotions.WebsterWilliamson

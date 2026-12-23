import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.AdjunctMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedMaps

/-!
# Direct images of constant sheaves on closed parts

Let `P` be a smooth quotient stack over a quotient stack `S`, with two open parts. The constant
sheaf of `P` has a restriction to the complement of one of them, and this has sections with support
in the complement of the other one. For every integer `b`, the twist by `b` with a shift by `2 b`
gives a direct image on `S`. It has inverse images for maps over `S`, and products with Chern
classes.

## Main definitions

* `FurtherNotions.WebsterWilliamson.ClosedOver S`: the smooth quotient stacks over `S` with two open
  parts.
* `FurtherNotions.WebsterWilliamson.ClosedOver.image F ℓ P b`: the direct image.
* `FurtherNotions.WebsterWilliamson.ClosedOver.Hom.pull f F ℓ b`: the inverse image for a map.
* `FurtherNotions.WebsterWilliamson.ClosedOver.mulPow c χ h`: the product with a power of a Chern class.

## Main results

* `FurtherNotions.WebsterWilliamson.ClosedOver.Hom.pull_comp_pull`: inverse images for composites.
* `FurtherNotions.WebsterWilliamson.ClosedOver.mulPow_comp_mulPow`: the products commute.
* `FurtherNotions.WebsterWilliamson.ClosedOver.Hom.mulPow_comp_pull`: inverse images of products.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Objects

variable {k : Type} [CommRing k]

/-- A smooth map to a quotient stack `S`, with two open parts of the source. -/
structure ClosedOver (S : QuotientStack k) where
  /-- The source of the map. -/
  source : QuotientStack k
  /-- The map to `S`. -/
  map : Map source S
  isSmooth : map.IsSmooth
  /-- The complement of the support of the sections. -/
  support : OpenPart source
  /-- The complement of the closed part to which sections are restricted. -/
  closed : OpenPart source

/-- The maps over `S` with an inverse image of sections. -/
structure ClosedOver.Hom {S : QuotientStack k} (P Q : ClosedOver S) where
  /-- The map of the sources. -/
  toMap : Map P.source Q.source
  isSmooth : toMap.IsSmooth
  comp_toMap : Q.map.comp toMap = P.map
  mem_support (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A) :
    x ∈ P.support.1 A → toMap.onPoints x ∈ Q.support.1 A
  mem_closed (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A) :
    toMap.onPoints x ∈ Q.closed.1 A → x ∈ P.closed.1 A

end Objects

namespace ClosedOver

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime]

section Functors

variable (P : ClosedOver S)

/-- The restriction to a closed part, with support in a closed part. -/
def sections : Plus (Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
    Plus (Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ])) :=
  closedPart F ℤ_[ℓ] P.closed false ⋙ closedPart F ℤ_[ℓ] P.support true

/-- The direct image to `S`. -/
def direct : Plus (Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
    Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
  (inverseImage P.isSmooth ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus

/-- The direct image is the right adjoint of the inverse image. -/
def directAdjunction : (inverseImage P.isSmooth ℤ_[ℓ]).mapDerivedPlus ⊣ P.direct F ℓ :=
  (Adjunction.ofIsLeftAdjoint (inverseImage P.isSmooth ℤ_[ℓ])).derivedPlus

end Functors

variable [NeZero (ℓ : k)]

/-- The direct image of a twist of the constant sheaf. -/
def image (P : ClosedOver S) (b : ℤ) : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
  (P.direct F ℓ).obj ((P.sections F ℓ).obj (constantTwist F ℓ P.source b))

variable {P Q V : ClosedOver S}

variable {F ℓ} in
/-- The inverse image of sections, for a map of sheaves. -/
def Hom.sectionsMap (f : Hom P Q)
    {M : Plus (Sheaf (etaleTopology Q.source F) (ModuleCat.{0} ℤ_[ℓ]))}
    {M' : Plus (Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ]))}
    (m : (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj M ⟶ M') :
    (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj ((Q.sections F ℓ).obj M) ⟶
      (P.sections F ℓ).obj M' :=
  mapSupport f.isSmooth f.mem_support (mapClosed f.isSmooth f.mem_closed m)

variable {F ℓ} in
omit [NeZero (ℓ : k)] in
/-- The inverse image of sections for a composite of two maps of sheaves. -/
theorem Hom.sectionsMap_comp (f : Hom P Q)
    {M : Plus (Sheaf (etaleTopology Q.source F) (ModuleCat.{0} ℤ_[ℓ]))}
    {M' M₁ : Plus (Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ]))}
    (m : (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj M ⟶ M') (x : M' ⟶ M₁) :
    f.sectionsMap m ≫ (P.sections F ℓ).map x = f.sectionsMap (m ≫ x) := by
  have h₁ : (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus.map (𝟙 M) ≫ m ≫ x = m ≫ x := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂ := map_comp_mapSupport f.isSmooth (map_comp_mapClosed f.isSmooth h₁ f.mem_closed)
    f.mem_support
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at h₂
  exact h₂.symm.trans (Category.id_comp _)

/-- The inverse image of direct images. -/
def Hom.pull (f : Hom P Q) (b : ℤ) : Q.image F ℓ b ⟶ P.image F ℓ b :=
  adjunctMap (Q.directAdjunction F ℓ) (P.directAdjunction F ℓ)
    (derivedPlusCompIso (compositeIso F ℓ Q.isSmooth f.isSmooth P.isSmooth f.comp_toMap))
    (f.sectionsMap (twistIso (constantIso F f.isSmooth ℓ) b).hom)

variable {F ℓ} {b b' b'' : ℤ}

/-- The inverse image for a composite of two maps. -/
theorem Hom.pull_comp_pull (g : Hom Q V) (f : Hom P Q) (e : Hom P V)
    (h : g.toMap.comp f.toMap = e.toMap) (b : ℤ) :
    g.pull F ℓ b ≫ f.pull F ℓ b = e.pull F ℓ b :=
  adjunctMap_comp (V.directAdjunction F ℓ) (Q.directAdjunction F ℓ) _ _ (P.directAdjunction F ℓ) _ _
    (derivedPlusCompIso (compositeIso F ℓ g.isSmooth f.isSmooth e.isSmooth h)) _
    (derivedPlusCompIso_assoc _ _ _ _ (compositeIso_assoc F ℓ _ _ _ _ _ _ _ _ _ _))
    (mapSupport_comp_mapSupport _ _ _ _ (mapClosed_comp_mapClosed _ _ _ _
      (derivedPlusCompIso_comp_twistIso (map_constantIso_comp F ℓ _ _ _ _ b)) _ _ _) _ _ _)

section Multiples

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {i j : ℕ}

/-- The product with a power of a Chern class. -/
def mulPow (χ : Character P.source) (h : b + i = b') : P.image F ℓ b ⟶ P.image F ℓ b' :=
  (P.direct F ℓ).map ((P.sections F ℓ).map (chernPow c χ i h))

/-- Products with powers of Chern classes commute. -/
theorem mulPow_comp_mulPow [IsAlgClosed F] (χ χ' : Character P.source) {b₁ : ℤ} (h : b + i = b')
    (h' : b' + j = b'') (g : b + j = b₁) (g' : b₁ + i = b'') :
    mulPow c χ h ≫ mulPow c χ' h' = mulPow c χ' g ≫ mulPow c χ g' :=
  let G := P.sections F ℓ ⋙ P.direct F ℓ
  (G.map_comp _ _).symm.trans ((congrArg G.map (chernPow_comp_chernPow c χ χ' h h' g g')).trans
    (G.map_comp _ _))

/-- The inverse image of the product with a power of a Chern class. -/
theorem Hom.mulPow_comp_pull (f : Hom P Q) {χ : Character Q.source} {χ' : Character P.source}
    (hχ : χ.pullback f.toMap = χ') (h : b + i = b') :
    mulPow c χ h ≫ f.pull F ℓ b' = f.pull F ℓ b ≫ mulPow c χ' h := by
  refine (map_adjunctMap ..).trans (Eq.trans ?_ (adjunctMap_map ..).symm)
  refine congrArg (adjunctMap _ _ _) ?_
  exact map_comp_mapSupport _ (map_comp_mapClosed _ (map_chernPow c χ f.isSmooth hχ h) _) _

end Multiples

end ClosedOver

end FurtherNotions.WebsterWilliamson

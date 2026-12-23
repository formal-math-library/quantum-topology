import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedOver
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ProjectiveBundle

/-!
# Bases of the maps to direct images

Let `f` be a map of quotient stacks over `S`, and let the powers of a Chern class be a basis of the
extensions of the inverse images under `f`, as for a projective bundle. Then the inverse images,
followed by the products with the powers, are a basis of the maps to the direct image on `S`.

## Main results

* `FurtherNotions.WebsterWilliamson.existsUnique_chernPow`,
  `FurtherNotions.WebsterWilliamson.isImageBasis_chernPow`: the basis for a map of quotient stacks.
* `FurtherNotions.WebsterWilliamson.ClosedOver.Hom.isImageBasis_pull`: the basis for the direct images.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {n : ℕ} {t : Fin n → ℤ} {b : ℤ} (ht : ∀ i, t i + (i : ℕ) = b)

section Map

variable {φ : Map S T} (hφ : φ.IsSmooth) (χ : Character S)

/-- Powers of a Chern class that are a basis of extensions of the image of one object give a basis
of maps of degree zero. -/
theorem existsUnique_chernPow {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (h : ∀ m : ℕ,
      IsExtBasis (inverseImage hφ ℤ_[ℓ]) (fun i : Fin n ↦ c.inverseImagePow χ hφ b i) X m) (m : ℤ)
    (z : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj X)⟦m⟧) ⟶
      constantTwist F ℓ S b) :
    ∃! y : ∀ i, ((Plus.singleFunctor _ 0).obj X)⟦m⟧ ⟶ constantTwist F ℓ T (t i),
      ∑ i, (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (y i) ≫
        (twistIso (constantIso F hφ ℓ) (t i)).hom ≫ chernPow c χ i (ht i) = z :=
  existsUnique_twistExt (constantIso F hφ ℓ) (c.pow χ) ht h m z

/-- Powers of a Chern class that are a basis of extensions give a basis of maps of degree zero. -/
theorem isImageBasis_chernPow (h : ∀ (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
      IsExtBasis (inverseImage hφ ℤ_[ℓ]) (fun i : Fin n ↦ c.inverseImagePow χ hφ b i) X m) :
    IsImageBasis (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus fun i ↦
      (twistIso (constantIso F hφ ℓ) (t i)).hom ≫ chernPow c χ i (ht i) :=
  isImageBasis_twistExt (constantIso F hφ ℓ) (c.pow χ) ht
    (.ofIsLeftAdjoint (inverseImage (F := F) hφ ℤ_[ℓ])) h

end Map

namespace ClosedOver.Hom

variable {P Q : ClosedOver S} (f : Hom P Q)
  (hs : ∀ (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A),
    f.toMap.onPoints x ∈ Q.support.1 A → x ∈ P.support.1 A)
  (hc : ∀ (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A),
    x ∈ P.closed.1 A → f.toMap.onPoints x ∈ Q.closed.1 A)

include hs hc in
omit [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- A basis of the maps from inverse images gives a basis for the sections on closed parts. -/
theorem isImageBasis_sectionsMap {ι : Type} [Fintype ι]
    {M : ι → Plus (Sheaf (etaleTopology Q.source F) (ModuleCat.{0} ℤ_[ℓ]))}
    {N : Plus (Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ]))}
    {ξ : ∀ i, (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj (M i) ⟶ N}
    (hξ : IsImageBasis (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus ξ)
    (hN : IsIso ((closedPart F ℤ_[ℓ] Q.closed false).map
      ((inverseImage f.isSmooth ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
        ((toClosed F ℤ_[ℓ] P.closed).app N)))) :
    IsImageBasis (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus fun i ↦ f.sectionsMap (ξ i) :=
  isImageBasis_mapSupport f.isSmooth (fun A _ _ x ↦ ⟨f.mem_support A x, hs A x⟩)
    (isImageBasis_mapClosed f.isSmooth (fun A _ _ x ↦ ⟨hc A x, f.mem_closed A x⟩) hξ hN)

include hs hc in
/-- If the powers of a Chern class are a basis of the maps from inverse images, then they are a
basis of the maps to the direct image. -/
theorem isImageBasis_pull (χ : Character P.source)
    (h : ∀ (X : Sheaf (etaleTopology Q.source F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
      IsExtBasis (inverseImage f.isSmooth ℤ_[ℓ])
        (fun i : Fin n ↦ c.inverseImagePow χ f.isSmooth b i) X m)
    (hN : IsIso ((closedPart F ℤ_[ℓ] Q.closed false).map
      ((inverseImage f.isSmooth ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
        ((toClosed F ℤ_[ℓ] P.closed).app (constantTwist F ℓ P.source b))))) :
    IsImageBasis (𝟭 (Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])))) fun i ↦
      f.pull F ℓ (t i) ≫ mulPow c χ (ht i) := by
  have h₁ := isImageBasis_adjunctMap (Q.directAdjunction F ℓ) (P.directAdjunction F ℓ)
    (derivedPlusCompIso (compositeIso F ℓ Q.isSmooth f.isSmooth P.isSmooth f.comp_toMap))
    (f.isImageBasis_sectionsMap hs hc (isImageBasis_chernPow c ht f.isSmooth χ h) hN)
  exact (congrArg (IsImageBasis _) (funext fun i ↦ (adjunctMap_map ..).trans
    (congrArg (adjunctMap _ _ _) (f.sectionsMap_comp ..)))).mpr h₁

end ClosedOver.Hom

end FurtherNotions.WebsterWilliamson

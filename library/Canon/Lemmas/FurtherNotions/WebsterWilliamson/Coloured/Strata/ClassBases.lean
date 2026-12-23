import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.SystemImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Components
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.DirectBases

/-!
# Bases of the homology of direct images by classes of Tate twists

Let `T` be a quotient stack that is smooth over `S`, and let a sheaf on `T` be a quotient of a Tate
twist. A class of the Tate twists of `T` gives sections of the homology of the direct image of this
sheaf, on all charts of `S`. The classes of a family are a basis, if these sections are a basis near
every point.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsDirectBasis adj hn h x N`: extensions that are a basis of the
  homology of a direct image.
* `FurtherNotions.WebsterWilliamson.HasClassBasis hn hφ s z h N`: classes that are such a basis.

## Main results

* `FurtherNotions.WebsterWilliamson.isDirectBasis_of_isUnitBasis`: it suffices to have bases of
  extensions near the closed points.
-/

universe w

open CategoryTheory Limits DerivedCategory Opposite Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S T : QuotientStack k}
  {ι : Type*}

section Value

variable {H H' : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ}
  (f : constantSheaf F ℓ ∅ b ⟶ H) (p : Chart S F)

/-- The value of a map from a Tate twist at the constant section one. -/
def unitValue : H.obj.obj (op p) :=
  f.hom.app (op p) (unitSection p b)

theorem map_unitValue (g : H ⟶ H') : g.hom.app (op p) (unitValue f p) = unitValue (f ≫ g) p :=
  rfl

theorem unitValue_zsmul (a : ℤ) : unitValue (a • f) p = a • unitValue f p :=
  rfl

end Value

section Direct

variable {B : Type*} [Category* B] [Abelian B] [HasExt.{w} B] [HasDerivedCategory B]
  [EnoughInjectives B] {U : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) ⥤ B} [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  {G : B ⥤ Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} [G.Additive] (adj : U ⊣ G)
  {s₀ s' n : ℤ} (hn : s₀ + n = 0) {D : ℕ} (h : s₀ + D = s') {L : B} {b : ι → ℤ}
  {x : ∀ i, Ext (U.obj (constantSheaf F ℓ ∅ (b i))) L D}
  {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι}

variable (x N) in
/-- Some extensions are a basis of the homology of a direct image. Near a point `P` of a chart,
those with an index in `N P` are a basis of the sections. -/
def IsDirectBasis : Prop :=
  IsStalkBasis ℓ ((Plus.homologyFunctor _ n).obj (G.rightDerivedFunctorPlus.obj
    (((Plus.singleFunctor B 0).obj L)⟦s'⟧))) (fun i ↦ (isUnit_natCard k ℓ).unit ^ (-b i))
    (fun i q ↦ (directClass adj hn h (x i)).hom.app (op q) (unitSection q (b i))) N

/-- Bases of extensions near the closed points give a basis of the homology. -/
theorem isDirectBasis_of_isUnitBasis
    (h₁ : ∀ {p q : Chart S F} (f : p ⟶ q) (P : PrimeSpectrum p.ring),
      N (P.comap f.algHom.toRingHom) = N P)
    (h₂ : ∀ {p : Chart S F} {Z : Set (PrimeSpectrum p.ring)}, IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ ∀ P ∈ Z ∩ U, ∀ Q ∈ Z ∩ U, N P = N Q)
    (h₃ : ∀ {p : Chart S F} (P : PrimeSpectrum p.ring), IsClosed {P} →
      ∃ (q : Chart S F) (f : q ⟶ p) (Q : PrimeSpectrum q.ring), Chart.IsEtale f ∧
        Q.comap f.algHom.toRingHom = P ∧ IsUnitBasis x (N Q) Q) :
    IsDirectBasis adj hn h x N :=
  isStalkBasis_directClass x adj hn h h₁ h₂ h₃

/-- A basis of the homology of a complex that is isomorphic to the direct image. -/
theorem IsDirectBasis.exists_isStalkBasis {adj : U ⊣ G} {hn : s₀ + n = 0} {h : s₀ + D = s'}
    (hN : IsDirectBasis adj hn h x N) {K : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
    (e : K ≅ G.rightDerivedFunctorPlus.obj (((Plus.singleFunctor B 0).obj L)⟦s'⟧)) :
    ∃ y : ι → ∀ p : Chart S F, ((Plus.homologyFunctor _ n).obj K).obj.obj (op p),
      IsStalkBasis ℓ ((Plus.homologyFunctor _ n).obj K)
        (fun i ↦ (isUnit_natCard k ℓ).unit ^ (-b i)) y N ∧
      ∀ (i : ι) (f : constantSheaf F ℓ ∅ (b i) ⟶ (Plus.homologyFunctor _ n).obj K),
        f ≫ (Plus.homologyFunctor _ n).map e.hom = directClass adj hn h (x i) →
          ∀ p : Chart S F, y i p = unitValue f p := by
  refine ⟨_, IsStalkBasis.of_iso hN ((Plus.homologyFunctor _ n).mapIso e.symm), fun i f hf p ↦ ?_⟩
  have h₁ := (Iso.eq_comp_inv ((Plus.homologyFunctor _ n).mapIso e)).2 hf
  exact (ConcreteCategory.congr_hom congr(($h₁).hom.app (op p)) (unitSection p (b i))).symm

end Direct

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {s₀ s' n : ℤ} (hn : s₀ + n = 0) {φ : Map T S} (hφ : φ.IsSmooth) {b : ℤ}
  {L : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (s : constantSheaf F ℓ ∅ b ⟶ L)

/-- The extension of the inverse image of a Tate twist that a class of the Tate twists gives. -/
def directExt {d : ℕ} (z : TwistClasses F ℓ T d) (D : ℕ) :
    Ext ((inverseImage hφ ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ (b - d))) L D :=
  (Ext.mk₀ (constantIso F hφ ℓ _).hom).comp ((z.toExt b D).comp (Ext.mk₀ s) (add_zero D))
    (zero_add D)

/-- Some classes of the Tate twists are a basis of the homology of a direct image. -/
def HasClassBasis {d : ι → ℕ} (z : ∀ i, TwistClasses F ℓ T (d i)) {D : ℕ} (h : s₀ + D = s')
    (N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι) : Prop :=
  IsDirectBasis (Adjunction.ofIsLeftAdjoint (inverseImage hφ ℤ_[ℓ])) hn h
    (fun i ↦ directExt hφ s (z i) D) N

end FurtherNotions.WebsterWilliamson

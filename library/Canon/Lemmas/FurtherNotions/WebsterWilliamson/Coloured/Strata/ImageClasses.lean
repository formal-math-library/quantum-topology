import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClassSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClassBases

/-!
# Classes of Tate twists in the homology of direct images

A class of the Tate twists of a quotient stack gives a map from the constant sheaf to a direct image
of the constant sheaf, as a map of degree zero between twists. So it gives sections of a homology
sheaf of the direct image. If the classes of a family are a basis of this homology, then these
sections are a basis near every point.

## Main definitions

* `FurtherNotions.WebsterWilliamson.twistHomology hn f`: the map from a Tate twist to the homology.
* `FurtherNotions.WebsterWilliamson.twistSection hn f p`: the section of the homology.

## Main results

* `FurtherNotions.WebsterWilliamson.ClosedOver.exists_image_iso`: the classes in the direct image of a
  restriction of the constant sheaf.
* `FurtherNotions.WebsterWilliamson.ClosedOver.exists_isStalkBasis`: the basis.
-/

open CategoryTheory DerivedCategory Limits Opposite Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section General

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {O : ℤ → A} {b n : ℤ}
  (hn : 2 * b + n = 0) {K K' : Plus A}

/-- The map to the homology that a map from a twist gives. -/
def twistHomology (f : twist O b ⟶ K) : O b ⟶ (Plus.homologyFunctor A n).obj K :=
  toHomology (((Plus.singleFunctors A).shiftIso (2 * b) n 0 hn).inv.app (O b) ≫ f)

theorem twistHomology_zsmul (a : ℤ) (f : twist O b ⟶ K) :
    twistHomology hn (a • f) = a • twistHomology hn f :=
  map_zsmul (AddMonoidHom.mk' (fun f : twist O b ⟶ K ↦ twistHomology hn f) fun _ _ ↦
    (congrArg toHomology (Preadditive.comp_add ..)).trans (toHomology_add _ _)) a f

theorem twistHomology_comp (f : twist O b ⟶ K) (g : K ⟶ K') :
    twistHomology hn (f ≫ g) = twistHomology hn f ≫ (Plus.homologyFunctor A n).map g :=
  (congrArg toHomology (Category.assoc _ _ _).symm).trans (toHomology_comp _ g)

variable {B : Type*} [Category* B] [Abelian B] [HasExt.{w} B] [HasDerivedCategory B]
  [EnoughInjectives B] {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {G : B ⥤ A} [G.Additive] (adj : U ⊣ G) {O' O'' : ℤ → B} {b' : ℤ}
  {d : ℕ} (h : 2 * b + d = 2 * b')

/-- The map to the homology of a direct image, for an extension that is a product. -/
theorem twistHomology_homEquiv (e : ∀ b, U.obj (O b) ≅ O' b) (y : Ext (O' b) (O' b') d)
    (t : O' b' ⟶ O'' b') : twistHomology hn (adj.derivedPlus.homEquiv _ _
      ((twistIso e b).hom ≫ twistExt y h ≫ twistHom t)) =
    directClass adj hn h ((Ext.mk₀ (e b).hom).comp (y.comp (Ext.mk₀ t) (add_zero d))
      (zero_add d)) := by
  have h₁ := extShift_comp y (Ext.mk₀ t) (add_zero d) h (add_zero (2 * b'))
  have h₂ := extShift_comp (Ext.mk₀ (e b).hom) (y.comp (Ext.mk₀ t) (add_zero d)) (zero_add d)
    (add_zero (2 * b)) h
  rw [extShift_mk₀] at h₁ h₂
  rw [directClass, directMap]
  refine congrArg (fun f ↦ toHomology (_ ≫ adj.derivedPlus.homEquiv _ _ f)) ?_
  exact (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂))

end General

/-- The adjunct of a composite. -/
theorem homEquiv_comp_map_comp_map {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {X : C} {Y Y₁ Y₂ : D} (i : L.obj X ⟶ Y) (f : Y ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (adj.homEquiv _ _ i ≫ R.map f) ≫ R.map g = adj.homEquiv _ _ (i ≫ f ≫ g) := by
  rw [Category.assoc, ← R.map_comp, adj.homEquiv_naturality_right]

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S : QuotientStack k} {β n : ℤ}

section Sections

variable {K K' : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))} (hn : 2 * β + n = 0)
  (f : constantTwist F ℓ S β ⟶ K) (p : Chart S F)

/-- The section of the homology that a map from a twist of the constant sheaf gives. -/
def twistSection : ((Plus.homologyFunctor _ n).obj K).obj.obj (op p) :=
  unitValue (twistHomology hn f) p

theorem map_twistSection (g : K ⟶ K') : ((Plus.homologyFunctor _ n).map g).hom.app (op p)
    (twistSection hn f p) = twistSection hn (f ≫ g) p :=
  (map_unitValue ..).trans (congrArg (unitValue · p) (twistHomology_comp hn f g).symm)

theorem twistSection_zsmul (a : ℤ) : twistSection hn (a • f) p = a • twistSection hn f p :=
  (congrArg (unitValue · p) (twistHomology_zsmul hn a f)).trans (unitValue_zsmul ..)

variable {f p} {g : K ⟶ K'} {x : ((Plus.homologyFunctor _ n).obj K).obj.obj (op p)}

/-- The images of the sections of the homology. -/
theorem homologyMap_eq_zsmul {a : ℤ} {f' : constantTwist F ℓ S β ⟶ K'} (h : f ≫ g = a • f')
    (hx : x = twistSection hn f p) :
    ((Plus.homologyFunctor _ n).map g).hom.app (op p) x = a • twistSection hn f' p := by
  rw [hx, map_twistSection, h, twistSection_zsmul]

theorem homologyMap_eq_zero (h : f ≫ g = 0) (hx : x = twistSection hn f p) :
    ((Plus.homologyFunctor _ n).map g).hom.app (op p) x = 0 :=
  (homologyMap_eq_zsmul hn (a := 0) (f' := 0) (h.trans (zero_smul ..).symm) hx).trans
    (zero_smul ..)

end Sections

/-- The homology of the direct image vanishes in small degrees. -/
theorem ClosedOver.isZero_homology_image (P : ClosedOver S) {b : ℤ} (h : 2 * b + n < 0) :
    IsZero ((Plus.homologyFunctor _ n).obj (P.image F ℓ b)) := by
  have h₁ : (constantTwist F ℓ P.source b).IsGE (-(2 * b)) := Plus.TStructure.t.isGE_shift _ 0 _ _
  have h₂ : (P.image F ℓ b).IsGE (-(2 * b)) := isGE_rightDerivedFunctorPlus
    (inverseImage P.isSmooth ℤ_[ℓ]).rightAdjoint
    (isGE_rightDerivedFunctorPlus _ (isGE_rightDerivedFunctorPlus _ h₁))
  exact Plus.isZero_homology_of_isGE _ (-(2 * b)) n (by lia)

namespace ClosedOver

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {P : ClosedOver S} (hP : P.HasFullSupport) {b : ℤ}
  {L : ℤ → Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ])} {s : constantSheaf F ℓ ∅ b ⟶ L b}
  (hs : IsOpenQuotient (openSubstack_of_hom F P.closed) s)

include hs

/-- The direct image of a restriction of the constant sheaf, and the classes in its homology. -/
theorem exists_image_iso : ∃ e : P.image F ℓ b ≅ (P.direct F ℓ).obj (twist L b),
    ∀ {β n : ℤ} {d : ℕ} (z : TwistClasses F ℓ P.source d) (h : β + d = b) (hn : 2 * β + n = 0)
      (h' : 2 * β + (2 * d : ℕ) = 2 * b),
      twistHomology hn (classSection hP z h) ≫ (Plus.homologyFunctor _ n).map e.hom =
        directClass (Adjunction.ofIsLeftAdjoint (inverseImage P.isSmooth ℤ_[ℓ])) hn h'
          ((Ext.mk₀ (constantIso F P.isSmooth ℓ β).hom).comp
            ((z β b h).comp (Ext.mk₀ s) (add_zero _)) (zero_add _)) := by
  obtain ⟨ε, hε⟩ := exists_sections_iso hP hs
  refine ⟨(P.direct F ℓ).mapIso ε, fun {β n d} z h hn h' ↦ ?_⟩
  refine (twistHomology_comp hn _ _).symm.trans (.trans ?_ (twistHomology_homEquiv hn
    (Adjunction.ofIsLeftAdjoint (inverseImage P.isSmooth ℤ_[ℓ])) h' (constantIso F P.isSmooth ℓ)
      (z β b h) s))
  refine congrArg (twistHomology hn) ((homEquiv_comp_map_comp_map ..).trans ?_)
  refine congrArg ((P.directAdjunction F ℓ).homEquiv _ _) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ε.hom)
    (toSections_naturality hP (twistProduct z h))).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hε)

/-- A basis of classes gives a basis of the homology of the direct image of the constant sheaf. -/
theorem exists_isStalkBasis {s₀ : ℤ} {hn : s₀ + n = 0} {ι : Type*} {d : ι → ℕ}
    {z : ∀ i, TwistClasses F ℓ P.source (d i)} {D : ℕ} {h : s₀ + D = 2 * b}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι}
    (hN : HasClassBasis hn P.isSmooth s z h N) :
    ∃ x : ι → ∀ p : Chart S F, ((Plus.homologyFunctor _ n).obj (P.image F ℓ b)).obj.obj (op p),
      IsStalkBasis ℓ ((Plus.homologyFunctor _ n).obj (P.image F ℓ b))
        (fun i ↦ (isUnit_natCard k ℓ).unit ^ (-(b - d i))) x N ∧
      ∀ (i : ι) {β : ℤ} (hβ : 2 * β + n = 0) (hi : β + d i = b) (p : Chart S F),
        x i p = twistSection hβ (classSection hP (z i) hi) p := by
  obtain ⟨e, he⟩ := exists_image_iso hP hs
  obtain ⟨x, hx, hx'⟩ := IsDirectBasis.exists_isStalkBasis hN e
  refine ⟨x, hx, fun i β hβ hi p ↦ ?_⟩
  obtain rfl : s₀ = 2 * β := by omega
  obtain rfl : β = b - d i := by omega
  obtain rfl : D = 2 * d i := by omega
  have h₁ : (z i).toExt b (2 * d i) = z i (b - d i) b hi := Classes.product_unit (z i) hi
  refine hx' i (twistHomology hn (classSection hP (z i) hi)) ((he (z i) hi hn h).trans ?_) p
  rw [← h₁]
  rfl

end ClosedOver

end FurtherNotions.WebsterWilliamson

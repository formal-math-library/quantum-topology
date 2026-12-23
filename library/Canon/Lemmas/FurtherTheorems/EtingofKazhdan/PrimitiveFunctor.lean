/-
The functor of primitive elements.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.FormalLieBialg
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Generation
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Realisation

/-!
# The functor of primitive elements

Let `k` be a field of characteristic zero.  The cocommutative co-Poisson bimonoids of series that
reduce to an enveloping algebra modulo `ħ` form a category.  The primitive elements give a functor
from this category to the category of Lie bialgebras over `k⟦ħ⟧`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.CoPoissonEnv`: the category of co-Poisson deformations of enveloping
  algebras.
* `FurtherTheorems.EtingofKazhdan.primitiveFunctor`: the functor of primitive elements.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory
open FormalHom (SeriesModule)
open FormalHom.SeriesModule (envObj)
open FurtherTheorems.LieQuantization
open scoped ComonObj MonObj TensorProduct

namespace FurtherTheorems.EtingofKazhdan

/-- A cocommutative bimonoid of series on `U(g)` with a co-Poisson bracket, for a Lie algebra `g`
over `k`, that reduces to `U(g)` modulo `ħ`. -/
structure CoPoissonEnv (k : Type u) [Field k] where
  /-- The Lie algebra `g`. -/
  lie : Type v
  [lieRing : LieRing lie]
  [lieAlgebra : LieAlgebra k lie]
  [bimonObj : BimonObj (envObj k lie)]
  [isCommComonObj : IsCommComonObj (envObj k lie)]
  [coPoissonObj : CoPoissonObj (envObj k lie)]
  isEnvelopingModH : IsEnvelopingModH k lie

namespace CoPoissonEnv

variable {k : Type u} [Field k] (A B C : CoPoissonEnv.{u, v} k)

instance : LieRing A.lie :=
  A.lieRing

instance : LieAlgebra k A.lie :=
  A.lieAlgebra

instance : BimonObj (envObj k A.lie) :=
  A.bimonObj

instance : IsCommComonObj (envObj k A.lie) :=
  A.isCommComonObj

instance : CoPoissonObj (envObj k A.lie) :=
  A.coPoissonObj

/-- Morphisms respect the structure of bimonoid and the co-Poisson bracket. -/
structure Hom where
  /-- The underlying morphism. -/
  hom : envObj k A.lie ⟶ envObj k B.lie
  [isBimonHom : IsBimonHom hom]
  hom_cobracket : CoPoissonObj.cobracket ≫ (hom ⊗ₘ hom) = hom ≫ CoPoissonObj.cobracket

instance category : Category (CoPoissonEnv.{u, v} k) where
  Hom A B := Hom A B
  id A :=
    { hom := 𝟙 _
      isBimonHom := { one_hom := by simp, mul_hom := by simp }
      hom_cobracket := by simp }
  comp F G :=
    { hom := F.hom ≫ G.hom
      isBimonHom :=
        have := F.isBimonHom
        have := G.isBimonHom
        { one_hom := by simp, mul_hom := by simp }
      hom_cobracket := by
        rw [← tensorHom_comp_tensorHom, reassoc_of% F.hom_cobracket, G.hom_cobracket,
          Category.assoc] }

/-- The Lie algebra `g`, as an object of the category of series. -/
abbrev lieObj : SeriesModule.{u, v} k :=
  ⟨ULift.{u} A.lie⟩

variable [CharZero k]

/-- The primitive elements. -/
def primitivePart : PrimitivePart (envObj k A.lie) A.lieObj :=
  (exists_primitivePart_envObj A.isEnvelopingModH (V := A.lieObj) ULift.moduleEquiv).choose

/-- The inclusion of the primitive elements reduces to the inclusion of `g` in `U(g)`. -/
theorem incl_series_zero (x : ULift.{u} A.lie) :
    A.primitivePart.incl.series 0 x = UniversalEnvelopingAlgebra.ι k x.down :=
  (exists_primitivePart_envObj A.isEnvelopingModH (V := A.lieObj) ULift.moduleEquiv).choose_spec x

instance lieBialgObj : LieBialgObj A.lieObj :=
  A.primitivePart.lieBialgObj

end CoPoissonEnv

open CoPoissonEnv

variable (k : Type u) [Field k] [CharZero k]

/-- The functor of primitive elements. -/
def primitiveFunctor : CoPoissonEnv.{u, v} k ⥤ FormalLieBialgCat.{u, v} k where
  obj A := transport (formalLieBialg A.lieObj two_ne_zero) ULift.moduleEquiv
  map {A B} F :=
    ⟨conj ULift.moduleEquiv ULift.moduleEquiv
      (A.primitivePart.map B.primitivePart F.hom).series, by
      have := F.isBimonHom
      exact (isHom_transport_iff _ _ _).mpr ((isHom_formalLieBialg_iff _ _).mpr
        ⟨A.primitivePart.bracket_map B.primitivePart F.hom,
          A.primitivePart.cobracket_map B.primitivePart F.hom F.hom_cobracket⟩)⟩
  map_id A := Subtype.ext <| by
    change conj _ _ (A.primitivePart.map A.primitivePart (𝟙 _)).series = _
    rw [PrimitivePart.map_id, FormalHom.SeriesModule.series_id,
      ← FormalLinearMap.seriesConst_eq_const]
    exact conj_seriesConst_id (k := k) (ULift.moduleEquiv (M := A.lie))
  map_comp {A B C} F G := Subtype.ext <| by
    have := F.isBimonHom
    change conj _ _ (A.primitivePart.map C.primitivePart (F.hom ≫ G.hom)).series = _
    rw [A.primitivePart.map_comp B.primitivePart]
    exact conj_seriesComp (k := k) (ULift.moduleEquiv (M := A.lie))
      (ULift.moduleEquiv (M := B.lie)) (ULift.moduleEquiv (M := C.lie)) _ _

variable {k}

namespace CoPoissonEnv

variable {A B : CoPoissonEnv.{u, v} k}

/-- Every element of `g` is the constant term of a primitive element. -/
theorem exists_incl_series_zero (A : CoPoissonEnv.{u, v} k) (x : A.lie) :
    ∃ v, A.primitivePart.incl.series 0 v = UniversalEnvelopingAlgebra.ι k x :=
  ⟨ULift.up x, A.incl_series_zero _⟩

/-- A morphism is determined by its restriction to the primitive elements. -/
theorem hom_ext {F G : A ⟶ B} (h : A.primitivePart.map B.primitivePart F.hom =
    A.primitivePart.map B.primitivePart G.hom) : F = G := by
  have := F.isBimonHom
  have := G.isBimonHom
  have h' : F.hom = G.hom := A.isEnvelopingModH.monHom_ext A.exists_incl_series_zero <| by
    rw [← A.primitivePart.map_incl B.primitivePart, h, A.primitivePart.map_incl B.primitivePart]
  cases F
  cases G
  cases h'
  rfl

/-- A morphism of monoids that restricts to a morphism of Lie bialgebras between the primitive
elements is a morphism of co-Poisson bimonoids. -/
theorem exists_hom {f : A.lieObj ⟶ B.lieObj}
    (hf : LieBialgObj.cobracket ≫ (f ⊗ₘ f) = f ≫ LieBialgObj.cobracket)
    (F : envObj k A.lie ⟶ envObj k B.lie) [IsMonHom F]
    (hF : A.primitivePart.incl ≫ F = f ≫ B.primitivePart.incl) :
    ∃ G : A ⟶ B, A.primitivePart.map B.primitivePart G.hom = f := by
  have := A.isEnvelopingModH.isBimonHom A.primitivePart B.primitivePart A.exists_incl_series_zero hF
  have h := A.isEnvelopingModH.cobracket_tensorHom A.primitivePart B.primitivePart
    A.exists_incl_series_zero hF hf
  refine ⟨{ hom := F, hom_cobracket := h }, ?_⟩
  rw [PrimitivePart.map, reassoc_of% hF, B.primitivePart.incl_proj, Category.comp_id]

end CoPoissonEnv

instance : (primitiveFunctor.{u, v} k).Faithful where
  map_injective h := hom_ext <| FormalHom.SeriesModule.hom_ext <|
    conj_injective _ _ (congrArg Subtype.val h)

/-- The functor of primitive elements is full if every morphism of Lie algebras from the primitive
elements to a monoid extends to a morphism of monoids. -/
theorem full_primitiveFunctor (h : ∀ (A B : CoPoissonEnv.{u, v} k) (f : A.lieObj ⟶ envObj k B.lie),
    IsLieHom f → ∃ F : envObj k A.lie ⟶ envObj k B.lie,
      IsMonHom F ∧ A.primitivePart.incl ≫ F = f) : (primitiveFunctor.{u, v} k).Full where
  map_surjective {A B} φ := by
    obtain ⟨φ, hφ⟩ := φ
    let f : A.lieObj ⟶ B.lieObj := ⟨conj ULift.moduleEquiv.symm ULift.moduleEquiv.symm φ⟩
    have hf : conj ULift.moduleEquiv ULift.moduleEquiv f.series = φ := conj_conj_symm _ _ φ
    obtain ⟨h1, h2⟩ := (isHom_formalLieBialg_iff _ _).mp
      ((isHom_transport_iff _ _ _).mp (hf.symm ▸ hφ))
    obtain ⟨F, _, hF⟩ := h A B (f ≫ B.primitivePart.incl) <| by
      change _ = _ ≫ commutator _
      rw [reassoc_of% h1, ← tensorHom_comp_tensorHom, Category.assoc]
      exact congrArg ((f ⊗ₘ f) ≫ ·) B.primitivePart.bracket_incl
    obtain ⟨G, hG⟩ := exists_hom h2 F hF
    refine ⟨G, Subtype.ext (Eq.trans ?_ hf)⟩
    rw [← hG]
    rfl

end FurtherTheorems.EtingofKazhdan

end

import Canon.Lemmas.DerivedGeometry.MappingPrestack.HornContraction
import Canon.Lemmas.LanglandsSpectral.HK.Family.TupleArrows
import Canon.Lemmas.LanglandsTheory.SpectralFibration.TupleLifts
import Canon.Lemmas.LanglandsSpectral.RK1.ArrowGrowth

/-!
# Arrows of tuples of Hecke operations

Arrows of these tuples are determined by their starts and their images among the operations and the
animated algebras, and every such image with a start comes from one. The operation of an arrow over
a constant operation is an identification, and arrows over the same arrows of algebras have the
same morphisms of algebras.

## Main results

* `LanglandsTheory.SpectralFibration.exists_tupleArrow`, `tupleArrow_ext`,
  `tupleMorphism_fst_of_const`, `tupleMorphism_snd`.
-/

universe u

open LanglandsSpectral
open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction

noncomputable section

namespace LanglandsTheory.SpectralFibration

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {M : SSet.{u + 1}}

variable (X) in
/-- The tuples have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_heckeTuples :
    IsDiscreteLeftFibration (heckeTuples X).hom :=
  isDiscreteLeftFibration_nerveElements _ _

/-- Arrows out of tuples over given homotopies of operations and algebras exist. -/
theorem exists_tupleArrow (x : M ⟶ (heckeTuples X).left)
    (g : M ⊗ Δ[1] ⟶ nerve HeckeOperation.{u} ⊗ animatedAlgebras k)
    (h : x ≫ (heckeTuples X).hom = ι₀ ≫ g) :
    ∃ r : M ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (heckeTuples X).left,
      r ≫ source _ = x ∧ toHomotopy r ≫ (heckeTuples X).hom = g := by
  have hp := isDiscreteLeftFibration_heckeTuples X
  refine ⟨pullback.lift x (toArrows g) (by rw [h]; exact ((comp_source _).trans
    (congrArg (ι₀ ≫ ·) (toHomotopy_toArrows g))).symm) ≫ hp.arrowsLift, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hp.arrowsLift_source).trans (pullback.lift_fst _ _ _))
  · refine Eq.trans ?_ (toHomotopy_toArrows g)
    rw [toHomotopy, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      Category.assoc, hp.arrowsLift_map, pullback.lift_snd]
    rfl

/-- Arrows of tuples are determined by their sources and their images. -/
theorem tupleArrow_ext {r r' : M ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (heckeTuples X).left}
    (h₀ : r ≫ source _ = r' ≫ source _)
    (h : toHomotopy r ≫ (heckeTuples X).hom = toHomotopy r' ≫ (heckeTuples X).hom) :
    r = r' :=
  toHomotopy_injective (homotopy_ext_of_start (isDiscreteLeftFibration_heckeTuples X) h
    (by rw [← comp_source, ← comp_source, h₀]))

variable (X) in
/-- The operations of chains of tuples. -/
abbrev tupleOperations : nerve (heckeTupleFunctor X).Elements ⟶
    nerve HeckeOperation.{u} :=
  heckeNerveMap (CategoryOfElements.π (heckeTupleFunctor X) ⋙
    CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k))

variable (X) in
/-- The algebras of chains of tuples. -/
abbrev tupleAlgebras : nerve (heckeTupleFunctor X).Elements ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap (CategoryOfElements.π (heckeTupleFunctor X) ⋙
    CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k))

variable (X) in
/-- The operations of the chains of tuples are those of the tuples. -/
theorem tupleChains_operations :
    tupleChains X ≫ tupleOperations X = (heckeTuples X).hom ≫ fst _ _ := by
  refine (show tupleChains X ≫ tupleOperations X =
    (tupleChains X ≫ nerveMap (CategoryOfElements.π _)) ≫ heckeNerveMap
      (CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k)) from rfl).trans ?_
  rw [tupleChains_π, Category.assoc, reducedHeckeChains_fst]

variable (X) in
/-- The algebras of the chains of tuples are the reduced algebras of the tuples. -/
theorem tupleChains_algebras :
    tupleChains X ≫ tupleAlgebras X =
      (heckeTuples X).hom ≫ snd _ _ ≫ animatedAlgebras.reducedPiZero k := by
  refine (show tupleChains X ≫ tupleAlgebras X =
    (tupleChains X ≫ nerveMap (CategoryOfElements.π _)) ≫ nerveMap
      (CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k)) from rfl).trans ?_
  rw [tupleChains_π, Category.assoc, reducedHeckeChains_snd]

/-- The morphism of tuples of an edge. -/
abbrev tupleMorphism {x y : M _⦋0⦌} (e : SSet.Edge x y) (β : M ⟶ (heckeTuples X).left) :
    nerveEquiv ((β ≫ tupleChains X).app _ x) ⟶ nerveEquiv ((β ≫ tupleChains X).app _ y) :=
  nerve.homEquiv (e.map (β ≫ tupleChains X))

/-- Over a constant operation the operation of a tuple morphism is an identification. -/
theorem tupleMorphism_fst_of_const {β : M ⊗ Δ[1] ⟶ (heckeTuples X).left}
    {f : M ⟶ nerve HeckeOperation.{u}}
    (h : β ≫ (heckeTuples X).hom ≫ fst _ _ = fst _ _ ≫ f) (m : M _⦋0⦌) :
    ∃ e, (tupleMorphism (vertexEdge m) β).1.1 = eqToHom e := by
  have h' : (β ≫ tupleChains X) ≫ tupleOperations X = fst _ _ ≫ f := by
    rw [Category.assoc, tupleChains_operations, h]
  have hc := homEquiv_map_congr (vertexEdge m) h'
  have h₁ : nerve.homEquiv ((vertexEdge m).map ((β ≫ tupleChains X) ≫ tupleOperations X)) =
      (tupleMorphism (vertexEdge m) β).1.1 :=
    homEquiv_map_heckeNerveMap (CategoryOfElements.π (heckeTupleFunctor X) ⋙
      CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k))
      ((vertexEdge m).map (β ≫ tupleChains X))
  have hid : ((vertexEdge m).map (fst M Δ[1] ≫ f)).edge =
      (SSet.Edge.id (f.app _ m)).edge := σ_naturality_apply f 0 m
  have h₂ : ∃ e, nerve.homEquiv ((vertexEdge m).map (fst M Δ[1] ≫ f)) = eqToHom e := by
    have aux : ∀ {x y : (nerve HeckeOperation.{u}) _⦋0⦌} (E : SSet.Edge x y)
        (z : (nerve HeckeOperation.{u}) _⦋0⦌), E.edge = (SSet.Edge.id z).edge →
        ∃ e, nerve.homEquiv E = eqToHom e := by
      intro x y E z hE
      obtain rfl : x = z := E.src_eq.symm.trans
        ((congrArg _ hE).trans (SSet.Edge.id z).src_eq)
      obtain rfl : y = x := E.tgt_eq.symm.trans
        ((congrArg _ hE).trans (SSet.Edge.id x).tgt_eq)
      obtain rfl : E = SSet.Edge.id y := SSet.Edge.ext hE
      exact ⟨rfl, nerve.homEquiv_id _⟩
    exact aux _ _ hid
  obtain ⟨e, he⟩ := h₂
  rw [h₁, he, eqToHom_trans] at hc
  have aux : ∀ {a b c : HeckeOperation.{u}} (g : a ⟶ b) (p : b = c) (q : a = c),
      g ≫ eqToHom p = eqToHom q → ∃ e, g = eqToHom e := by
    rintro a b _ g rfl q hg
    exact ⟨q, by simpa using hg⟩
  exact aux _ _ _ hc

/-- Tuple morphisms over the same homotopy of algebras have the same morphisms of algebras. -/
theorem tupleMorphism_snd {β β' : M ⊗ Δ[1] ⟶ (heckeTuples X).left}
    (h : β ≫ (heckeTuples X).hom ≫ snd _ _ = β' ≫ (heckeTuples X).hom ≫ snd _ _)
    (m : M _⦋0⦌) :
    ∃ (e₀ : (nerveEquiv ((β ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m))).1.2 =
        (nerveEquiv ((β' ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m))).1.2)
      (e₁ : (nerveEquiv ((β ≫ tupleChains X).app _ ((ι₁ ≫ 𝟙 _).app _ m))).1.2 =
        (nerveEquiv ((β' ≫ tupleChains X).app _ ((ι₁ ≫ 𝟙 _).app _ m))).1.2),
      (tupleMorphism (vertexEdge m) β).1.2 ≫ eqToHom e₁ =
        eqToHom e₀ ≫ (tupleMorphism (vertexEdge m) β').1.2 := by
  have h' : (β ≫ tupleChains X) ≫ tupleAlgebras X = (β' ≫ tupleChains X) ≫ tupleAlgebras X := by
    rw [Category.assoc, Category.assoc, tupleChains_algebras, reassoc_of% h]
  have hc := homEquiv_map_congr' (vertexEdge m) h'
  have h₁ : ∀ b : M ⊗ Δ[1] ⟶ (heckeTuples X).left,
      nerve.homEquiv ((vertexEdge m).map ((b ≫ tupleChains X) ≫ tupleAlgebras X)) =
        (tupleMorphism (vertexEdge m) b).1.2 := fun b =>
    homEquiv_map_nerveMap' (CategoryOfElements.π (heckeTupleFunctor X) ⋙
      CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k))
      ((vertexEdge m).map (b ≫ tupleChains X))
  rw [h₁, h₁] at hc
  exact ⟨_, _, hc⟩

end LanglandsTheory.SpectralFibration

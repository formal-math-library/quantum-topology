import Canon.Lemmas.DerivedGeometry.MappingPrestack.HornContraction
import Canon.Lemmas.LanglandsSpectral.HK.Family.TupleLifts
import Canon.Lemmas.LanglandsSpectral.RK1.ArrowGrowth

/-!
# Arrows of tuples

Arrows of tuples are determined by their starts and their images among the operations and the
animated algebras, and every such image with a start comes from one. The operation of an arrow over
a constant operation is an identification, and arrows over the same arrows of algebras have the
same morphisms of algebras.

## Main results

* `LanglandsSpectral.exists_tupleArrow`, `LanglandsSpectral.tupleArrow_ext`.
* `LanglandsSpectral.tupleMorphism_fst_of_const`, `LanglandsSpectral.tupleMorphism_snd`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

section

variable {X S M : SSet.{u}}

/-- Homotopies over the same homotopy with the same start into a map with unique lifts from the
first vertex are equal. -/
theorem homotopy_ext_of_start {p : X ⟶ S} (hp : IsDiscreteLeftFibration p)
    {H H' : M ⊗ Δ[1] ⟶ X} (h : H ≫ p = H' ≫ p) (h₀ : ι₀ ≫ H = ι₀ ≫ H') : H = H' := by
  refine hp.hom_ext h fun v => ?_
  obtain hv | hv := prod_stdSimplex_one_vertex v
  · rw [hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) v.1
  · have h₀' := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) v.1
    have hedge : (homotopyEdge H v.1).edge = (homotopyEdge H' v.1).edge := by
      refine hp.simplex_ext ?_ ?_
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) _
      · rw [vertexOf_zero_one, vertexOf_zero_one, (homotopyEdge H v.1).src_eq,
          (homotopyEdge H' v.1).src_eq]
        exact h₀'
    rw [hv]
    exact ((homotopyEdge H v.1).tgt_eq.symm.trans ((congrArg (X.δ 0) hedge).trans
      (homotopyEdge H' v.1).tgt_eq))

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {M : SSet.{u + 1}}

variable (X) in
/-- The tuples have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_operationTuples :
    IsDiscreteLeftFibration (operationTuples X).hom :=
  isDiscreteLeftFibration_nerveElements _ _

/-- Arrows out of tuples over given homotopies of operations and algebras exist. -/
theorem exists_tupleArrow (x : M ⟶ (operationTuples X).left)
    (g : M ⊗ Δ[1] ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k)
    (h : x ≫ (operationTuples X).hom = ι₀ ≫ g) :
    ∃ r : M ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (operationTuples X).left,
      r ≫ source _ = x ∧ toHomotopy r ≫ (operationTuples X).hom = g := by
  have hp := isDiscreteLeftFibration_operationTuples X
  refine ⟨pullback.lift x (toArrows g) (by rw [h]; exact ((comp_source _).trans
    (congrArg (ι₀ ≫ ·) (toHomotopy_toArrows g))).symm) ≫ hp.arrowsLift, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hp.arrowsLift_source).trans (pullback.lift_fst _ _ _))
  · refine Eq.trans ?_ (toHomotopy_toArrows g)
    rw [toHomotopy, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      Category.assoc, hp.arrowsLift_map, pullback.lift_snd]
    rfl

/-- Arrows of tuples are determined by their sources and their images. -/
theorem tupleArrow_ext {r r' : M ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (operationTuples X).left}
    (h₀ : r ≫ source _ = r' ≫ source _)
    (h : toHomotopy r ≫ (operationTuples X).hom = toHomotopy r' ≫ (operationTuples X).hom) :
    r = r' :=
  toHomotopy_injective (homotopy_ext_of_start (isDiscreteLeftFibration_operationTuples X) h
    (by rw [← comp_source, ← comp_source, h₀]))

variable (X) in
/-- The operations of chains of tuples. -/
abbrev tupleOperations : nerve (operationTupleFunctor X).Elements ⟶
    nerve FactorisationOperation.{u + 1} :=
  operationNerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
    CategoryTheory.Prod.fst FactorisationOperation.{u + 1} (CommAlgCat.{u} k))

variable (X) in
/-- The algebras of chains of tuples. -/
abbrev tupleAlgebras : nerve (operationTupleFunctor X).Elements ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
    CategoryTheory.Prod.snd FactorisationOperation.{u + 1} (CommAlgCat.{u} k))

variable (X) in
/-- The operations of the chains of tuples are those of the tuples. -/
theorem tupleChains_operations :
    tupleChains X ≫ tupleOperations X = (operationTuples X).hom ≫ fst _ _ := by
  refine (show tupleChains X ≫ tupleOperations X =
    (tupleChains X ≫ nerveMap (CategoryOfElements.π _)) ≫ operationNerveMap
      (CategoryTheory.Prod.fst FactorisationOperation.{u + 1} (CommAlgCat.{u} k)) from rfl).trans ?_
  rw [tupleChains_π, Category.assoc, reducedChains_fst]

variable (X) in
/-- The algebras of the chains of tuples are the reduced algebras of the tuples. -/
theorem tupleChains_algebras :
    tupleChains X ≫ tupleAlgebras X =
      (operationTuples X).hom ≫ snd _ _ ≫ animatedAlgebras.reducedPiZero k := by
  refine (show tupleChains X ≫ tupleAlgebras X =
    (tupleChains X ≫ nerveMap (CategoryOfElements.π _)) ≫ nerveMap
      (CategoryTheory.Prod.snd FactorisationOperation.{u + 1} (CommAlgCat.{u} k)) from rfl).trans ?_
  rw [tupleChains_π, Category.assoc, reducedChains_snd]

/-- The morphism of tuples of an edge. -/
abbrev tupleMorphism {x y : M _⦋0⦌} (e : SSet.Edge x y) (β : M ⟶ (operationTuples X).left) :
    nerveEquiv ((β ≫ tupleChains X).app _ x) ⟶ nerveEquiv ((β ≫ tupleChains X).app _ y) :=
  nerve.homEquiv (e.map (β ≫ tupleChains X))

/-- The edge of a cylinder at a vertex. -/
abbrev vertexEdge (m : M _⦋0⦌) :
    SSet.Edge ((ι₀ ≫ 𝟙 (M ⊗ Δ[1])).app _ m) ((ι₁ ≫ 𝟙 (M ⊗ Δ[1])).app _ m) :=
  homotopyEdge (𝟙 _) m

/-- Equal morphisms of one edge in a nerve of categories of algebras. -/
theorem homEquiv_map_congr' {C : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D]
    {x y : C _⦋0⦌} (e : SSet.Edge x y) {φ φ' : C ⟶ nerve D} (h : φ = φ') :
    nerve.homEquiv (e.map φ) ≫
        eqToHom (congrArg (fun ψ : C ⟶ nerve D => nerveEquiv (ψ.app _ y)) h) =
      eqToHom (congrArg (fun ψ : C ⟶ nerve D => nerveEquiv (ψ.app _ x)) h) ≫
        nerve.homEquiv (e.map φ') := by
  subst h
  simp

/-- The morphism of an edge under the map of nerves of a functor is the image of its morphism. -/
theorem homEquiv_map_nerveMap' {D D' : Type (u + 1)} [Category.{u} D] [Category.{u} D']
    (G : D ⥤ D') {x y : (nerve.{u, u + 1} D) _⦋0⦌} (e : SSet.Edge x y) :
    nerve.homEquiv (e.map (nerveMap G)) = G.map (nerve.homEquiv e) := by
  simp only [nerve.homEquiv, Equiv.coe_fn_mk, Functor.map_comp, eqToHom_map]
  rfl

/-- Over a constant operation the operation of a tuple morphism is an identification. -/
theorem tupleMorphism_fst_of_const {β : M ⊗ Δ[1] ⟶ (operationTuples X).left}
    {f : M ⟶ nerve FactorisationOperation.{u + 1}}
    (h : β ≫ (operationTuples X).hom ≫ fst _ _ = fst _ _ ≫ f) (m : M _⦋0⦌) :
    ∃ e, (tupleMorphism (vertexEdge m) β).1.1 = eqToHom e := by
  have h' : (β ≫ tupleChains X) ≫ tupleOperations X = fst _ _ ≫ f := by
    rw [Category.assoc, tupleChains_operations, h]
  have hc := homEquiv_map_congr (vertexEdge m) h'
  have h₁ : nerve.homEquiv ((vertexEdge m).map ((β ≫ tupleChains X) ≫ tupleOperations X)) =
      (tupleMorphism (vertexEdge m) β).1.1 :=
    homEquiv_map_operationNerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
      CategoryTheory.Prod.fst FactorisationOperation.{u + 1} (CommAlgCat.{u} k))
      ((vertexEdge m).map (β ≫ tupleChains X))
  have hid : ((vertexEdge m).map (fst M Δ[1] ≫ f)).edge =
      (SSet.Edge.id (f.app _ m)).edge := σ_naturality_apply f 0 m
  have h₂ : ∃ e, nerve.homEquiv ((vertexEdge m).map (fst M Δ[1] ≫ f)) = eqToHom e := by
    have aux : ∀ {x y : (nerve FactorisationOperation.{u + 1}) _⦋0⦌} (E : SSet.Edge x y)
        (z : (nerve FactorisationOperation.{u + 1}) _⦋0⦌), E.edge = (SSet.Edge.id z).edge →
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
  have aux : ∀ {a b c : FactorisationOperation.{u + 1}} (g : a ⟶ b) (p : b = c) (q : a = c),
      g ≫ eqToHom p = eqToHom q → ∃ e, g = eqToHom e := by
    rintro a b _ g rfl q hg
    exact ⟨q, by simpa using hg⟩
  exact aux _ _ _ hc

/-- Tuple morphisms over the same homotopy of algebras have the same morphisms of algebras. -/
theorem tupleMorphism_snd {β β' : M ⊗ Δ[1] ⟶ (operationTuples X).left}
    (h : β ≫ (operationTuples X).hom ≫ snd _ _ = β' ≫ (operationTuples X).hom ≫ snd _ _)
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
  have h₁ : ∀ b : M ⊗ Δ[1] ⟶ (operationTuples X).left,
      nerve.homEquiv ((vertexEdge m).map ((b ≫ tupleChains X) ≫ tupleAlgebras X)) =
        (tupleMorphism (vertexEdge m) b).1.2 := fun b =>
    homEquiv_map_nerveMap' (CategoryOfElements.π (operationTupleFunctor X) ⋙
      CategoryTheory.Prod.snd FactorisationOperation.{u + 1} (CommAlgCat.{u} k))
      ((vertexEdge m).map (b ≫ tupleChains X))
  rw [h₁, h₁] at hc
  exact ⟨_, _, hc⟩

end LanglandsSpectral

import Canon.Lemmas.LanglandsTheory.UnitSection.Point
import Canon.Lemmas.LanglandsTheory.UnitSection.TrivialRoots

/-!
# Trivial chains with roots over tuples of one point, over any operation with one cluster

Over a point of the curve the trivial bundles with the roots of square one form a chain over every
operation whose labels lie in one cluster, all labels at the point.  These are functorial in the
point and natural in maps of operations.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions and results

* `LanglandsTheory.UnitSection.tupleChain`: the chain over a point.
* `LanglandsTheory.UnitSection.tupleChainMap`, `LanglandsTheory.UnitSection.tupleChainMap_comp`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat HopfAlgebra TensorProduct DerivedGeometry

open scoped MonObj

set_option linter.unusedSectionVars false

namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsStatement.RankedDet
  LanglandsStatement.ChainPoint.Sanity

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Maps

variable [IsProper X.hom] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- Maps of chains of trivial bundles over maps of operations compose. -/
theorem trivialChainMap_comp_operations {R S T : CommAlgCat.{u} k}
    {ρ ρ' ρ'' : FactorisationOperation.{u + 1}} (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) (y : Label ρ' → (testScheme S ⟶ X))
    (hy : IsClusterDisjoint X (colour ρ') y) (z : Label ρ'' → (testScheme T ⟶ X))
    (hz : IsClusterDisjoint X (colour ρ'') z) (o : ρ ⟶ ρ') (o' : ρ' ⟶ ρ'') (g : R ⟶ S)
    (g' : S ⟶ T) (h₁ : ∀ i, y i = testHom g ≫ x (labelMap o i))
    (h₂ : ∀ i, z i = testHom g' ≫ y (labelMap o' i))
    (h₃ : ∀ i, z i = testHom (g ≫ g') ≫ x (labelMap (o ≫ o') i)) :
    trivialChainMap H ρ x hx (o ≫ o') (g ≫ g') z hz h₃ =
      ChainPoint.Hom.comp (trivialChainMap H ρ x hx o g y hy h₁)
        (trivialChainMap H ρ' y hy o' g' z hz h₂) := by
  refine ChainPoint.Hom.ext' rfl rfl fun m => ?_
  dsimp only [trivialChain, trivialPoint, trivialChainMap, ChainPoint.Hom.comp,
    SchemeTorsor.MapOver.compOver]
  with_reducible refine trivialMap_functions_comp (X := X) (H := H) _ _ _ _ _ ?e
  exact (Category.id_comp (g ≫ g')).trans (Category.id_comp (g ≫ g')).symm

end Maps

variable [IsAlgClosed k] [CharZero k] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) {ρ σ τ : FactorisationOperation.{u + 1}}

/-- The chain of trivial bundles with the roots of square one, all labels at one point. -/
abbrev tupleChain (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j)
    (e : (pointsStack X (ULift.{u} (Fin 1))).obj) : RootedChainPoint.{u, u + 1} k H X :=
  trivialRoots ρ (fun _ => e.2 ⟨0⟩) (fun i j h => absurd (hρ i j) h) hH

/-- Its maps over maps of operations and of points. -/
def tupleChainMap (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j)
    (hσ : ∀ i j : Label σ, (colour σ).cluster i j) (o : ρ ⟶ σ)
    {e e' : (pointsStack X (ULift.{u} (Fin 1))).obj} (f : e ⟶ e') :
    tupleChain hH hρ e ⟶ tupleChain hH hσ e' :=
  trivialRootsMap ρ (fun _ => e.2 ⟨0⟩) (fun i j h => absurd (hρ i j) h) hH σ
    (fun _ => e'.2 ⟨0⟩) (fun i j h => absurd (hσ i j) h)
    (trivialChainMap H ρ (fun _ => e.2 ⟨0⟩) (fun i j h => absurd (hρ i j) h) o f.1
      (fun _ => e'.2 ⟨0⟩) (fun i j h => absurd (hσ i j) h) fun _ => (congrFun f.2 ⟨0⟩).symm)

/-- They compose. -/
theorem tupleChainMap_comp (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j)
    (hσ : ∀ i j : Label σ, (colour σ).cluster i j) (hτ : ∀ i j : Label τ, (colour τ).cluster i j)
    (o : ρ ⟶ σ) (o' : σ ⟶ τ) {e e' e'' : (pointsStack X (ULift.{u} (Fin 1))).obj} (f : e ⟶ e')
    (g : e' ⟶ e'') :
    tupleChainMap hH hρ hτ (o ≫ o') (f ≫ g) =
      tupleChainMap hH hρ hσ o f ≫ tupleChainMap hH hσ hτ o' g := by
  have hc := trivialChainMap_comp_operations (H := H) (X := X) (fun _ => e.2 ⟨0⟩)
    (fun i j h => absurd (hρ i j) h) (fun _ => e'.2 ⟨0⟩) (fun i j h => absurd (hσ i j) h)
    (fun _ => e''.2 ⟨0⟩) (fun i j h => absurd (hτ i j) h) o o' f.1 g.1
    (fun _ => (congrFun f.2 ⟨0⟩).symm) (fun _ => (congrFun g.2 ⟨0⟩).symm)
    (fun _ => (congrFun (f ≫ g).2 ⟨0⟩).symm)
  refine RootedChainPoint.Hom.ext' hc fun h h' a => ?_
  exact (RootedChainPoint.Hom.comp_root (tupleChainMap hH hρ hσ o f)
    (tupleChainMap hH hσ hτ o' g) h' h'.of_comp (RootSet.isComap_comap _ _) a).symm

/-- Over the identity of a point they are the identity. -/
theorem tupleChainMap_id (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j)
    (e : (pointsStack X (ULift.{u} (Fin 1))).obj) :
    tupleChainMap hH hρ hρ (𝟙 ρ) (𝟙 e) = 𝟙 (tupleChain hH hρ e) := by
  refine RootedChainPoint.Hom.ext' (ChainPoint.Hom.ext' rfl rfl fun m => ?_) fun h h' a => ?_
  · exact trivialMap_comp (ChainPoint.functionsTestHom_comp _ _ _ rfl)
  · obtain rfl := RootSet.isComap_id_iff.1 h'
    rfl

end LanglandsTheory.UnitSection

end

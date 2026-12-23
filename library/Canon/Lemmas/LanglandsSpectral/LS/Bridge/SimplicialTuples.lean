import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.Points
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPoints
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.DiagramClasses
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Tuples of a simplicial algebra as points of a dg algebra

A map `g : A ⟶ Z₀(S ⊗ Ω(Δ^•))` of simplicial algebras takes tuples of `A` to points of `S`: a map
of product-preserving diagrams, natural in both, and a pointwise homotopy equivalence when `g` is
a Moore equivalence.

## Main definitions and results

* `LanglandsSpectral.tuplePoints`, with `tuplePoints_comp_cycleDiagramMap` and
  `map_comp_tuplePoints`;
* `LanglandsSpectral.weakEquivalences_tuplePoints`.
-/

universe u

open CategoryTheory Simplicial Opposite MvPolynomial DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {A A' : SimplicialObject (CommAlgCat.{u} k)}
  {S S' : CommDGAlgCat.{u} k} (g : A ⟶ cycleAlgebra S)

/-- The tuples of `A` at an arity, as points of `S`. -/
def tuplePointsAt (R : (PolynomialAlgebraCat k)ᵒᵖ) :
    ((simplicialPoints k).obj A).obj R ⟶ (cyclePoints S).obj R :=
  ObjectProperty.homMk
    { app := fun x => ↾fun v : Fin R.unop.arity → A.obj x =>
        (aeval (fun i => (g.app x).hom (v i)) : R.unop.Ring →ₐ[k] (cycleAlgebra S).obj x)
      naturality := fun x y θ => by
        refine ConcreteCategory.hom_ext _ _ fun v => ?_
        refine MvPolynomial.algHom_ext fun i => ?_
        show aeval _ (X i) = ((cycleAlgebra S).map θ).hom (aeval _ (X i))
        rw [aeval_X, aeval_X]
        exact NatTrans.naturality_apply g θ ((show Fin R.unop.arity → A.obj x from v) i) }

/-- **The tuples of `A` as points of `S`**, along `g`. -/
def tuplePoints : (ProductDiagram.ofSimplicialAlgebra k).obj A ⟶ cycleDiagram S :=
  ObjectProperty.homMk
    { app := tuplePointsAt g
      naturality := fun R T f => by
        refine InducedCategory.hom_ext (NatTrans.ext (funext fun x =>
          ConcreteCategory.hom_ext _ _ fun v => ?_))
        refine MvPolynomial.algHom_ext fun i => ?_
        show aeval (fun j => (g.app x).hom (substTuple f.unop v j)) (X i) =
          aeval (fun j => (g.app x).hom ((show Fin R.unop.arity → A.obj x from v) j))
            (polyMap f.unop (X i))
        rw [aeval_X]
        exact congrFun (map_substTuple f.unop (g.app x).hom v) i }

/-- Maps of dg algebras after the tuples. -/
theorem tuplePoints_comp_cycleDiagramMap (f : S ⟶ S') :
    tuplePoints g ≫ cycleDiagramMap f = tuplePoints (g ≫ cycleAlgebraMap f) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun R => InducedCategory.hom_ext
    (NatTrans.ext (funext fun x => ConcreteCategory.hom_ext _ _ fun v => ?_))))
  refine MvPolynomial.algHom_ext fun i => ?_
  exact (congrArg (CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom f).app x)).hom
    (aeval_X _ i)).trans (aeval_X (fun j => ((g ≫ cycleAlgebraMap f).app x).hom
      ((show Fin R.unop.arity → A.obj x from v) j)) i).symm

/-- Maps of simplicial algebras before the tuples. -/
theorem map_comp_tuplePoints (h : A' ⟶ A) :
    (ProductDiagram.ofSimplicialAlgebra k).map h ≫ tuplePoints g = tuplePoints (h ≫ g) :=
  rfl

/-- **A Moore equivalence gives a pointwise homotopy equivalence.** -/
theorem weakEquivalences_tuplePoints (hg : IsMooreEquivalence (algebraGroupMap g)) :
    ProductDiagram.weakEquivalences k (tuplePoints g) := by
  intro R
  refine @InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence _ _
    (((ProductDiagram.ofSimplicialAlgebra k).obj A).obj.obj R).2
    ((cycleDiagram S).obj.obj R).2 _ ?_
  let φ : ((((simplicialPoints k).obj A).obj R).obj : SSet.{u}) ⟶ algHomSet A R.unop :=
    { app := fun x => ↾fun v : Fin R.unop.arity → A.obj x =>
        (aeval v : R.unop.Ring →ₐ[k] A.obj x)
      naturality := fun x y θ => ConcreteCategory.hom_ext _ _ fun v => by
        refine MvPolynomial.algHom_ext fun i => ?_
        exact (aeval_X (fun j => (A.map θ).hom ((show Fin R.unop.arity → A.obj x from v) j))
          i).trans
          (congrArg (A.map θ).hom (aeval_X (show Fin R.unop.arity → A.obj x from v) i)).symm }
  let ψ : algHomSet (cycleAlgebra S) R.unop ⟶ pointsSpace S R.unop :=
    { app := fun _ => 𝟙 _ }
  have : ∀ x, IsIso (φ.app x) := fun x => (isIso_iff_bijective _).2
    ⟨fun v w h => funext fun i =>
      ((aeval_X (show Fin R.unop.arity → A.obj x from v) i).symm.trans
        (AlgHom.congr_fun h (X i))).trans (aeval_X (show Fin R.unop.arity → A.obj x from w) i),
    fun a => ⟨fun i => (show R.unop.Ring →ₐ[k] A.obj x from a) (X i),
      MvPolynomial.algHom_ext fun i => aeval_X _ _⟩⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  have : ∀ x, IsIso (ψ.app x) := fun x => by
    show IsIso (𝟙 _)
    infer_instance
  have : IsIso ψ := NatIso.isIso_of_isIso_app ψ
  have e : ((tuplePoints g).hom.app R).hom = φ ≫ algHomSetMap g R.unop ≫ ψ := by
    refine NatTrans.ext (funext fun x => ConcreteCategory.hom_ext _ _ fun v => ?_)
    exact MvPolynomial.algHom_ext fun i =>
      (aeval_X (fun j => (g.app x).hom ((show Fin R.unop.arity → A.obj x from v) j)) i).trans
        (congrArg (g.app x).hom (aeval_X (show Fin R.unop.arity → A.obj x from v) i)).symm
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso φ).comp
    ((isWeakEquivalence_algHomSetMap hg R.unop).comp (HigherCat.isWeakEquivalence_of_isIso ψ))

end LanglandsSpectral

end

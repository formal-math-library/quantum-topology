import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftModel
import Canon.Lemmas.LanglandsSpectral.LS.ShiftTests

/-!
# The projection of the model of `K ⊕ V[1]` to `K`, as an edge

The values in `K` of the points of the model give an edge of animated algebras to `K`.  A map to a
point over `K` has the projection as its evaluation exactly when its image has the class of this
edge.

## Main definitions and results

* `LanglandsSpectral.shiftEvaluationEdge`;
* `LanglandsSpectral.isEvaluationAlong_of_proj_eq`;
* `LanglandsSpectral.edgeClass_map_eq_of_isEvaluationAlong`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MvPolynomial DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open SSet (hoObj edgeClass)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- The map of an edge with the simplex of a map of diagrams is that of its chain.  Stated for any
diagrams, so that the ones at hand are not unfolded. -/
theorem edgeMap_toAnimated_heq {k : Type u} [CommRing k] [Algebra ℚ k] {G G' : ProductDiagram k}
    (f : G ⟶ G') {s t : (animatedAlgebras k) _⦋0⦌} (b : Edge s t)
    (hb : b.edge = (ProductDiagram.toAnimated k).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (w : pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s)
    (x : (animatedAlgebras.piZeroChain ((ProductDiagram.toAnimated k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f))).obj (0 : Fin 2)) (hw : w ≍ x) :
    (edgeMap (animatedAlgebras.piZero k) b).hom w ≍
      ((animatedAlgebras.piZeroChain ((ProductDiagram.toAnimated k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f))).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom x :=
  homEquiv_apply_heq (b.map (animatedAlgebras.piZero k))
    ((animatedAlgebras.piZero k).app (op ⦋1⦌)
      ((ProductDiagram.toAnimated k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (congrArg ((animatedAlgebras.piZero k).app _) hb) w x hw

variable {k : Type u} [CommRing k] [Algebra ℚ k] (K : CommAlgCat.{u} k) (V : Type u)
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V]

/-- **The projection to `K`**, as an edge. -/
def shiftEvaluationEdge : Edge (resolvedPoint (squareZeroShift k K V 1)) (constantVertex K) :=
  ((nerve.edgeMk (evaluationDiagramMap K V)).map (ProductDiagram.toAnimated k)).ofEq
    (toAnimated_algebraVertex_eq _).symm (simplicialPoint_eq (constantSimplicialAlgebra K)).symm

/-- The augmentation of `K ⊕ ΣV` after the comparison is the projection. -/
theorem shiftModelEdge_comp_augmentation :
    edgeClass (shiftModelEdge K V) ≫ edgeClass ((nerve.edgeMk (suspendedAugment K V)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)) =
      edgeClass (shiftEvaluationEdge K V) :=
  shiftModelEdge_augmentation K V

/-- The component of a cycle goes to its value. -/
theorem piZero_evaluationDiagramMap
    (a : zeroCycles (resolvedAlgebra (squareZeroShift k K V 1)).1) :
    ((animatedAlgebras.piZeroChain ((ProductDiagram.toAnimated k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (evaluationDiagramMap K V)))).map
          (homOfLE (Fin.zero_le (1 : Fin 2)))).hom
        (π₀.mk (componentPoint (a := (⟨1⟩ : PolynomialAlgebraCat k))
          (MvPolynomial.aeval fun _ => a)) :
            π₀ (pointsSpace (resolvedAlgebra (squareZeroShift k K V 1)).1 ⟨1⟩)) =
      (π₀.mk (X := (((simplicialPoints k).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)).obj
        (op ⟨1⟩)).obj) (fun _ => shiftEvaluation K V (CommDGAlgCat.toZeroHomology _ a))) := by
  let R := (resolvedAlgebra (squareZeroShift k K V 1)).1
  let x₀ : Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ := (0, op ⟨1⟩)
  let x₁ : Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ := (1, op ⟨1⟩)
  let j : x₀ ⟶ x₁ := (homOfLE (Fin.zero_le (1 : Fin 2)), 𝟙 _)
  have h := valuesFunctor_diagrams_map (k := k) (m := op ⦋1⦌)
    isProductInvariant_componentsFunctor.constant
    (ComposableArrows.mk₁ (evaluationDiagramMap K V)) (x := x₀) (y := x₁) j
  refine Eq.trans ?_
    ((congrArg (fun e => e (π₀.mk (componentPoint (a := (⟨1⟩ : PolynomialAlgebraCat k))
        (MvPolynomial.aeval fun _ => a)) : π₀ (pointsSpace R ⟨1⟩))) h).trans ?_)
  · exact rfl
  · refine congrArg π₀.mk (_root_.funext fun i => ?_)
    refine (bijective_constantCycles K (op ⦋0⦌)).1
      ((constantCycles_evaluationCycles K V _ _).trans (Subtype.ext ?_))
    refine Eq.trans (congrArg (fun c => ((tensorFormsHom
      (resolutionProj _ ≫ splitAugment k K V 1)).app (op ⦋0⦌)).hom.toAlgHom
        (constForms R (op ⦋0⦌) c)) (congrArg Subtype.val (MvPolynomial.aeval_X _ i))) ?_
    exact (tensorMapLinear_tm (resolutionProj _ ≫ splitAugment k K V 1) (𝟙 _) _ _).trans
      (congrArg (fun c : (CommDGAlgCat.ofAlgebra k K).obj.carrier => tm c _)
        (shiftBase_toZeroHomology (resolutionProj _) a).symm)

omit [Algebra ℚ k] [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] in
/-- The constant component, as a class of a constant point. -/
theorem constantComponent_heq {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = constantVertex K) (c : K) :
    π₀.mk (X := (((simplicialPoints k).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)).obj
      (op ⟨1⟩)).obj) (fun _ => c) ≍ constantComponent hσ c :=
  (cast_heq _ _).symm

variable {Y : Prestack k} {σ : Y.points _⦋0⦌}
  (hσ : Y.proj.app _ σ = constantVertex K)
  {p : (algebraFibre Y.obj (squareZeroShift k K V 1)) _⦋0⦌}

include hσ

/-- Along an edge with the simplex of the projection the ring of the point maps by it. -/
theorem edgeMap_shiftEvaluationEdge
    (b : Edge (Y.proj.app _ (resolvedDGPoint p).1.1) (Y.proj.app _ σ))
    (hb : b.edge = (shiftEvaluationEdge K V).edge)
    (z : (resolvedAlgebra (squareZeroShift k K V 1)).1.zeroHomology) :
    (edgeMap (animatedAlgebras.piZero k) b).hom
        (dgPoints.pointRingEquiv (resolvedDGPoint p) z) =
      constantEquiv hσ (shiftEvaluation K V z) := by
  obtain ⟨a, rfl⟩ : ∃ a, CommDGAlgCat.toZeroHomology _ a = z := Ideal.Quotient.mk_surjective z
  refine (congrArg (edgeMap (animatedAlgebras.piZero k) b).hom
    (dgPoints.pointRingEquiv_toZeroHomology (resolvedDGPoint p) a)).trans
      (Eq.trans ?_ (constantEquiv_apply hσ _).symm)
  let x : π₀ (pointsSpace (resolvedAlgebra (squareZeroShift k K V 1)).1 ⟨1⟩) :=
    π₀.mk (componentPoint (a := (⟨1⟩ : PolynomialAlgebraCat k)) (MvPolynomial.aeval fun _ => a))
  have hw : HEq (dgPoints.cycleComponent (resolvedDGPoint p) a) x := cast_heq _ _
  have h₁ := edgeMap_toAnimated_heq (evaluationDiagramMap K V) b hb
    (dgPoints.cycleComponent (resolvedDGPoint p) a) x hw
  exact eq_of_heq ((h₁.trans (heq_of_eq (piZero_evaluationDiagramMap K V a))).trans
    (constantComponent_heq K hσ _))

/-- **An edge over the projection has it as evaluation.** -/
theorem isEvaluationAlong_of_proj_eq (r : Edge (resolvedDGPoint p).1.1 σ)
    (hr : Y.proj.app _ r.edge = (shiftEvaluationEdge K V).edge) :
    dgPoints.IsEvaluationAlong (w := resolvedDGPoint p) (edgeClass r) (shiftEvaluation K V) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  refine (isEvaluationAlong_iff hσ).2 fun z => ?_
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (map_edgeClass_eq r)) _).trans
    (edgeMap_shiftEvaluationEdge K V hσ (r.map Y.proj) hr z)

/-- **With the projection as evaluation the image has its class.** -/
theorem edgeClass_map_eq_of_isEvaluationAlong (r : Edge (resolvedDGPoint p).1.1 σ)
    (hr : dgPoints.IsEvaluationAlong (w := resolvedDGPoint p) (edgeClass r) (shiftEvaluation K V))
    (b : Edge (Y.proj.app _ (resolvedDGPoint p).1.1) (Y.proj.app _ σ))
    (hb : b.edge = (shiftEvaluationEdge K V).edge) :
    edgeClass (r.map Y.proj) = edgeClass b := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  refine edgeClass_eq_of_piZero hσ _ _ (CommAlgCat.hom_ext (AlgHom.ext fun y => ?_))
  obtain ⟨y, rfl⟩ := (dgPoints.pointRingEquiv (resolvedDGPoint p)).surjective y
  exact ((DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (map_edgeClass_eq r).symm) _).trans
    ((isEvaluationAlong_iff hσ).1 hr y)).trans (edgeMap_shiftEvaluationEdge K V hσ b hb y).symm

end LanglandsSpectral

end

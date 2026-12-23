import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.InvertibleEdges
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftFormsEquivalence
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.SimplicialTuples
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibres
import Canon.Lemmas.LanglandsSpectral.LS.ShiftPushforward

/-!
# The model of `K ⊕ V[1]` and `K ⊕ ΣV` as animated algebras

The animated algebra of the model of `K ⊕ V[1]` is isomorphic to that of `K ⊕ ΣV`, naturally, so
that the augmentation of `K ⊕ ΣV` becomes the projection to `K`.

## Main definitions and results

* `LanglandsSpectral.shiftModelEdge`, with `isIso_shiftModelEdge`;
* `LanglandsSpectral.shiftModelEdge_naturality`, `LanglandsSpectral.shiftModelEdge_augmentation`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  MvPolynomial DerivedGeometry
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- Commuting squares of classes depend only on the simplices of the edges. -/
theorem edgeClass_square_of_edge_eq {B : SSet.{u}} {x y z w x' y' z' w' : B _⦋0⦌}
    (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (a' : Edge x' y') (b' : Edge y' w') (c' : Edge x' z') (d' : Edge z' w')
    (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) (hc : c.edge = c'.edge)
    (hd : d.edge = d'.edge) (h : edgeClass a ≫ edgeClass b = edgeClass c ≫ edgeClass d) :
    edgeClass a' ≫ edgeClass b' = edgeClass c' ≫ edgeClass d' := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (B.δ 1) ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (B.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : z = z' := d.src_eq.symm.trans ((congrArg (B.δ 1) hd).trans d'.src_eq)
  obtain rfl : w = w' := b.tgt_eq.symm.trans ((congrArg (B.δ 0) hb).trans b'.tgt_eq)
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  obtain rfl := Edge.ext hc
  obtain rfl := Edge.ext hd
  exact h

/-- Composites of classes depend only on the simplices of the edges. -/
theorem edgeClass_triangle_of_edge_eq {B : SSet.{u}} {x y z x' y' z' : B _⦋0⦌}
    (a : Edge x y) (b : Edge y z) (c : Edge x z) (a' : Edge x' y') (b' : Edge y' z')
    (c' : Edge x' z') (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) (hc : c.edge = c'.edge)
    (h : edgeClass a ≫ edgeClass b = edgeClass c) :
    edgeClass a' ≫ edgeClass b' = edgeClass c' := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (B.δ 1) ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (B.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : z = z' := b.tgt_eq.symm.trans ((congrArg (B.δ 0) hb).trans b'.tgt_eq)
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  obtain rfl := Edge.ext hc
  exact h

/-- An edge between equal vertices has the same simplex.  Stated for any simplicial set, so that
particular edges are not unfolded. -/
theorem edge_eq_ofEq_edge {B : SSet.{u}} {x y x' y' : B _⦋0⦌} (e : Edge x y) (hx : x = x')
    (hy : y = y') : e.edge = (e.ofEq hx hy).edge :=
  rfl

variable {k : Type u} [CommRing k]

/-- The animated algebra of a diagram. -/
abbrev diagramPoint (G : ProductDiagram k) : (animatedAlgebras k) _⦋0⦌ :=
  (ProductDiagram.toAnimated k).app (op ⦋0⦌) (ComposableArrows.mk₀ G)

/-- The animated algebra of a simplicial algebra. -/
abbrev simplicialPoint (A : SimplicialObject (CommAlgCat.{u} k)) : (animatedAlgebras k) _⦋0⦌ :=
  (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)

/-- The animated algebra of a simplicial algebra is that of its tuples. -/
theorem simplicialPoint_eq (A : SimplicialObject (CommAlgCat.{u} k)) :
    simplicialPoint A = diagramPoint ((ProductDiagram.ofSimplicialAlgebra k).obj A) := by
  show (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) _ = _
  rw [← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
  exact congrArg ((ProductDiagram.toAnimated k).app _) (ComposableArrows.ext₀ rfl)

/-- The edge of a map of simplicial algebras is that of its map of tuples. -/
theorem simplicialEdge_eq {A B : SimplicialObject (CommAlgCat.{u} k)} (f : A ⟶ B) :
    ((nerve.edgeMk f).map (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge =
      ((nerve.edgeMk ((ProductDiagram.ofSimplicialAlgebra k).map f)).map
        (ProductDiagram.toAnimated k)).edge := by
  show (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌) _ = _
  rw [← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
  exact congrArg ((ProductDiagram.toAnimated k).app _)
    (nerveMap_app_mk₁ (ProductDiagram.ofSimplicialAlgebra k) f)

variable (K : CommAlgCat.{u} k) (V : Type u) [AddCommGroup V]
  [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]

/-- The simplicial algebra `K ⊕ ΣV`. -/
abbrev suspendedAlgebra : SimplicialObject (CommAlgCat.{u} k) :=
  (suspendedModules K).obj (ModuleCat.of K V) ⋙ squareZeroOfModule K

/-- The augmentation of `K ⊕ ΣV`. -/
abbrev suspendedAugment : suspendedAlgebra K V ⟶ constantSimplicialAlgebra K :=
  (simplicialAugmentation K).app ((suspendedModules K).obj (ModuleCat.of K V))

/-- The augmentation, as the path of animated algebras. -/
theorem yonedaEquiv_augmentationPath (M : SimplicialObject (ModuleCat.{u} K)) :
    SSet.yonedaEquiv (augmentationPath M) =
      ((nerve.edgeMk (C := SimplicialObject (CommAlgCat.{u} k))
        (show M ⋙ squareZeroOfModule K ⟶ constantSimplicialAlgebra K from
          (simplicialAugmentation K).app M)).map
          (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge := by
  rw [augmentationPath, augmentations, MonoidalClosed.uncurry_curry]
  refine congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  simp [InfinityCat.nerveHomotopy]
  rfl

variable [Algebra ℚ k]

/-- The tuples of `K ⊕ ΣV` among the points of `K ⊕ V[1]`, on classes. -/
theorem isIso_tuplePoints_shiftSimplicialMap :
    IsIso ((diagramClasses k).map (tuplePoints (shiftSimplicialMap K V))) :=
  isIso_diagramClasses_map _
    (weakEquivalences_tuplePoints _ (isMooreEquivalence_shiftSimplicialMap K V))

/-- The class of the comparison. -/
def shiftModelClass : (diagramClasses k).obj
      (cycleDiagram (resolvedAlgebra (squareZeroShift k K V 1)).1) ⟶
    (diagramClasses k).obj ((ProductDiagram.ofSimplicialAlgebra k).obj (suspendedAlgebra K V)) :=
  have := isIso_tuplePoints_shiftSimplicialMap K V
  (diagramClasses k).map (cycleDiagramMap (resolutionProj _)) ≫
    inv ((diagramClasses k).map (tuplePoints (shiftSimplicialMap K V)))

/-- It commutes with the maps to the points of `K ⊕ V[1]`. -/
theorem shiftModelClass_comp :
    shiftModelClass K V ≫ (diagramClasses k).map (tuplePoints (shiftSimplicialMap K V)) =
      (diagramClasses k).map (cycleDiagramMap (resolutionProj _)) := by
  rw [shiftModelClass, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- It is invertible. -/
theorem isIso_shiftModelClass : IsIso (shiftModelClass K V) := by
  have := isIso_tuplePoints_shiftSimplicialMap K V
  have : IsIso ((diagramClasses k).map
      (cycleDiagramMap (resolutionProj (squareZeroShift k K V 1)))) :=
    isIso_diagramClasses_map_cycleDiagramMap
      (fun i hi => eq_bot_iff.2 fun a ha => (Submodule.mem_bot k).2
        (eq_zero_of_isSemifree_of_neg (resolvedAlgebra (squareZeroShift k K V 1)).2 i hi a ha))
      (squareZeroShift_connective k K V zero_le_one)
      (isHomologyBijective_of_surjective _ (surjective_resolutionProj _ eq_zero_of_neg_shift)
        (resolutionProj_exists_primitive _))
  unfold shiftModelClass
  infer_instance

/-- **The comparison**, as an edge of animated algebras. -/
def shiftModelEdge : Edge (resolvedPoint (squareZeroShift k K V 1))
    (simplicialPoint (suspendedAlgebra K V)) :=
  have := animatedAlgebras.quasicategory k
  (TwoCells.exists_homMk_eq (x := diagramPoint
      (cycleDiagram (resolvedAlgebra (squareZeroShift k K V 1)).1))
    (y := diagramPoint ((ProductDiagram.ofSimplicialAlgebra k).obj (suspendedAlgebra K V)))
    (shiftModelClass K V)).choose.ofEq
      (toAnimated_algebraVertex_eq _).symm (simplicialPoint_eq _).symm

/-- An edge with the class of the comparison. -/
theorem exists_edge_shiftModelClass :
    ∃ e : Edge (diagramPoint (cycleDiagram (resolvedAlgebra (squareZeroShift k K V 1)).1))
        (diagramPoint ((ProductDiagram.ofSimplicialAlgebra k).obj (suspendedAlgebra K V))),
      edgeClass e = shiftModelClass K V ∧ e.edge = (shiftModelEdge K V).edge := by
  have := animatedAlgebras.quasicategory k
  exact ⟨_, (TwoCells.exists_homMk_eq (x := diagramPoint
      (cycleDiagram (resolvedAlgebra (squareZeroShift k K V 1)).1))
    (y := diagramPoint ((ProductDiagram.ofSimplicialAlgebra k).obj (suspendedAlgebra K V)))
    (shiftModelClass K V)).choose_spec,
    edge_eq_ofEq_edge _ (toAnimated_algebraVertex_eq _).symm (simplicialPoint_eq _).symm⟩

/-- The comparison is invertible. -/
theorem isIso_shiftModelEdge : IsIso (edgeClass (shiftModelEdge K V)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he, hedge⟩ := exists_edge_shiftModelClass K V
  refine (isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.isInvertibleEdge_of_edge_eq hedge
    ((isInvertibleEdge_iff_isIso_class e).2 ?_))
  exact (congrArg (fun c => IsIso c) he).mpr (isIso_shiftModelClass K V)

/-- **The comparison is natural.** -/
theorem shiftModelEdge_naturality {K' : CommAlgCat.{u} k} {V' : Type u} [AddCommGroup V']
    [Module k V'] [Module K' V'] [Module K'ᵐᵒᵖ V'] [IsCentralScalar K' V'] [IsScalarTower k K' V']
    (h : squareZeroShift k K V 1 ⟶ squareZeroShift k K' V' 1)
    (φ : (resolvedAlgebra (squareZeroShift k K V 1)).1 ⟶
      (resolvedAlgebra (squareZeroShift k K' V' 1)).1)
    (hφ : φ ≫ resolutionProj _ = resolutionProj _ ≫ h)
    (F : suspendedAlgebra K V ⟶ suspendedAlgebra K' V')
    (hF : F ≫ shiftSimplicialMap K' V' = shiftSimplicialMap K V ≫ cycleAlgebraMap h) :
    edgeClass (shiftModelEdge K V) ≫
        edgeClass ((nerve.edgeMk F).map (animatedAlgebras.ofSimplicialAlgebraFunctor k)) =
      edgeClass ((algebraEdge φ).map (toAnimated k)) ≫ edgeClass (shiftModelEdge K' V') := by
  obtain ⟨e, he, hedge⟩ := exists_edge_shiftModelClass K V
  obtain ⟨e', he', hedge'⟩ := exists_edge_shiftModelClass K' V'
  let ψ := (diagramClasses k).map ((ProductDiagram.ofSimplicialAlgebra k).map F)
  have hsq : shiftModelClass K V ≫ ψ =
      (diagramClasses k).map (cycleDiagramMap φ) ≫ shiftModelClass K' V' := by
    have := isIso_tuplePoints_shiftSimplicialMap K' V'
    refine (cancel_mono ((diagramClasses k).map (tuplePoints (shiftSimplicialMap K' V')))).1 ?_
    rw [Category.assoc, Category.assoc, shiftModelClass_comp, ← Functor.map_comp,
      ← Functor.map_comp, map_comp_tuplePoints, hF, ← tuplePoints_comp_cycleDiagramMap,
      Functor.map_comp, ← Category.assoc, shiftModelClass_comp, ← Functor.map_comp,
      ← cycleDiagramMap_comp, ← cycleDiagramMap_comp, hφ]
  exact edgeClass_square_of_edge_eq e
    ((nerve.edgeMk ((ProductDiagram.ofSimplicialAlgebra k).map F)).map
      (ProductDiagram.toAnimated k))
    ((nerve.edgeMk (cycleDiagramMap φ)).map (ProductDiagram.toAnimated k)) e'
    _ _ _ _ hedge (simplicialEdge_eq F).symm (toAnimated_algebraEdge_eq φ).symm hedge'
    ((congrArg (· ≫ _) he).trans (hsq.trans (congrArg (_ ≫ ·) he'.symm)))

/-- The value of a cycle of degree zero of the model in `K`. -/
def evaluationCycles (d : SimplexCategoryᵒᵖ) :
    (cycleAlgebra (resolvedAlgebra (squareZeroShift k K V 1)).1).obj d →ₐ[k] K :=
  (AlgEquiv.ofBijective ((constantCycles K).app d).hom
    (bijective_constantCycles K d)).symm.toAlgHom.comp
      ((cycleAlgebraMap (resolutionProj _ ≫ splitAugment k K V 1)).app d).hom

/-- The value, as a cycle. -/
theorem constantCycles_evaluationCycles (d : SimplexCategoryᵒᵖ)
    (z : (cycleAlgebra (resolvedAlgebra (squareZeroShift k K V 1)).1).obj d) :
    ((constantCycles K).app d).hom (evaluationCycles K V d z) =
      ((cycleAlgebraMap (resolutionProj _ ≫ splitAugment k K V 1)).app d).hom z :=
  (AlgEquiv.ofBijective ((constantCycles K).app d).hom
    (bijective_constantCycles K d)).apply_symm_apply _

/-- The value does not change along the simplices. -/
theorem evaluationCycles_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (z : (cycleAlgebra (resolvedAlgebra (squareZeroShift k K V 1)).1).obj d) :
    evaluationCycles K V d'
        (((cycleAlgebra (resolvedAlgebra (squareZeroShift k K V 1)).1).map θ).hom z) =
      evaluationCycles K V d z := by
  refine (bijective_constantCycles K d').1 ((constantCycles_evaluationCycles K V d' _).trans ?_)
  refine (NatTrans.naturality_apply _ θ z).trans ?_
  refine ((congrArg ((cycleAlgebra (CommDGAlgCat.ofAlgebra k K)).map θ).hom
    (constantCycles_evaluationCycles K V d z)).symm).trans ?_
  exact (NatTrans.naturality_apply (constantCycles K) θ _).symm

/-- Points of the model go to their values in `K`. -/
def evaluationDiagramMap :
    cycleDiagram (resolvedAlgebra (squareZeroShift k K V 1)).1 ⟶
      (ProductDiagram.ofSimplicialAlgebra k).obj (constantSimplicialAlgebra K) :=
  ObjectProperty.homMk
    { app := fun b => ObjectProperty.homMk
        { app := fun d => ↾fun (g : b.unop.Ring →ₐ[k]
              (cycleAlgebra (resolvedAlgebra (squareZeroShift k K V 1)).1).obj d) =>
            (fun i => evaluationCycles K V d (g (X i)) : Fin b.unop.arity → K)
          naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun g =>
            _root_.funext fun i => evaluationCycles_map K V θ _ }
      naturality := fun b b' φ => by
        refine InducedCategory.hom_ext (NatTrans.ext (_root_.funext fun d =>
          ConcreteCategory.hom_ext _ _ fun g => _root_.funext fun i => ?_))
        let g' : b.unop.Ring →ₐ[k]
          (cycleAlgebra (resolvedAlgebra (squareZeroShift k K V 1)).1).obj d := g
        exact AlgHom.congr_fun (MvPolynomial.aeval_unique ((evaluationCycles K V d).comp g'))
          (polyMap φ.unop (X i)) }

/-- **The augmentation is the value in `K`.** -/
theorem shiftModelEdge_augmentation :
    edgeClass (shiftModelEdge K V) ≫ edgeClass ((nerve.edgeMk (suspendedAugment K V)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)) =
      edgeClass (((nerve.edgeMk (evaluationDiagramMap K V)).map
        (ProductDiagram.toAnimated k)).ofEq (toAnimated_algebraVertex_eq _).symm
          (simplicialPoint_eq (constantSimplicialAlgebra K)).symm) := by
  obtain ⟨e, he, hedge⟩ := exists_edge_shiftModelClass K V
  have : IsIso ((diagramClasses k).map (tuplePoints (constantCycles K))) :=
    isIso_diagramClasses_map _ (weakEquivalences_tuplePoints _
      (IsMooreEquivalence.of_bijective fun d => bijective_constantCycles K d))
  have hcl : shiftModelClass K V ≫
      (diagramClasses k).map ((ProductDiagram.ofSimplicialAlgebra k).map (suspendedAugment K V)) =
        (diagramClasses k).map (evaluationDiagramMap K V) := by
    refine (cancel_mono ((diagramClasses k).map (tuplePoints (constantCycles K)))).1 ?_
    rw [Category.assoc, ← Functor.map_comp, map_comp_tuplePoints, ← shiftSimplicialMap_augment,
      ← tuplePoints_comp_cycleDiagramMap, Functor.map_comp, ← Category.assoc, shiftModelClass_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← cycleDiagramMap_comp]
    refine congrArg (diagramClasses k).map ?_
    refine ObjectProperty.hom_ext _ (NatTrans.ext (_root_.funext fun b => InducedCategory.hom_ext
      (NatTrans.ext (_root_.funext fun d => ConcreteCategory.hom_ext _ _ fun g => ?_))))
    let g' : b.unop.Ring →ₐ[k]
      (cycleAlgebra (resolvedAlgebra (squareZeroShift k K V 1)).1).obj d := g
    refine MvPolynomial.algHom_ext fun i => ?_
    exact ((aeval_X (fun j => ((constantCycles K).app d).hom
      (evaluationCycles K V d (g' (X j)))) i).trans
        (constantCycles_evaluationCycles K V d (g' (X i)))).symm
  exact edgeClass_triangle_of_edge_eq e
    ((nerve.edgeMk ((ProductDiagram.ofSimplicialAlgebra k).map (suspendedAugment K V))).map
      (ProductDiagram.toAnimated k))
    ((nerve.edgeMk (evaluationDiagramMap K V)).map (ProductDiagram.toAnimated k))
    _ _ _ hedge (simplicialEdge_eq (suspendedAugment K V)).symm
      (edge_eq_ofEq_edge _ (toAnimated_algebraVertex_eq _).symm
      (simplicialPoint_eq (constantSimplicialAlgebra K)).symm)
    ((congrArg (· ≫ _) he).trans hcl)

end LanglandsSpectral

end

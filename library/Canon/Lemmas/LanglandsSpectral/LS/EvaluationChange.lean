import Canon.Lemmas.DerivedGeometry.PointEvaluationEquiv
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.LanglandsSpectral.LS.PointClasses

/-!
# Evaluation along maps of points over maps of algebras

An edge of points over the map of constant simplicial algebras of `γ : K ⟶ K'` takes constants by
`γ`; so evaluations along maps to its source compose with it.

## Main results

* `LanglandsSpectral.pointMap_constantEdge`;
* `LanglandsSpectral.isEvaluationAlong_comp_constantEdge`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {K K' : CommAlgCat.{u} k}
  {σ σ' : Y.points _⦋0⦌}

omit [Algebra ℚ k] in
/-- Over the map of constants of `γ` the ring of a point maps by `γ`. -/
theorem pointMap_constantEdge (hσ : Y.proj.app _ σ = constantVertex K)
    (hσ' : Y.proj.app _ σ' = constantVertex K') (r : Edge σ σ') (γ : K ⟶ K')
    (hr : Y.proj.app _ r.edge = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map γ))) (c : K) :
    (pointMap (animatedAlgebras.piZero k) Y.proj r).hom (constantComponent hσ c) =
      constantComponent hσ' (γ.hom c) := by
  let s : ComposableArrows (ProductDiagram k) 1 := ComposableArrows.mk₁
    ((ProductDiagram.ofSimplicialAlgebra k).map ((Functor.const SimplexCategoryᵒᵖ).map γ))
  have hτ : Y.proj.app _ r.edge = (ProductDiagram.toAnimated k).app (op ⦋1⦌) s :=
    hr.trans ((congrArg (fun m : nerve (SimplicialObject (CommAlgCat.{u} k)) ⟶ animatedAlgebras k =>
      m.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map γ)))
        (nerveMap_ofSimplicialAlgebra_comp_toAnimated (k := k)).symm).trans
          (congrArg ((ProductDiagram.toAnimated k).app _) (CategoryTheory.nerveMap_app_mk₁ _ _)))
  let v : π₀ ((((simplicialPoints k).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)).obj
      (op ⟨1⟩)).obj) := π₀.mk (fun _ => c)
  refine eq_of_heq (((Prestack.pointMap_apply_heq r _ hτ (constantComponent hσ c) v
    (cast_heq _ _)).trans (heq_of_eq ?_)).trans (cast_heq _ _).symm)
  let x₀ : Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ := (0, op ⟨1⟩)
  let x₁ : Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ := (1, op ⟨1⟩)
  let j : x₀ ⟶ x₁ := (homOfLE (Fin.zero_le (1 : Fin 2)), 𝟙 _)
  have h := valuesFunctor_diagrams_map (k := k) (m := op ⦋1⦌)
    isProductInvariant_componentsFunctor.constant s (x := x₀) (y := x₁) j
  refine Eq.trans ?_ ((congrArg (fun e => e v) h).trans ?_)
  · exact rfl
  · refine congrArg π₀.mk (funext fun i => congrArg γ.hom ?_)
    rw [show ((s.obj x₀.1).obj.map j.2) = 𝟙 _ from (s.obj x₀.1).obj.map_id _]
    rfl

/-- **Evaluation composes with an edge over a map of algebras.** -/
theorem isEvaluationAlong_comp_constantEdge (hσ' : Y.proj.app _ σ' = constantVertex K')
    (r : Edge σ σ') (γ : K ⟶ K')
    (hr : Y.proj.app _ r.edge = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map γ)))
    {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj v.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ) :
    dgPoints.IsEvaluationAlong (h ≫ edgeClass r) (γ.hom.comp θ) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨hσ, -⟩ := id hh
  refine (isEvaluationAlong_iff hσ').2 fun z => ?_
  have hz := (isEvaluationAlong_iff hσ).1 hh z
  refine (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((pointRingFunctor
    (animatedAlgebras.piZero k) Y.proj).map_comp h (edgeClass r))) _).trans ?_
  refine (congrArg ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map (edgeClass r)).hom
    (hz.trans (constantEquiv_apply hσ _))).trans ?_
  refine (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    (pointRingFunctor_map_homMk _ _ r)) _).trans ?_
  exact (pointMap_constantEdge hσ hσ' r γ hr _).trans (constantEquiv_apply hσ' _).symm

section Family

variable {C : Type (u + 1)} [Category.{u} C] {P : ObjectProperty (CommAlgCat.{u} k)}
  (F : C ⥤ P.FullSubcategory)
  {e : (nerve C : SSet.{u + 1}) ⟶ Limits.pullback Y.proj
    (nerveMap (P.ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)}
  (he : e ≫ Limits.pullback.snd _ _ = nerveMap F)
include he

omit [Algebra ℚ k] in
/-- The points of a family over constant algebras lie over constant vertices. -/
theorem proj_familyVertex (A : C) :
    Y.proj.app _ ((e ≫ Limits.pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) =
      constantVertex (F.obj A).1 := by
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ A))
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) Limits.pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he))))).trans ?_
  exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- Evaluation composes with the edge of a map in a family of points over constant algebras. -/
theorem isEvaluationAlong_comp_familyEdge {A A' : C} (m : A ⟶ A')
    {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj v.1.1 ⟶
      hoObj ((e ≫ Limits.pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A))}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] (F.obj A).1}
    (hh : dgPoints.IsEvaluationAlong h θ) :
    dgPoints.IsEvaluationAlong
      (h ≫ edgeClass ((nerve.edgeMk m).map (e ≫ Limits.pullback.fst _ _)))
      ((P.ι.map (F.map m)).hom.comp θ) := by
  refine isEvaluationAlong_comp_constantEdge (proj_familyVertex F he A') _ (P.ι.map (F.map m)) ?_
    hh
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ m))
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) Limits.pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he))))).trans
    (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)) ?_)
  exact (congrArg _ (CategoryTheory.nerveMap_app_mk₁ F m)).trans
    (CategoryTheory.nerveMap_app_mk₁ _ _)

end Family

end LanglandsSpectral

end

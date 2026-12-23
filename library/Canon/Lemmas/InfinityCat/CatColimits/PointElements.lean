import Canon.Lemmas.InfinityCat.CatColimits.ElementsCocone
import Canon.Lemmas.InfinityCat.CatColimits.CoconeOfMap
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.IsofibrationExamples

/-!
# The elements of a diagram on a point

The simplicial set of elements of a diagram with one vertex is equivalent to the
infinity-category at the vertex, all its transport edges are invertible, and the cocone into
elements takes a simplex of the value to its image under this equivalence, for every chain of
paths.

## Main results

* `InfinityCat.coconeElement_point`
* `InfinityCat.isEquivalence_inclusion_point`
* `InfinityCat.isInvertibleEdge_of_isTransportEdge_point`
-/

universe u

open CategoryTheory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

/-- The vertex of the point. -/
abbrev pointShapeVertex : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm 0

variable (q : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ CatInfty.{u})

/-- The cocone into elements over a point: every chain takes a simplex of the value to the
constant element at it. -/
theorem coconeElement_point {e d : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{u}).obj e)
    (j : Idx.{u} e) (v : (Chains (↑j : WithTop (Idx.{u} e)) ⊤).obj d)
    (x : (CatObj.forget.obj ((coconeValue q σ).obj ⟨j⟩)).obj d)
    (x' : (elements.value CatObj.forget q pointShapeVertex).obj d)
    (hx : (⟨(coconeValue q σ).obj ⟨j⟩, x⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨vertexValue q pointShapeVertex, x'⟩) :
    coconeElement CatObj.forget q σ j v x = (catElements.inclusion q pointShapeVertex).app d x' := by
  refine catElements_ext (p := q) (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)) fun d' J t => ?_
  refine (sigma_diagram_congr (NatTrans.naturality_apply q (lastOperator v) ⟨σ⟩)
    (elements.mkSimplex_heq CatObj.forget q σ (lastOperator v) _) J t).trans ?_
  refine Eq.trans ?_ (sigma_diagram_congr (c' := ElementCone.ofValue _ x')
    (NatTrans.naturality_apply q (SimplexCategory.const d.unop ⦋0⦌ 0 ≫ 𝟙 _).op ⟨pointShapeVertex⟩)
    (eqRec_heq _ _) J t).symm
  refine (sigma_act_of_degenerate (p := q) (x := σ) (s := pointShapeVertex) (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    (t ⋙ stagePath v _ (isLastIndex_lastOperator v) ⟨J⟩)
    (((coconeValue q σ).obj ⟨j⟩).carrier.map (startHom t).op x)).trans ?_
  exact CatObj.map_congr (startHom t).op hx

/-- The inclusion of the value at the vertex in the elements is an equivalence. -/
theorem isEquivalence_inclusion_point : IsEquivalence (catElements.inclusion q pointShapeVertex) := by
  have h : fibre (catElements.proj q) pointShapeVertex = ⊤ := top_le_iff.1 fun d x _ =>
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const d.unop ⦋0⦌ 0, stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  have hE := isEquivalence_fibreInclusion q pointShapeVertex
  have : Quasicategory (fibre (catElements.proj q) pointShapeVertex : SSet.{u}) := hE.2.1
  have : IsIso (fibre (catElements.proj q) pointShapeVertex).ι := by
    rw [h]
    infer_instance
  exact hE.comp (isEquivalence_of_isIso (fibre (catElements.proj q) pointShapeVertex).ι)

/-- The transport edges over a point are invertible. -/
theorem isInvertibleEdge_of_isTransportEdge_point {c : (catElements q) _⦋1⦌}
    (hc : IsTransportEdge CatObj.forget q c) : (catElements q).IsInvertibleEdge c :=
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  IsCoCartesianEdge.isInvertibleEdge_of_base (innerFibration_catElementsProj (p := q))
    (Edge.mk' c) ((isCoCartesianEdge_iff_isTransportEdge q).2 hc)
    ((congrArg _ (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _) :
      (catElements.proj q).app _ c = (Δ[0] : SSet.{u}).σ 0 pointShapeVertex)).mpr
        (SSet.isInvertibleEdge_degenerateEdge _ _))

end InfinityCat

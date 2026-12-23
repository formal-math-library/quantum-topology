import Canon.Lemmas.InfinityCat.BarRealization.FunctorSpaces
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.CocontinuousLegs
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.FullParts
import Canon.Lemmas.InfinityCat.Proofs.TensorRestriction

/-!
# Cocontinuous functors out of the elements of a diagram

Composition with the cocone of a functor out of the elements of a diagram, on the cocones with a
given apex and cocontinuous legs, is restriction along this functor on spaces of cocontinuous
functors.

## Main definitions and results

* `InfinityCat.BarRealization.cocontinuousOnValues`: the functors out of the elements that invert
  transport and are cocontinuous on every value.
* `InfinityCat.BarRealization.isEquivalenceBetween_compositeFibre_iff`
-/

universe w u

open CategoryTheory SimplicialCategory Simplicial Opposite SSet Limits
open MonoidalClosed (pre)

namespace InfinityCat.BarRealization

variable {K : SSet.{u}}

/-- The functors out of the elements of a diagram that invert the transport edges and preserve small
colimits on every value. -/
def cocontinuousOnValues (q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (E : SSet.{u}) :
    Set (((ihom (catElements q)).obj E) _⦋0⦌) :=
  invertingVertices (IsTransportEdge CatObj.forget q) E ∩
    {G | ∀ k : K _⦋0⦌, SSet.PreservesSmallColimits.{w} (catElements.inclusion q k ≫ homOfVertex G)}

variable {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {C : Over K} {L T : CatObj.{u}}
  {Q : SSet.{u} → Prop}

/-- **Composition with a cocone on cocontinuous functors**: it is an equivalence on the cocones with
apex `T` and cocontinuous legs exactly when restriction is one from the space of cocontinuous
functors `L ⟶ T` to that of the functors out of the elements that invert transport and are
cocontinuous on every value. -/
theorem isEquivalenceBetween_compositeFibre_iff (i : overElements p C ⟶ L.carrier)
    (hi : InvertsTransport (overDiagram p C) i)
    (hp : ∀ k : C.left _⦋0⦌, Q (CatInfty.obj ((overDiagram p C).app _ ⟨k⟩)).obj)
    (hL : Q L.carrier) (hT : Q T.carrier) :
    IsEquivalenceBetween (compositeFibre i hi T)
        (fibreLegsIn (apexMap L) (apexMap T) (cocontinuousEdges.{w} Q))
        (fibreLegsIn (overDiagram p C) (apexMap T) (cocontinuousEdges.{w} Q)) ↔
      ∃ R : (functorSpace (cocontinuousMaps.{w} L.carrier T.carrier) : SSet.{u}) ⟶
          (functorSpace (cocontinuousOnValues.{w} (overDiagram p C) T.carrier) : SSet.{u}),
        R ≫ (functorSpace _).ι = (functorSpace _).ι ≫ (pre i).app T.carrier ∧
          HigherCat.IsWeakEquivalence R := by
  obtain ⟨ψ, hψ, hf⟩ := exists_isWeakEquivalence_maps L T
  have kL : KanComplex (CatObj.mappingSpace L T : SSet.{u}) := CatObj.kanComplex_sHom L T
  have kL' : KanComplex (SSet.uliftFunctor.{u + 1, u}.obj (sHom L T : SSet.{u})) :=
    (Ulift.kanComplex_iff.{u + 1} _).2 kL
  have kC' : KanComplex (SSet.uliftFunctor.{u + 1, u}.obj (transportMaps p T C : SSet.{u})) :=
    kanComplex_transportFamily p T (op C)
  have kC : KanComplex (transportMaps p T C : SSet.{u}) := (Ulift.kanComplex_iff.{u + 1} _).1 kC'
  have : KanComplex (sliceOver (apexMap T) (overDiagram p C)) := kanComplex_coconeFamily p T (op C)
  have : Quasicategory CatInfty.{u} :=
    SSet.simplicialNerve_isQuasicategory CatObj.{u} CatObj.kanComplex_sHom
  have := kanComplex_pullback_of_leftFibrations (altSlice.leftFibrations_forget (apexMap L))
    (apexMap T)
  have eψ := (isEquivalence_iff_isWeakEquivalence ψ).2
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hψ)
  have eτ := (isEquivalence_iff_isWeakEquivalence (toCoconesApp p T C)).2
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_toCoconesApp T))
  have hT' : CatInfty.{u}.σ 0 ((apexMap T).app _ (stdSimplex.obj₀Equiv.symm 0)) ∈
      cocontinuousEdges.{w} Q :=
    Set.mem_of_eq_of_mem (congrArg (CatInfty.{u}.σ 0) (const_app_zero (X := Δ[0]) _ _))
      ((edge_mem_cocontinuousEdges (Edge.id (CoherentNerve.vertexOf (C := CatObj.{u}) T))).2
        ⟨hT, hT, (CatTransfer.functor_edgeId _).symm ▸ PresentableObj.preservesSmallColimits_id _⟩)
  have hc : ∀ {K' : SSet.{u + 1}} {a : K' ⟶ CatInfty.{u}}
      {s s' : (pullback (altSlice.forget a) (apexMap T)) _⦋0⦌}, Edge s s' →
        s ∈ fibreLegsIn a (apexMap T) (cocontinuousEdges.{w} Q) →
          s' ∈ fibreLegsIn a (apexMap T) (cocontinuousEdges.{w} Q) := fun e hs =>
    mem_fibreLegsIn_of_edge cocontinuousEdges_comp cocontinuousEdges_of_constant hT' e hs
  refine (isEquivalenceBetween_iff_of_square (maps_comp_compositeFibre i hi T hf) eψ eτ
    (S := {x | x.down.1 ∈ cocontinuousMaps.{w} L.carrier T.carrier})
    (T := {x | x.down.1 ∈ cocontinuousOnValues.{w} (overDiagram p C) T.carrier})
    (fun x => ?_) (fun x => ?_) hc hc).trans (isEquivalenceBetween_ulift_iff rfl ?_ rfl)
  · refine Iff.trans ?_ (maps_mem_fibreLegsIn_iff hf hL hT x.down).symm
    exact iff_of_eq (congrArg SSet.PreservesSmallColimits.{w}
      (homVertexEquiv_symm_eq_homOfVertex x.down.1).symm)
  · have hk : ∀ k : C.left _⦋0⦌, SSet.PreservesSmallColimits.{w}
        (catElements.inclusion (overDiagram p C) k ≫ (homVertexEquiv _ _).symm x.down.1) ↔
          SSet.PreservesSmallColimits.{w}
            (catElements.inclusion (overDiagram p C) k ≫ homOfVertex x.down.1) := fun k =>
      iff_of_eq (congrArg (fun φ => SSet.PreservesSmallColimits.{w}
        (catElements.inclusion (overDiagram p C) k ≫ φ))
          (homVertexEquiv_symm_eq_homOfVertex x.down.1))
    refine Iff.trans ⟨fun h k => (hk k).2 (h.2 k), fun h => ⟨?_, fun k => (hk k).1 (h k)⟩⟩
      (toCoconesApp_mem_fibreLegsIn_iff hp hT x.down).symm
    exact (vertex_mem_fullSubcomplex_iff _).1 x.down.2.2
  · refine le_antisymm (fun n g hg => ⟨⟨hg.1, fun v => (hg.2 v).1⟩, hg.2⟩)
      fun n g hg => ⟨hg.1.1, hg.2⟩

end InfinityCat.BarRealization

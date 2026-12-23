/-
The nets of the curves at a vertex as the common form of its stage.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamiliesOne
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamiliesThree
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamiliesTwo
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamiliesZero
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageHentry

/-!
# The nets at a vertex and the common form of its stage

At a tetrahedron at a vertex the junctions over the triangles at the vertex, completed at the face
without it, give the local model of the place of the vertex. So the weighted nets of the curves at
the vertex are the common form of the stage of the vertex.

## Main results

* `LatticeConjectures.DualCellulation.sum_netOperator_vertexPlaquettes_eq_stageModel`.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex TriangulationB CombinatorialMapB

namespace LatticeConjectures.DualCellulation

open FusionTheory LatticeConjectures.Modular Gluing CraneYetter

noncomputable section

universe u w'

variable {Y : Type w'} [TopologicalSpace Y] {τ : TriangulationB Y} {M : Type u} [Fintype M]
  [DecidableEq M] {T : FusionTheory M} (B : T.Braiding) {o : τ.Orientation 3}
  {G : Gluing (Tet.{u} τ) (Tri τ) (Edg τ)} [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)]
  {v : Fin τ.numVertices} {γ β : CraneYetter.State τ (splitIndex T)}

variable [Fintype (Tri τ)] [DecidableEq (Tri τ)] [Fintype G.Plaquette] [DecidableEq G.Plaquette]
  (hG : IsGluingOf τ o G) {ω : Edg τ → Bool}
  (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
    isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
      (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
        localExit s y)) (j : EdgeAt v → M)

attribute [local instance] labelPairing labelPairingReverse

open Skein.Splittings LocalModel

open Classical in
include hω in
omit [Fintype G.Plaquette] in
/-- **The nets at a vertex between two states that agree off it** sum over the junctions to the
models of its stage. -/
theorem sum_stageTetEntry_eq_stageModels (h : AgreeOff v γ β) :
    ∑ J, ∏ σ, stageTetEntry T B hG γ β ω j σ J =
      ∑ᶠ J : StageJunctions v γ β j, stageModels B o h J := by
  have hc : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
      (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1) ⊗
        simpleObj T (γ.1 t.1)).carrier (β.1 t.1)) (t : {t // TriangleHasVertex v t}),
      completeJunctions hG vertexCurves_eq_true_iff (flowLabels G v T ω j) γ.1
        (fun t => ⟨_, _, x t⟩) t.1 = ⟨_, _, x t⟩ := fun x t =>
    completeJunctions_of_hasVertex hG vertexCurves_eq_true_iff _ γ.1 _ t
  have hoff : ∀ (σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (i : Fin 4),
      σ.toFun i = v → ¬TriangleHasVertex v (![σ.face0, σ.face1, σ.face2, σ.face3] i) := by
    intro σ i hk
    obtain ⟨h₁, h₂, h₃, -⟩ := σ.2
    fin_cases i <;> simp [TriangleHasVertex, OrdTetrahedron.face0, OrdTetrahedron.face1,
      OrdTetrahedron.face2, OrdTetrahedron.face3, OrdTetrahedron.toFun] at hk ⊢ <;> omega
  refine sum_stageTetEntry_eq_finsum T B hG γ β ω j hω h ?_
    (stageTetEntry_secondPlace B hG hω γ β h) ?_
    (fun x σ => stageTetEntry_fourthPlace hG T B j hω h x σ) <;> intro x σ
  · obtain ⟨x₀, h₀⟩ := exists_completeJunctions_eq hG vertexCurves_eq_true_iff
      (flowLabels G v T ω j) (fun t => ⟨β.1 t.1, γ.1 t.1, x t⟩) (hoff σ.1 0 σ.2)
      (h.label σ.1.face0 (σ.2.symm.trans_lt σ.1.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans σ.1.2.2.1)).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1))).ne')
    exact tetEntry_firstPlace hG vertexCurves_eq_true_iff j hω B γ β σ.1 σ.2
      (IsGluingOf.pos_eq_true_iff hG _) _ _ _ _ _ x₀ (hc x ⟨σ.1.face3, Or.inl σ.2⟩)
      (hc x ⟨σ.1.face1, Or.inl σ.2⟩) (hc x ⟨σ.1.face2, Or.inl σ.2⟩) h₀
  · obtain ⟨x₂, h₂⟩ := exists_completeJunctions_eq hG vertexCurves_eq_true_iff
      (flowLabels G v T ω j) (fun t => ⟨β.1 t.1, γ.1 t.1, x t⟩) (hoff σ.1 2 σ.2)
      (h.label σ.1.face2 ((σ.1.2.1.trans σ.1.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.2.1).ne')
    exact tetEntry_thirdPlace hG vertexCurves_eq_true_iff j hω B h σ.1 σ.2
      (IsGluingOf.pos_eq_true_iff hG _) _ _ _ x₂ _
      (hc x ⟨σ.1.face3, Or.inr (Or.inr σ.2)⟩) (hc x ⟨σ.1.face1, Or.inr (Or.inl σ.2)⟩) h₂
      (hc x ⟨σ.1.face0, Or.inr (Or.inl σ.2)⟩)

open Classical in
include hG in
/-- **The weighted nets of the curves at a vertex are the common form of its stage.** -/
theorem sum_netOperator_vertexPlaquettes_eq_stageModel (hb : Function.Bijective G.plaquetteEdge)
    (v : Fin τ.numVertices) (γ β : CraneYetter.State τ (splitIndex T)) :
    ∑ lab ∈ curveLabels T (vertexPlaquettes τ G v),
        ((vertexPlaquettes τ G v).map fun p => (T.qdim (lab p) : ℂ)).prod *
          netOperator (ofSystem G.dualSystem) (fun q => decide (q ∈ vertexPlaquettes τ G v)) lab B
            ⟨G.dualDir, G.dualDir_isBranching⟩
            (EuclideanSpace.single (stateEquiv τ T G hG.1 γ).1 1) (stateEquiv τ T G hG.1 β).1 =
      stageModel B o v γ β := by
  obtain ⟨ω, hω⟩ := exists_edgeFlow hb
  refine sum_netOperator_eq_stageModel T G hG.1 B o hb
    (fun q => ω (G.plaquetteEdge q) != decide ((G.plaquetteEdge q).1.2 = v)) v γ β fun j => ?_
  exact netOperator_eq_stageModels T B hG γ β ω j fun h =>
    sum_stageTetEntry_eq_stageModels B hG hω j h

end

end LatticeConjectures.DualCellulation

/-
The entries of the nets of the curves at one vertex.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamilies
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleStage
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageIdentity
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageJunctionSum

/-!
# The nets at a vertex as local models

The nets of the curves at a vertex join two states only if they agree away from it, through
junctions over the triangles at the vertex; where the factor of each tetrahedron at the vertex is
the local model of its place, their entry is the sum over the junctions of the stage.

## Main definitions

* `LatticeConjectures.DualCellulation.vertexCurves`: the curves at a vertex.
* `LatticeConjectures.DualCellulation.stageTetEntry`: the factor of a tetrahedron at a vertex.

## Main results

* `LatticeConjectures.DualCellulation.sum_stageTetEntry_eq_finsum`: the junctions at the vertex.
* `LatticeConjectures.DualCellulation.netOperator_eq_stageModels`: an entry of the nets.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex TriangulationB CombinatorialMapB

namespace LatticeConjectures.DualCellulation

open FusionTheory LatticeConjectures.Modular Gluing CraneYetter

noncomputable section

universe u w'

variable {Y : Type w'} [TopologicalSpace Y] {τ : TriangulationB Y} {M : Type u} [Fintype M]
  [DecidableEq M] (T : FusionTheory M) (B : T.Braiding) {o : τ.Orientation 3}
  {G : Gluing (Tet.{u} τ) (Tri τ) (Edg τ)} [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)]
  [Fintype (Tri τ)] [DecidableEq (Tri τ)] [DecidableEq G.Plaquette]
  (hG : IsGluingOf τ o G) {v : Fin τ.numVertices}

/-- The curves at a vertex. -/
abbrev vertexCurves (G : Gluing (Tet.{u} τ) (Tri τ) (Edg τ)) [DecidableEq G.Plaquette]
    (v : Fin τ.numVertices) : G.Plaquette → Bool :=
  fun q => decide (q ∈ vertexPlaquettes τ G v)

omit [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] [Fintype (Tri τ)] [DecidableEq (Tri τ)] in
/-- The curves at `v` are those of the edges at `v`. -/
theorem vertexCurves_eq_true_iff (p : G.Plaquette) : vertexCurves G v p = true ↔
    (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v := by
  rw [decide_eq_true_iff, mem_vertexPlaquettes]

variable (γ β : CraneYetter.State τ (splitIndex T)) (ω : Edg τ → Bool) (j : EdgeAt v → M)

/-- The factor of a tetrahedron at `v` between two states. -/
abbrev stageTetEntry (σ : {σ : Tet.{u} τ // HasVertex v σ.down})
    (J : ∀ t : {t // TriangleHasVertex v t},
      Junction T (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1))) : ℂ :=
  G.tetEntry (netKernels (ofSystem G.dualSystem) (vertexCurves G v) (flowLabels G v T ω j) B
      G.dualBranching) (stateCoupons T G hG.1 γ) (stateCoupons T G hG.1 β) σ.1
    (completeJunctions hG vertexCurves_eq_true_iff (flowLabels G v T ω j) γ.1 J)

open Classical in
omit [Fintype (Tri τ)] [DecidableEq (Tri τ)] in
/-- The product of the factors at `v` vanishes off the labels of the two states. -/
theorem labels_of_prod_stageTetEntry_ne_zero
    (J : ∀ t : {t // TriangleHasVertex v t},
      Junction T (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1)))
    (hJ : ∏ σ, stageTetEntry T B hG γ β ω j σ J ≠ 0) (t : {t // TriangleHasVertex v t}) :
    (J t).1 = β.1 t.1 ∧ (J t).2.1 = γ.1 t.1 := by
  obtain ⟨⟨σ, i⟩, hi⟩ := G.bijective_face.2 (t.1, true)
  have hi' : G.face σ i = t.1 := congrArg Prod.fst hi
  have hσ : HasVertex v σ.down := by
    by_contra hc
    refine not_triangleHasVertex_face hc i ?_
    rw [← congrFun (hG.1 σ) i, hi']
    exact t.2
  have h := G.labels_of_tetEntry_ne_zero
    (Finset.prod_ne_zero_iff.1 hJ ⟨σ, hσ⟩ (Finset.mem_univ _)) i
  rw [hi', completeJunctions_of_hasVertex, stateCoupons_fst, stateCoupons_fst] at h
  exact h

section Entry

attribute [local instance] labelPairing labelPairingReverse

open Skein.Splittings LocalModel

variable (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
  isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
    (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
      localExit s y))

open Classical in
/-- **The junctions of the nets at `v` as those of its stage**, from the factors at the four
places. -/
theorem sum_stageTetEntry_eq_finsum (h : AgreeOff v γ β)
    (hfirst : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
          (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1) ⊗
            simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.1 = v}),
      stageTetEntry T B hG γ β ω j ⟨⟨σ.1⟩, Or.inl σ.2⟩ (fun t => ⟨_, _, x t⟩) =
        orientedValue o β σ.1 (modelTrace₀ B (j ⟨σ.1.face3.edge2, Or.inl σ.2⟩)
          (j ⟨σ.1.face3.edge1, Or.inl σ.2⟩) (j ⟨σ.1.face1.edge1, Or.inl σ.2⟩)
          (theoryCoupon (γ.2 σ.1))
          (component (x ⟨σ.1.face3, Or.inl σ.2⟩) ≫
            (lowTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face3, σ.2⟩).hom ▷ _)
          (component (x ⟨σ.1.face1, Or.inl σ.2⟩) ≫
            (lowTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face1, σ.2⟩).hom ▷ _)
          ((lowTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face2, σ.2⟩).inv ▷ _ ≫
            coordinate (x ⟨σ.1.face2, Or.inl σ.2⟩))
          (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl rfl
            (h.label σ.1.face0 (σ.2.symm.trans_lt σ.1.2.1).ne'
              (σ.2.symm.trans_lt (σ.1.2.1.trans σ.1.2.2.1)).ne'
              (σ.2.symm.trans_lt (σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1))).ne').symm
            (β.2 σ.1)))))
    (hsecond : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
          (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1) ⊗
            simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v}),
      stageTetEntry T B hG γ β ω j ⟨⟨σ.1⟩, Or.inr (Or.inl σ.2)⟩ (fun t => ⟨_, _, x t⟩) =
        orientedValue o β σ.1 (modelTrace₁ B (j ⟨σ.1.face3.edge2, Or.inr σ.2⟩)
          (j ⟨σ.1.face3.edge0, Or.inl σ.2⟩) (j ⟨σ.1.face2.edge0, Or.inl σ.2⟩)
          (theoryCoupon (γ.2 σ.1))
          (component (x ⟨σ.1.face3, Or.inr (Or.inl σ.2)⟩) ≫
            (midTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face3, σ.2⟩).hom ▷ _)
          ((midTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face2, σ.2⟩).inv ▷ _ ≫
            coordinate (x ⟨σ.1.face2, Or.inr (Or.inl σ.2)⟩))
          ((lowTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face0, σ.2⟩).inv ▷ _ ≫
            coordinate (x ⟨σ.1.face0, Or.inl σ.2⟩))
          (theoryCouponDual (castIndex (ι := splitIndex T) rfl
            (h.label σ.1.face1 (σ.1.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.1).ne'
              (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne').symm rfl rfl
            (β.2 σ.1)))))
    (hthird : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
          (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1) ⊗
            simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.1 = v}),
      stageTetEntry T B hG γ β ω j ⟨⟨σ.1⟩, Or.inr (Or.inr (Or.inl σ.2))⟩
          (fun t => ⟨_, _, x t⟩) =
        orientedValue o β σ.1 (modelTrace₂ B (j ⟨σ.1.face3.edge1, Or.inr σ.2⟩)
          (j ⟨σ.1.face3.edge0, Or.inr σ.2⟩) (j ⟨σ.1.face0.edge0, Or.inl σ.2⟩)
          (theoryCoupon (γ.2 σ.1))
          (component (x ⟨σ.1.face3, Or.inr (Or.inr σ.2)⟩) ≫
            (highTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face3, σ.2⟩).hom ▷ _)
          (component (x ⟨σ.1.face1, Or.inr (Or.inl σ.2)⟩) ≫
            (midTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face1, σ.2⟩).hom ▷ _)
          ((midTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face0, σ.2⟩).inv ▷ _ ≫
            coordinate (x ⟨σ.1.face0, Or.inr (Or.inl σ.2)⟩))
          (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl
            (h.label σ.1.face2 ((σ.1.2.1.trans σ.1.2.2.1).trans_eq σ.2).ne
              (σ.1.2.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.2.1).ne').symm rfl
            (β.2 σ.1)))))
    (hfourth : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
          (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1) ⊗
            simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v}),
      stageTetEntry T B hG γ β ω j ⟨⟨σ.1⟩, Or.inr (Or.inr (Or.inr σ.2))⟩
          (fun t => ⟨_, _, x t⟩) =
        orientedValue o β σ.1 (modelTrace₃ B (j ⟨σ.1.face2.edge1, Or.inr σ.2⟩)
          (j ⟨σ.1.face2.edge0, Or.inr σ.2⟩) (j ⟨σ.1.face0.edge0, Or.inr σ.2⟩)
          (theoryCoupon (γ.2 σ.1))
          (component (x ⟨σ.1.face1, Or.inr (Or.inr σ.2)⟩) ≫
            (highTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face1, σ.2⟩).hom ▷ _)
          ((highTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face2, σ.2⟩).inv ▷ _ ≫
            coordinate (x ⟨σ.1.face2, Or.inr (Or.inr σ.2)⟩))
          ((highTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face0, σ.2⟩).inv ▷ _ ≫
            coordinate (x ⟨σ.1.face0, Or.inr (Or.inr σ.2)⟩))
          (theoryCouponDual (castIndex (ι := splitIndex T)
            (h.label σ.1.face3 ((σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1)).trans_eq σ.2).ne
              ((σ.1.2.2.1.trans σ.1.2.2.2.1).trans_eq σ.2).ne
              (σ.1.2.2.2.1.trans_eq σ.2).ne).symm rfl rfl rfl (β.2 σ.1))))) :
    ∑ J, ∏ σ, stageTetEntry T B hG γ β ω j σ J =
      ∑ᶠ J : StageJunctions v γ β j, stageModels B o h J := by
  obtain ⟨hu₀, hu₁, hu₂⟩ := isUnitaryIso_triangleBundles hG T (j := j) hω
    (vertexCurves_eq_true_iff (G := G) (v := v))
  exact sum_junctions_eq_finsum_stageModels B o G hG.1
    (IsGluingOf.pos_eq_true_iff hG) h
    (fun t => G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t)) _ _ _ hu₀ hu₁ hu₂ _
    (labels_of_prod_stageTetEntry_ne_zero T B hG γ β ω j) hfirst hsecond hthird hfourth

open Classical in
/-- An entry of the nets at `v` is the sum over the junctions of the stage, if the junctions at
`v` between states that agree off `v` sum to the models. -/
theorem netOperator_eq_stageModels
    (hsum : ∀ h : AgreeOff v γ β, ∑ J, ∏ σ, stageTetEntry T B hG γ β ω j σ J =
      ∑ᶠ J : StageJunctions v γ β j, stageModels B o h J) :
    netOperator (ofSystem G.dualSystem) (vertexCurves G v) (flowLabels G v T ω j) B
        G.dualBranching (EuclideanSpace.single (stateEquiv τ T G hG.1 γ).1 1)
          (stateEquiv τ T G hG.1 β).1 =
      if h : AgreeOff v γ β then ∑ᶠ J : StageJunctions v γ β j, stageModels B o h J else 0 := by
  classical
  rw [netOperator_stateEquiv_idle hG vertexCurves_eq_true_iff B (flowLabels G v T ω j) γ β]
  by_cases h : AgreeOff v γ β
  · rw [if_pos h, dif_pos h]
    exact hsum h
  · rw [if_neg h, dif_neg h]

end Entry

end

end LatticeConjectures.DualCellulation

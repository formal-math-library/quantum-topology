/-
The nets of the curves at one vertex as the common form of its stage.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleTetrahedra
import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopLabels
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageModel

/-!
# The nets at one vertex

A state is read as labels with coupon states. A net that leaves the triangles and tetrahedra
without a vertex alone joins two states only if they agree there, and the weighted sum of such
nets with the entries of the stage is the common form of the stage.

## Main definitions

* `LatticeConjectures.DualCellulation.stateCoupons`: a state as labels and coupon states.

## Main results

* `LatticeConjectures.DualCellulation.agree_stateCoupons_iff`: agreement off a vertex.
* `LatticeConjectures.DualCellulation.sum_netOperator_eq_stageModel`: the weighted nets at a
  vertex are the common form of its stage.
-/

open PreAbstractSimplicialComplex TriangulationB CombinatorialMapB

namespace LatticeConjectures.DualCellulation

open FusionTheory Modular Gluing CraneYetter

universe u w'

variable {Y : Type w'} [TopologicalSpace Y] {τ : TriangulationB Y}

/-- A tetrahedron has the vertex `v`. -/
abbrev HasVertex (v : Fin τ.numVertices)
    (σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) : Prop :=
  σ.1.1 = v ∨ σ.1.2.1 = v ∨ σ.1.2.2.1 = v ∨ σ.1.2.2.2 = v

/-- A triangle has the vertex `v`. -/
abbrev TriangleHasVertex (v : Fin τ.numVertices)
    (t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle) : Prop :=
  t.1.1 = v ∨ t.1.2.1 = v ∨ t.1.2.2 = v

/-- The faces of a tetrahedron without `v` are without `v`. -/
theorem not_triangleHasVertex_face {v : Fin τ.numVertices}
    {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron} (h : ¬ HasVertex v σ)
    (i : Fin 4) : ¬ TriangleHasVertex v (![σ.face0, σ.face1, σ.face2, σ.face3] i) := by
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, hm⟩ := σ
  fin_cases i <;>
    · simp only [HasVertex, TriangleHasVertex, OrdTetrahedron.face0, OrdTetrahedron.face1,
        OrdTetrahedron.face2, OrdTetrahedron.face3] at h ⊢
      tauto

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)
  (G : Gluing (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    τ.complex.toPreAbstractSimplicialComplex.OrdTriangle
    τ.complex.toPreAbstractSimplicialComplex.OrdEdge)
  [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  (hG : ∀ σ, G.face σ = ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3])

/-- A state as a labelling with coupon states. -/
noncomputable def stateCoupons (s : CraneYetter.State τ (splitIndex T)) : Σ l, G.Coupons T l :=
  (G.configEquiv T).symm (stateEquiv τ T G hG s)

omit [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- The configuration of a state is that of its coupons. -/
theorem configEquiv_stateCoupons (s : CraneYetter.State τ (splitIndex T)) :
    G.configEquiv T (stateCoupons T G hG s) = stateEquiv τ T G hG s :=
  Equiv.apply_symm_apply _ _

omit [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- The labels of a state. -/
theorem stateCoupons_fst (s : CraneYetter.State τ (splitIndex T)) :
    (stateCoupons T G hG s).1 = s.1 := by
  simp [stateCoupons, stateEquiv]

omit [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- The coupon of a state at a tetrahedron is its index. -/
theorem index_stateCoupons (s : CraneYetter.State τ (splitIndex T))
    (σ : ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    (⟨_, _, _, _, (stateCoupons T G hG s).2 σ⟩ : Σ a b c d, splitIndex T a b c d) =
      ComplexState.index s σ.down := by
  have key : ∀ p : Σ l, G.Coupons T l, p = (Equiv.sigmaCongrRight fun l =>
      (Equiv.piCongrLeft' _ Equiv.ulift.symm).trans (Equiv.piCongrRight fun σ => Equiv.cast
        (show splitIndex T (l σ.down.face3) (l σ.down.face1) (l σ.down.face2) (l σ.down.face0) =
          splitIndex T (l (G.face σ 3)) (l (G.face σ 1)) (l (G.face σ 2)) (l (G.face σ 0)) by
          rw [hG σ]; rfl))) s →
      (⟨_, _, _, _, p.2 σ⟩ : Σ a b c d, splitIndex T a b c d) =
        ComplexState.index s σ.down := by
    rintro p rfl
    have aux : ∀ {a b c d a' b' c' d' : M} (x : splitIndex T a b c d) (ha : a = a') (hb : b = b')
        (hc : c = c') (hd : d = d') (h : splitIndex T a b c d = splitIndex T a' b' c' d'),
        (⟨a', b', c', d', cast h x⟩ : Σ a b c d, splitIndex T a b c d) = ⟨a, b, c, d, x⟩ := by
      rintro a b c d _ _ _ _ x rfl rfl rfl rfl h
      rfl
    exact aux _ (by rw [hG σ]; rfl) (by rw [hG σ]; rfl) (by rw [hG σ]; rfl) (by rw [hG σ]; rfl) _
  refine key _ ?_
  rw [stateCoupons, stateEquiv, Equiv.trans_apply]
  exact Equiv.symm_apply_apply _ _

omit [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- Equal coupons are equal states at the two vertices, and conversely. -/
theorem tetState_eq_iff {l l' : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle → M}
    (k : G.Coupons T l) (k' : G.Coupons T l')
    (σ : ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    (∀ s, tetState k (σ, s) = tetState k' (σ, s)) ↔
      (⟨_, _, _, _, k σ⟩ : Σ a b c d, splitIndex T a b c d) = ⟨_, _, _, _, k' σ⟩ := by
  have key : ∀ p p' : Σ a b c d, splitIndex T a b c d,
      (⟨p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1⟩ : Σ a b c, T.V a b c) =
          ⟨p'.1, p'.2.1, p'.2.2.2.2.1, p'.2.2.2.2.2.1⟩ →
        (⟨p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2⟩ : Σ a b c, T.V a b c) =
          ⟨p'.2.2.1, p'.2.2.2.1, p'.2.2.2.2.1, p'.2.2.2.2.2.2⟩ → p = p' := by
    rintro ⟨a, b, c, d, m, φ, ψ⟩ ⟨a', b', c', d', m', φ', ψ'⟩ h₁ h₂
    simp only [Sigma.mk.injEq] at h₁ h₂
    obtain ⟨rfl, h₁⟩ := h₁
    simp only [heq_eq_eq, Sigma.mk.injEq] at h₁
    obtain ⟨rfl, h₁⟩ := h₁
    simp only [heq_eq_eq, Sigma.mk.injEq] at h₁
    obtain ⟨rfl, h₁⟩ := h₁
    obtain ⟨rfl, h₂⟩ := h₂
    simp only [heq_eq_eq, Sigma.mk.injEq] at h₁ h₂
    obtain ⟨rfl, h₂⟩ := h₂
    simp only [heq_eq_eq, Sigma.mk.injEq, true_and] at h₂
    subst h₁ h₂
    rfl
  constructor
  · intro h
    have h₁ := h (!G.pos σ)
    have h₂ := h (G.pos σ)
    simp only [tetState, Bool.bne_not_self, cond_true] at h₁
    simp only [tetState, bne_self_eq_false, cond_false] at h₂
    exact key _ _ h₁ h₂
  · intro h s
    cases hb : (G.pos σ ^^ s) <;>
      simp only [tetState, hb, cond_true, cond_false]
    · exact congrArg (fun p : Σ a b c d, splitIndex T a b c d =>
        (⟨p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2⟩ : Σ a b c, T.V a b c)) h
    · exact congrArg (fun p : Σ a b c d, splitIndex T a b c d =>
        (⟨p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1⟩ : Σ a b c, T.V a b c)) h

omit [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- **Agreement off a vertex** in the terms of a net. -/
theorem agree_stateCoupons_iff (v : Fin τ.numVertices)
    (γ β : CraneYetter.State τ (splitIndex T)) :
    ((∀ t, ¬ TriangleHasVertex v t →
        (stateCoupons T G hG β).1 t = (stateCoupons T G hG γ).1 t) ∧
      ∀ σ, ¬ HasVertex v σ.down → ∀ s, tetState (stateCoupons T G hG β).2 (σ, s) =
        tetState (stateCoupons T G hG γ).2 (σ, s)) ↔ AgreeOff v γ β := by
  simp only [tetState_eq_iff, index_stateCoupons, stateCoupons_fst]
  constructor
  · exact fun h => ⟨fun t h₁ h₂ h₃ => (h.1 t (by simp [h₁, h₂, h₃])).symm,
      fun σ h₁ h₂ h₃ h₄ => (h.2 ⟨σ⟩ (by simp [HasVertex, h₁, h₂, h₃, h₄])).symm⟩
  · rintro ⟨hl, hi⟩
    refine ⟨fun t ht => ?_, fun σ hσ => ?_⟩
    · simp only [TriangleHasVertex, not_or] at ht
      exact (hl t ht.1 ht.2.1 ht.2.2).symm
    · simp only [HasVertex, not_or] at hσ
      exact (hi σ.down hσ.1 hσ.2.1 hσ.2.2.1 hσ.2.2.2).symm

variable (B : T.Braiding) (o : τ.Orientation 3) [Fintype G.Plaquette] [DecidableEq G.Plaquette]

open Classical in
/-- **The weighted nets at a vertex.** If, with the loops labelled through the flow `ω`, the nets of
the curves at `v` join only states that agree off `v`, and these by the sum over junctions of
the local models, their weighted sum is the common form of the stage. -/
theorem sum_netOperator_eq_stageModel (hb : Function.Bijective G.plaquetteEdge)
    (ω : G.Plaquette → Bool) (v : Fin τ.numVertices) (γ β : CraneYetter.State τ (splitIndex T))
    (hentry : ∀ j : EdgeAt v → M,
      netOperator (ofSystem G.dualSystem) (fun q => decide (q ∈ vertexPlaquettes τ G v))
          (loopLabels T G ω v j) B G.dualBranching
          (EuclideanSpace.single (stateEquiv τ T G hG γ).1 1) (stateEquiv τ T G hG β).1 =
        if h : AgreeOff v γ β then ∑ᶠ J : StageJunctions v γ β j, stageModels B o h J else 0) :
    ∑ lab ∈ curveLabels T (vertexPlaquettes τ G v),
        ((vertexPlaquettes τ G v).map fun p => (T.qdim (lab p) : ℂ)).prod *
          netOperator (ofSystem G.dualSystem) (fun q => decide (q ∈ vertexPlaquettes τ G v)) lab B
            ⟨G.dualDir, G.dualDir_isBranching⟩
            (EuclideanSpace.single (stateEquiv τ T G hG γ).1 1) (stateEquiv τ T G hG β).1 =
      stageModel B o v γ β := by
  rw [sum_curveLabels_eq_sum_edgeAt T G ω v hb, stageModel]
  simp only [hentry]
  split_ifs with h <;> simp

end LatticeConjectures.DualCellulation

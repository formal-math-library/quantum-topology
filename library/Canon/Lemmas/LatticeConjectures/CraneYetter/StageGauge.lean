/-
The scales of the states and the plaquettes of a vertex.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.Assembly
import Canon.Lemmas.LatticeConjectures.CraneYetter.PlaquetteProduct
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismProduct
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples

/-!
# The scales of the states and the plaquettes of a vertex

The scale of a state is the fusion weight of its configuration times the dimension of the inner
label at every negative tetrahedron. In these scales the entries of the product of the plaquettes
dual to the edges at a vertex are the nets of their curves with the dimensions at the negative
tetrahedra. So when the stages of the prism are the transposes of these products, the state space
of the prism has the dimension of the ground space of the dual cellulation.

## Main definitions

* `LatticeConjectures.DualCellulation.stageGauge`: the scale of a state.
* `LatticeConjectures.DualCellulation.vertexPlaquettes`: the plaquettes of the edges at a vertex.

## Main results

* `LatticeConjectures.DualCellulation.plaquetteMatrix_stageGauge`
* `LatticeConjectures.DualCellulation.finrank_stateSpace_prism_eq_of_stageMatrix`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

namespace LatticeConjectures.DualCellulation

open FusionTheory Modular

universe u v w w'

variable {Y : Type w'} [TopologicalSpace Y] (τ : TriangulationB Y) {M : Type u} [Fintype M]
  [DecidableEq M] (T : FusionTheory M)
  (G : Gluing (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    τ.complex.toPreAbstractSimplicialComplex.OrdTriangle
    τ.complex.toPreAbstractSimplicialComplex.OrdEdge)
  [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  (hG : ∀ σ, G.face σ = ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3])

/-- The dimensions of the inner labels at the negative tetrahedra. -/
noncomputable def negativeWeight
    (s : CraneYetter.State τ (fun a b c d => Σ x : M, T.V a b x × T.V c d x)) : ℂ :=
  ∏ σ : ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
    if G.pos σ then 1 else (T.qdim (s.2 σ.down).1 : ℂ)

/-- The scale of a state. -/
noncomputable def stageGauge
    (s : CraneYetter.State τ (fun a b c d => Σ x : M, T.V a b x × T.V c d x)) : ℂ :=
  (fusionWeight T ⟨G.dualDir, G.dualDir_isBranching⟩ (stateEquiv τ T G hG s).1 : ℂ) *
    negativeWeight τ T G s

omit [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- The scales are not zero. -/
theorem stageGauge_ne_zero (s) : stageGauge τ T G hG s ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (fusionWeight_pos T _ _).ne')
    (Finset.prod_ne_zero_iff.2 fun σ _ => ?_)
  split_ifs
  · exact one_ne_zero
  · exact Complex.ofReal_ne_zero.2 (T.qdim_pos _).ne'

open Classical in
/-- The plaquettes dual to the edges at a vertex. -/
noncomputable def vertexPlaquettes (v : Fin τ.numVertices) : List G.Plaquette :=
  have : Fintype G.Plaquette := Fintype.ofFinite _
  (Finset.univ.filter fun p => (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v).toList

omit [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- The plaquettes of a vertex. -/
theorem mem_vertexPlaquettes {v : Fin τ.numVertices} {p : G.Plaquette} :
    p ∈ vertexPlaquettes τ G v ↔
      (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v := by
  simp [vertexPlaquettes]

omit [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- Each plaquette of a vertex is listed once. -/
theorem nodup_vertexPlaquettes (v : Fin τ.numVertices) : (vertexPlaquettes τ G v).Nodup :=
  Finset.nodup_toList _

omit [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- With one plaquette for each edge there are as many at a vertex as edges. -/
theorem length_vertexPlaquettes (hb : Function.Bijective G.plaquetteEdge)
    (v : Fin τ.numVertices) : (vertexPlaquettes τ G v).length = vertexDegree τ v := by
  classical
  have : Fintype G.Plaquette := Fintype.ofFinite _
  rw [vertexDegree, ← Nat.card_congr ((Equiv.ofBijective _ hb).subtypeEquiv
    (p := fun p => (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v) fun _ => Iff.rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype, vertexPlaquettes, Finset.length_toList]
  congr 1
  ext p
  simp

variable (B : T.Braiding)

/-- **The products of the plaquettes of a vertex in these scales.** -/
theorem plaquetteMatrix_stageGauge [Fintype G.Plaquette] [DecidableEq G.Plaquette]
    (v : Fin τ.numVertices) (γ β) :
    plaquetteMatrix (ofSystem G.dualSystem) B (stateEquiv τ T G hG)
        (b := ⟨G.dualDir, G.dualDir_isBranching⟩) (stageGauge τ T G hG)
        (vertexPlaquettes τ G v) γ β =
      negativeWeight τ T G γ / negativeWeight τ T G β *
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ ^ (vertexPlaquettes τ G v).length *
      ∑ lab ∈ curveLabels T (vertexPlaquettes τ G v),
        ((vertexPlaquettes τ G v).map fun p => (T.qdim (lab p) : ℂ)).prod *
          netOperator (ofSystem G.dualSystem) (fun q => decide (q ∈ vertexPlaquettes τ G v)) lab B
            ⟨G.dualDir, G.dualDir_isBranching⟩
            (EuclideanSpace.single (stateEquiv τ T G hG β).1 1) (stateEquiv τ T G hG γ).1 := by
  rw [plaquetteMatrix_eq_sum_netOperator _ B _ _ (nodup_vertexPlaquettes τ G v)]
  simp only [stageGauge, Complex.ofReal_div]
  have hw : ∀ s, (fusionWeight T ⟨G.dualDir, G.dualDir_isBranching⟩
      (stateEquiv τ T G hG s).1 : ℂ) ≠ 0 :=
    fun _ => Complex.ofReal_ne_zero.2 (fusionWeight_pos T _ _).ne'
  field_simp [hw γ, hw β]

section StateSpace

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- **The state space of the prism as the ground space of the dual cellulation**, once the
stage of each vertex is the transpose of the product of its plaquettes. -/
theorem finrank_stateSpace_prism_eq_of_stageMatrix (θ : 𝟭 C ≅ 𝟭 C) (S : M → C)
    (hl : CraneYetter.IsSimpleLabelling ℂ θ S) (Bs : ∀ a b c d,
      Module.Basis (Σ x : M, T.V a b x × T.V c d x) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (hT : ∀ s ∈ τ.faces, s.card ≤ 4) {o : τ.Orientation 3} (ε : τ.prism.Orientation o)
    (hstage : ∀ v, (stageMatrix ℂ θ S Bs ε v).transpose =
      plaquetteMatrix (ofSystem G.dualSystem) B (stateEquiv τ T G hG)
        (b := ⟨G.dualDir, G.dualDir_isBranching⟩) (stageGauge τ T G hG)
        (vertexPlaquettes τ G v))
    (hC : TensorCat.IsPremodular ℂ θ := by assumption) :
    Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S hl Bs τ.prism ε) =
      Module.finrank ℂ (PlaquetteCurves.groundSpace (M := M) (ofSystem G.dualSystem) T B
        ⟨G.dualDir, G.dualDir_isBranching⟩) := by
  refine finrank_stateSpace_eq_finrank_groundSpace_of_stages
    (b := ⟨G.dualDir, G.dualDir_isBranching⟩) (ofSystem G.dualSystem) B θ S hl Bs
    τ.prism ε (stateEquiv τ T G hG) _ (stageGauge_ne_zero τ T G hG) _ _ hstage
    (fun p => ⟨(G.plaquetteEdge p).1.1, (mem_vertexPlaquettes τ G).2 (Or.inl rfl)⟩)
    one_ne_zero ?_
  rw [one_smul]
  exact cylinderOperator_prism_eq_prod hT ε

end StateSpace

end LatticeConjectures.DualCellulation

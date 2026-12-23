/-
The stage of a vertex as the product of the plaquettes at it.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageGauge
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageModel

/-!
# The stage of a vertex is the product of its plaquettes

Both the state sum of the stage of a vertex and the nets of the curves of the plaquettes at the
vertex are the sum over junctions of the local models, so in the scales of the states the stage is
the transpose of the product of these plaquettes.

## Main results

* `LatticeConjectures.IsGluingOf.pos_eq_true_iff`: the sign of a tetrahedron of a gluing.
* `LatticeConjectures.DualCellulation.transpose_stageMatrix_eq_plaquetteMatrix`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

namespace LatticeConjectures

universe u v w w'

/-- The positive tetrahedra of a gluing are those of the orientation. -/
theorem IsGluingOf.pos_eq_true_iff {Y : Type w'} [TopologicalSpace Y] {τ : TriangulationB Y}
    {oτ : τ.Orientation 3}
    {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)} (hG : IsGluingOf τ oτ G)
    (σ : Tet.{u} τ) : G.pos σ = true ↔ oτ.sign (τ.ordTetrahedronEquiv σ.down) = 1 := by
  rw [hG.2.1 σ]
  refine ⟨fun ⟨s, hv, hs⟩ => ?_, fun h => ⟨_, τ.vertex_ordTetrahedronEquiv σ.down, h⟩⟩
  rwa [show τ.ordTetrahedronEquiv σ.down = s from (Equiv.eq_symm_apply _).1
    (Subtype.ext (Prod.ext (hv 0).symm (Prod.ext (hv 1).symm
      (Prod.ext (hv 2).symm (hv 3).symm))))]

namespace DualCellulation

open FusionTheory LatticeConjectures.Modular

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
  [Fintype G.Plaquette] [DecidableEq G.Plaquette] (B : T.Braiding)

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
  {Bs : ∀ a b c d, Module.Basis (splitIndex T a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)}

/-- **The stage of a vertex is the transpose of the product of its plaquettes**, in the scales of
the states, given the entry of the stage and the two forms of the sum over junctions. -/
theorem transpose_stageMatrix_eq_plaquetteMatrix (hb : Function.Bijective G.plaquetteEdge)
    (hdim : ∀ a, ribbonScalarDim ℂ θ (S a) = (T.qdim a : ℂ))
    {o : τ.Orientation 3} {ε : τ.prism.Orientation o} (v : Fin τ.numVertices)
    (hentry : ∀ γ β, stageMatrix ℂ θ S Bs ε v γ β =
      (∑ᶠ a : M, ribbonScalarDim ℂ θ (S a) ^ 2) ^ (-(vertexDegree τ v : ℤ)) *
        stageEntry ℂ θ S Bs o v γ β)
    (hsum : ∀ γ β, stageEntry ℂ θ S Bs o v γ β =
      negativeWeight τ T G β / negativeWeight τ T G γ * stageModel B o v γ β)
    (hnets : ∀ γ β, ∑ lab ∈ curveLabels T (vertexPlaquettes τ G v),
        ((vertexPlaquettes τ G v).map fun p => (T.qdim (lab p) : ℂ)).prod *
          netOperator (ofSystem G.dualSystem) (fun q => decide (q ∈ vertexPlaquettes τ G v)) lab B
            ⟨G.dualDir, G.dualDir_isBranching⟩
            (EuclideanSpace.single (stateEquiv τ T G hG γ).1 1) (stateEquiv τ T G hG β).1 =
      stageModel B o v γ β) :
    (stageMatrix ℂ θ S Bs ε v).transpose =
      plaquetteMatrix (ofSystem G.dualSystem) B (stateEquiv τ T G hG)
        (b := ⟨G.dualDir, G.dualDir_isBranching⟩) (stageGauge τ T G hG)
        (vertexPlaquettes τ G v) := by
  ext β γ
  rw [Matrix.transpose_apply, hentry, hsum, plaquetteMatrix_stageGauge, hnets,
    length_vertexPlaquettes τ G hb, finsum_eq_sum_of_fintype, zpow_neg, zpow_natCast, inv_pow]
  simp only [hdim, sq, Complex.ofReal_sum, Complex.ofReal_mul]
  ring

end DualCellulation

end LatticeConjectures

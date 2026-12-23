/-
The Crane–Yetter state space of a modular category.
-/
import Canon.Lemmas.FusionTheory.Modular
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismProjection
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Bridge
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.GroundState
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusion
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSelection
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetStateSum

/-!
# The Crane–Yetter state space of a modular category

The state space of the prism over a triangulated closed oriented three-manifold has the dimension
of the ground space of the Walker–Wang model on the dual cellulation. For a modular category this
is one, whatever the manifold.

## Main results

* `LatticeConjectures.finrank_stateSpace_prism_eq_dualSystem`: the ground space of the dual
  cellulation.
* `LatticeConjectures.finrank_stateSpace_eq_one_of_isModular`: the line of a modular category.
-/

open CategoryTheory MonoidalCategory TensorCat
open LatticeConjectures.DualCellulation LatticeConjectures.Modular LatticeConjectures.Skein
open scoped Manifold

namespace LatticeConjectures

universe u v w w'

variable {M : Type u} [Fintype M] [DecidableEq M] {C : Type w} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {Y : Type w'} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y] {τ : TriangulationB Y}

/-- One ground state for modular input, on every cellulation. -/
theorem finrank_groundSpace_eq_one_of_isNondegenerate {D : Type u} {V E F : Type*} [Fintype D]
    [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : FusionTheory M}
    {B : T.Braiding} (hB : B.IsNondegenerate) {Γ : CombinatorialMapB D V E F} {P : Type*}
    [Fintype P] {L : PlaquetteCurves Γ P} (hL : L.IsCellulation)
    (b : {dir : E → D // Γ.IsBranching dir}) :
    Module.finrank ℂ (L.groundSpace T B b) = 1 := by
  classical
  have hbridge := fun p s => loopOp_mul_admissibleProjection_eq (L := L) (b := b) (B := B)
    L.trivalent p s
  have hunion := fun (lab : P → M) (act₁ act₂ : P → Bool)
      (hd : ∀ p, act₁ p = true → act₂ p = false) =>
    netOperator_mul_netOperator L lab B L.trivalent b hd
  have hfusion := fun p s t => netOperator_mul_eq_sum (L := L) (b := b) (s := s) (t := t)
    B (p₀ := p) (act := fun q => decide (q = p)) fun _ => decide_eq_true_iff
  exact finrank_groundSpace_eq_one_of_nets hbridge hunion
    (fun lab => netOperator_none L lab B L.trivalent b) hfusion (sum_trace_netOperator_all_eq hB hL)

/-- The state space of the prism has the dimension of the ground space of the dual cellulation. -/
theorem finrank_stateSpace_prism_eq_dualSystem (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (hl : CraneYetter.IsSimpleLabelling ℂ θ S) (o : Manifold.Orientation (𝓡 3) Y)
    [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] [Fintype (Tri τ)] [DecidableEq (Tri τ)]
    (hτ : τ.IsOfClass (𝓡 3) 1) {oτ : τ.Orientation 3}
    {G : Gluing (Tet.{u} τ) (Tri τ) (Edg τ)} (hG : IsGluingOf τ oτ G)
    (ε : τ.prism.Orientation oτ) {ι : M → M → M → M → Type*} [∀ a b c d, Finite (ι a b c d)]
    (basis : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) :
    Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S hl basis τ.prism ε) =
      Module.finrank ℂ (PlaquetteCurves.groundSpace (M := M) (ofSystem G.dualSystem) T B
        ⟨G.dualDir, G.dualDir_isBranching⟩) := by
  obtain ⟨Bs, hBs⟩ := exists_bases_transpose_stageMatrix_eq T B θ hC S hS hτ hG ε
  rw [finrank_stateSpace_prism_eq_of_bases hC hτ o hl basis Bs ε]
  exact finrank_stateSpace_prism_eq_of_stageMatrix τ T G hG.1 B θ S hl Bs
    (fun _ hs => τ.card_le_of_chartedSpace hs) ε hBs

/-- **The state space of a modular category is a line**, for every closed oriented three-manifold,
triangulation of class `C¹`, product cylinder and choice of bases. -/
theorem finrank_stateSpace_eq_one_of_isModular (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (hl : CraneYetter.IsSimpleLabelling ℂ θ S) (o : Manifold.Orientation (𝓡 3) Y)
    (hτ : τ.IsOfClass (𝓡 3) 1) {Z : τ.Cylinder} (hZ : IsProductCylinder Z) {oτ : τ.Orientation 3}
    (ε : Z.Orientation oτ) {ι : M → M → M → M → Type*} [∀ a b c d, Finite (ι a b c d)]
    (basis : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) :
    Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S hl basis Z ε hC.1) = 1 := by
  classical
  have hC' := hC.1
  obtain ⟨ε', hε'⟩ :=
    exists_orientation_prism_cylinderOperator_eq ℂ θ S basis Z hZ.1 hZ.2.1 hZ.2.2 ε
  obtain ⟨e⟩ := nonempty_stateSpace_linearEquiv θ S hl basis τ.prism ε' hε'
  rw [← e.finrank_eq]
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let _ := Fintype.ofFinite (Tet.{u} τ)
  let _ := Fintype.ofFinite (Tri τ)
  obtain ⟨G, hG⟩ := exists_isGluingOf.{u} τ hτ o oτ
  let _ := Fintype.ofFinite G.Plaquette
  rw [finrank_stateSpace_prism_eq_dualSystem T B θ hC' S hS hl o hτ hG ε' basis]
  exact finrank_groundSpace_eq_one_of_isNondegenerate
    ((hS.isNondegenerate_iff_isModular hC').2 hC) (hG.isCellulation_dualSystem hτ o) _

end LatticeConjectures

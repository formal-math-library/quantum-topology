/-
The state sum of a product cylinder is a projection.
-/
import Canon.LatticeConjectures.ProductCylinder
import Canon.Lemmas.LatticeConjectures.CraneYetter.BasisConjugation
import Canon.Lemmas.LatticeConjectures.CraneYetter.CylinderTransport
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCellulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCurvesTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismBases
import Canon.Lemmas.LatticeConjectures.CraneYetter.SplitBasis
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageContraction
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageGauge
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageSum
import Canon.Lemmas.LatticeConjectures.CraneYetter.VertexNets

/-!
# The state sum of a product cylinder is a projection

Two product cylinders on top of each other are again a cylinder, so the state sum of one should be
idempotent, with the state space of the Crane–Yetter theory as the space of the functions that it
fixes. For a unitary premodular category this is proved on the dual cellulation: there the state sum
is the product of the plaquette operators, which are commuting projections.

## Main results

* `LatticeConjectures.cylinderOperator_eq_of_isProductCylinder`: all product cylinders over one
  triangulation have the same state sum.
* `LatticeConjectures.isIdempotentElem_cylinderOperator`: it is idempotent.
* `LatticeConjectures.finrank_stateSpace_eq_trace`: its trace is the dimension of the state space.
-/

open CategoryTheory MonoidalCategory TensorCat
open LatticeConjectures.DualCellulation LatticeConjectures.Skein
open scoped Manifold

namespace LatticeConjectures

universe u v w w'

/-- All product cylinders over a triangulation of dimension at most three have the same state sum,
with any orientations that induce the given one on the top end. -/
theorem cylinderOperator_eq_of_isProductCylinder {Y : Type*} [TopologicalSpace Y]
    {τ : TriangulationB Y} (hτ : ∀ s ∈ τ.faces, s.card ≤ 4) (k : Type*) [Field k] {C : Type*}
    [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C) {ι : I → I → I → I → Type*}
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d)) {Z Z' : τ.Cylinder}
    (hZ : IsProductCylinder Z) (hZ' : IsProductCylinder Z') {o : τ.Orientation 3}
    (ε : Z.Orientation o) (ε' : Z'.Orientation o) :
    CraneYetter.cylinderOperator k θ S B Z ε = CraneYetter.cylinderOperator k θ S B Z' ε' := by
  obtain ⟨δ, hδ⟩ := exists_orientation_prism_cylinderOperator_eq k θ S B Z hZ.1 hZ.2.1 hZ.2.2 ε
  obtain ⟨δ', hδ'⟩ :=
    exists_orientation_prism_cylinderOperator_eq k θ S B Z' hZ'.1 hZ'.2.1 hZ'.2.2 ε'
  rw [← hδ, ← hδ', δ.eq_prismOrientation hτ, δ'.eq_prismOrientation hτ]

variable {M : Type u} [Fintype M] [DecidableEq M] {C : Type w} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- A state sum that is a product of stages, each the transpose of a product of plaquette operators,
is idempotent. -/
theorem isIdempotentElem_cylinderOperator_of_stages {D : Type u} {V E F P : Type*} [Fintype D]
    [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {b : {dir : E → D // Γ.IsBranching dir}}
    (L : PlaquetteCurves Γ P) (B : T.Braiding) {Y : Type*} [TopologicalSpace Y]
    {τ : TriangulationB Y} (θ : 𝟭 C ≅ 𝟭 C) (S : M → C) {ι : M → M → M → M → Type*}
    [∀ a b c d, Finite (ι a b c d)]
    (Bs : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (Z : τ.Cylinder) {o : τ.Orientation 3} (ε : Z.Orientation o)
    (φ : CraneYetter.State τ ι ≃
      {c : (x : E ⊕ V) → T.SiteBasis Γ x // ∀ v, T.IsAdmissibleAt Γ b.1 c v})
    (g : CraneYetter.State τ ι → ℂ) (hg : ∀ s, g s ≠ 0) {n : ℕ}
    (stage : Fin n → Matrix (CraneYetter.State τ ι) (CraneYetter.State τ ι) ℂ)
    (l : Fin n → List P) (hstage : ∀ v, (stage v).transpose = plaquetteMatrix L B φ g (l v))
    (hprod : CraneYetter.cylinderOperator ℂ θ S Bs Z ε = (List.ofFn stage).prod) :
    IsIdempotentElem (CraneYetter.cylinderOperator ℂ θ S Bs Z ε) := by
  have h := isIdempotentElem_prod_plaquetteMatrix L B φ g hg (List.ofFn l).reverse
  rw [List.map_reverse, List.map_ofFn, show plaquetteMatrix _ _ _ _ ∘ _ = _ from
    (funext hstage).symm, ← Function.comp_def, ← List.map_ofFn, ← Matrix.transpose_list_prod,
    ← hprod] at h
  exact Matrix.transpose_injective ((Matrix.transpose_mul _ _).trans h.eq)

variable {Y : Type w'} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y] {τ : TriangulationB Y}

omit [T2Space Y] in
/-- In some bases the stage of each vertex in the state sum of the prism is the transposed product
of the plaquette operators at the vertex. -/
theorem exists_bases_transpose_stageMatrix_eq (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] [Fintype (Tri τ)] [DecidableEq (Tri τ)]
    (hτ : τ.IsOfClass (𝓡 3) 1) {oτ : τ.Orientation 3}
    {G : Gluing (Tet.{u} τ) (Tri τ) (Edg τ)} (hG : IsGluingOf τ oτ G)
    (ε : τ.prism.Orientation oτ) :
    ∃ Bs : ∀ a b c d,
      Module.Basis (Σ x : M, T.V a b x × T.V c d x) ℂ (S a ⊗ S b ⟶ S c ⊗ S d),
      ∀ v, (stageMatrix ℂ θ S Bs ε v).transpose =
        plaquetteMatrix (ofSystem G.dualSystem) B (stateEquiv τ T G hG.1)
          (b := ⟨G.dualDir, G.dualDir_isBranching⟩) (stageGauge τ T G hG.1)
          (vertexPlaquettes τ G v) := by
  classical
  have := Fintype.ofFinite G.Plaquette
  obtain ⟨σ⟩ := exists_splittings hC hS
  have := hC.1
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  refine ⟨fun a b c d => σ.couponBasis a b c d, fun v => ?_⟩
  exact transpose_stageMatrix_eq_plaquetteMatrix τ T G hG.1 B (hG.plaquetteEdge_bijective hτ)
    (ribbonScalarDim_eq_qdim hC hS) v
    (fun γ β => stageMatrix_apply ℂ θ S (fun a b c d => σ.couponBasis a b c d) ε
      (fun _ hs => τ.card_le_of_chartedSpace hs) γ β)
    (fun γ β => stageEntry_couponBasis_eq G hG σ hC hS (finrank_end_of_isPremodular hC)
      v γ β)
    fun γ β => sum_netOperator_vertexPlaquettes_eq_stageModel (T := T) (B := B)
      (hG := hG) (hG.plaquetteEdge_bijective hτ) v γ β

/-- **The state sum of a product cylinder is idempotent**, for a unitary premodular category, on
every triangulation of class `C¹` of a closed oriented three-manifold and in all bases of the fusion
spaces. So the state space consists of the functions that it fixes. -/
theorem isIdempotentElem_cylinderOperator (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (o : Manifold.Orientation (𝓡 3) Y) (hτ : τ.IsOfClass (𝓡 3) 1) {Z : τ.Cylinder}
    (hZ : IsProductCylinder Z) {oτ : τ.Orientation 3} (ε : Z.Orientation oτ)
    {ι : M → M → M → M → Type*} [∀ a b c d, Finite (ι a b c d)]
    (basis : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) :
    IsIdempotentElem (CraneYetter.cylinderOperator ℂ θ S basis Z ε) := by
  classical
  obtain ⟨ε', hε'⟩ :=
    exists_orientation_prism_cylinderOperator_eq ℂ θ S basis Z hZ.1 hZ.2.1 hZ.2.2 ε
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let _ := Fintype.ofFinite (Tet.{u} τ)
  let _ := Fintype.ofFinite (Tri τ)
  obtain ⟨G, hG⟩ := exists_isGluingOf.{u} τ hτ o oτ
  obtain ⟨Bs, hBs⟩ := exists_bases_transpose_stageMatrix_eq T B θ hC S hS hτ hG ε'
  have hcard : ∀ s ∈ τ.faces, s.card ≤ 4 := fun _ hs => τ.card_le_of_chartedSpace hs
  rw [← hε']
  refine isIdempotentElem_cylinderOperator_of_bases hC (finrank_end_of_isPremodular hC) Bs basis
    τ.prism ε' (natCard_cofaces_prism_le_two τ hcard (natCard_cofaces_le_two_of_isOfClass hτ o)) ?_
  exact isIdempotentElem_cylinderOperator_of_stages (ofSystem G.dualSystem) B θ S Bs τ.prism ε'
    (b := ⟨G.dualDir, G.dualDir_isBranching⟩) (stateEquiv τ T G hG.1) _
    (stageGauge_ne_zero τ T G hG.1) _ _ hBs (cylinderOperator_prism_eq_prod hcard ε')

open Classical in
/-- **The dimension of the state space is the trace of the state sum of a product cylinder**, the
state sum in which the two ends carry the same state. -/
theorem finrank_stateSpace_eq_trace (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (hl : CraneYetter.IsSimpleLabelling ℂ θ S)
    (o : Manifold.Orientation (𝓡 3) Y) (hτ : τ.IsOfClass (𝓡 3) 1) {Z : τ.Cylinder}
    (hZ : IsProductCylinder Z) {oτ : τ.Orientation 3} (ε : Z.Orientation oτ)
    {ι : M → M → M → M → Type*} [∀ a b c d, Finite (ι a b c d)]
    (basis : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) :
    (Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S hl basis Z ε) : ℂ) =
      (CraneYetter.cylinderOperator ℂ θ S basis Z ε).trace := by
  have h : IsIdempotentElem (Matrix.toLin' (CraneYetter.cylinderOperator ℂ θ S basis Z ε)) :=
    (Matrix.toLin'_mul _ _).symm.trans (congrArg Matrix.toLin'
      (isIdempotentElem_cylinderOperator T B θ hC S hS o hτ hZ ε basis).eq)
  rw [finrank_stateSpace_eq_rank, Matrix.rank, ← Matrix.toLin'_apply', ← Matrix.trace_toLin'_eq,
    (LinearMap.IsIdempotentElem.isProj_range _ h).trace]

end LatticeConjectures

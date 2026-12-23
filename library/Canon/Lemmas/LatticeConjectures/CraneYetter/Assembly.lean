/-
The Crane–Yetter state space of a prism as the ground space of the dual cellulation.
-/
import Canon.CraneYetter.StateSpace
import Canon.Lemmas.LatticeConjectures.CraneYetter.ConfigEquiv
import Canon.Lemmas.LatticeConjectures.CraneYetter.GroundRange
import Canon.Lemmas.LatticeConjectures.CraneYetter.StateSpaceRank

/-!
# The state space of a cylinder as a ground space

A state sum of a cylinder that is a multiple of a product of stages, each the transpose of a
product of plaquette operators of the dual cellulation in one choice of scales, has the dimension
of the ground space as rank.

## Main definitions

* `LatticeConjectures.DualCellulation.stateEquiv`: the states of a triangulation in split bases
  as the admissible configurations on the dual cellulation.

## Main results

* `LatticeConjectures.finrank_stateSpace_eq_finrank_groundSpace_of_stages`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

namespace LatticeConjectures

universe u v w w'

section Rank

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} [Fintype P]
  (L : PlaquetteCurves Γ P) (B : T.Braiding)

omit [Fintype P] in
/-- The transposes of products of plaquette operators that meet every plaquette multiply to a
matrix of the rank of the ground space, in any order and up to a scalar. -/
theorem finrank_range_toLin'_eq_finrank_groundSpace_of_transpose {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (φ : ι ≃ {c : (x : E ⊕ V) → T.SiteBasis Γ x // ∀ v, T.IsAdmissibleAt Γ b.1 c v})
    (g : ι → ℂ) (hg : ∀ i, g i ≠ 0) {n : ℕ} (stage : Fin n → Matrix ι ι ℂ) (l : Fin n → List P)
    (hstage : ∀ v, (stage v).transpose = plaquetteMatrix L B φ g (l v))
    (hl : ∀ p, ∃ v, p ∈ l v) {c : ℂ} (hc : c ≠ 0) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (c • (List.ofFn stage).prod))) =
      Module.finrank ℂ (L.groundSpace T B b) := by
  rw [map_smul, LinearMap.range_smul _ _ hc,
    ← finrank_range_toLin'_eq_finrank_groundSpace L B φ g hg (List.ofFn l).reverse fun p => by
      obtain ⟨v, hv⟩ := hl p
      exact ⟨l v, by simp, hv⟩]
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.rank, ← Matrix.rank,
    ← Matrix.rank_transpose, Matrix.transpose_list_prod]
  simp [List.map_reverse, List.map_ofFn, Function.comp_def, hstage]

end Rank

variable {Y : Type w'} [TopologicalSpace Y] (τ : TriangulationB Y)

/-- **States as configurations.** The states of a triangulation in split bases are the admissible
configurations on the dual cellulation of a gluing with its faces. -/
noncomputable def DualCellulation.stateEquiv {M : Type u} [Fintype M] [DecidableEq M]
    (T : FusionTheory M) {Q : Type*}
    (G : DualCellulation.Gluing (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
      τ.complex.toPreAbstractSimplicialComplex.OrdTriangle Q)
    [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
    [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
    (hG : ∀ σ, G.face σ = ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3]) :
    CraneYetter.State τ (fun a b c d => Σ x : M, T.V a b x × T.V c d x) ≃
      {c : (e : (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron ⊕
          τ.complex.toPreAbstractSimplicialComplex.OrdTriangle) ⊕
          (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Bool)) →
          T.SiteBasis G.dualMap e //
        ∀ v, T.IsAdmissibleAt G.dualMap G.dualDir c v} :=
  (Equiv.sigmaCongrRight fun l => (Equiv.piCongrLeft' _ Equiv.ulift.symm).trans
    (Equiv.piCongrRight fun σ => Equiv.cast (by rw [hG σ]; rfl))).trans (G.configEquiv T)

section StateSpace

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {M D : Type u} [Fintype M] [DecidableEq M]
  {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
  (L : PlaquetteCurves Γ P) (B : T.Braiding) {τ}

open Classical in
/-- **A state space as a ground space.** If the state sum of a cylinder is a multiple of a
product of stages that are transposes of products of plaquette operators, the state space has
the dimension of the ground space. -/
theorem finrank_stateSpace_eq_finrank_groundSpace_of_stages (θ : 𝟭 C ≅ 𝟭 C) (S : M → C)
    (hlab : CraneYetter.IsSimpleLabelling ℂ θ S)
    {ι : M → M → M → M → Type*} [∀ a b c d, Finite (ι a b c d)]
    (Bs : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (Z : τ.Cylinder) {o : τ.Orientation 3} (ε : Z.Orientation o)
    (φ : CraneYetter.State τ ι ≃
      {c : (x : E ⊕ V) → T.SiteBasis Γ x // ∀ v, T.IsAdmissibleAt Γ b.1 c v})
    (g : CraneYetter.State τ ι → ℂ) (hg : ∀ s, g s ≠ 0) {n : ℕ}
    (stage : Fin n → Matrix (CraneYetter.State τ ι) (CraneYetter.State τ ι) ℂ)
    (l : Fin n → List P) (hstage : ∀ v, (stage v).transpose = plaquetteMatrix L B φ g (l v))
    (hl : ∀ p, ∃ v, p ∈ l v) {c : ℂ} (hc : c ≠ 0)
    (hprod : CraneYetter.cylinderOperator ℂ θ S Bs Z ε = c • (List.ofFn stage).prod)
    (hC : TensorCat.IsPremodular ℂ θ := by assumption) :
    Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S hlab Bs Z ε) =
      Module.finrank ℂ (L.groundSpace T B b) := by
  rw [finrank_stateSpace_eq_rank, Matrix.rank, ← Matrix.toLin'_apply', hprod,
    finrank_range_toLin'_eq_finrank_groundSpace_of_transpose L B φ g hg stage l hstage hl hc]

end StateSpace

end LatticeConjectures

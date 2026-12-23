/-
The terms of the Walker–Wang Hamiltonian are commuting projections.
-/
import Canon.HigherFusion.WalkerWang.Excitation
import Canon.Lemmas.FurtherTheory.WalkerWang.PlaquetteCommute
import Canon.Lemmas.HigherFusion.WalkerWang.HalfSpaceNode
import Canon.Lemmas.HigherFusion.WalkerWang.TermCommute
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The Walker–Wang Hamiltonian is a sum of commuting projections

Each node and each plaquette of the half space has a projection in the Hamiltonian, and any two of
them commute, for every lattice, every theory and every braiding.

## Main results

* `HigherFusion.WalkerWang.isStarProjection_and_commute_hamiltonianTerms`.
-/

namespace HigherFusion.WalkerWang

open Quantum.Lattice

/-- An operator that is diagonal in a volume is diagonal in every larger one. -/
theorem isDiag_opMatrix_includeOp {V : Type*} [DecidableEq V] {d : V → ℕ} {X Λ : Finset V}
    (h : X ⊆ Λ) {a : VolumeOp d X} (ha : (opMatrix a).IsDiag) :
    (opMatrix (includeOp h a)).IsDiag := fun u v huv =>
  (opMatrix_includeOp h a u v).trans <| ite_eq_right_iff.2 fun hoff => ha fun hX =>
    huv <| funext fun i => if hi : (i : V) ∈ X then congrFun hX ⟨i, hi⟩ else hoff i hi

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding) {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}

/-- **The Walker–Wang Hamiltonian is a sum of commuting projections**: its terms are projections and
any two of them commute. -/
theorem isStarProjection_and_commute_hamiltonianTerms (hι : IsQuasiLocalAlgebra (localDim T) ι) :
    (∀ k, IsStarProjection (hamiltonianTerms S T B hι k)) ∧
      ∀ k k', Commute (hamiltonianTerms S T B hι k) (hamiltonianTerms S T B hι k') := by
  classical
  have key {X Y : Finset Site} {a : VolumeOp (localDim T) X} {b : VolumeOp (localDim T) Y}
      (h : Commute (includeOp (Finset.subset_union_left : X ⊆ X ∪ Y) a)
        (includeOp (Finset.subset_union_right : Y ⊆ X ∪ Y) b)) : Commute (ι X a) (ι Y b) := by
    rw [← hι.apply_includeOp Finset.subset_union_left a,
      ← hι.apply_includeOp Finset.subset_union_right b]
    exact h.map (ι _)
  refine ⟨Sum.rec (fun x => (isStarProjection_vertexTerm S T x).map (ι _))
    fun P => (isStarProjection_plaquetteTerm S T B P).map (ι _), ?_⟩
  have hd (x : Node) {X : Finset Site} (h : nodeSites S x ⊆ X) :
      ∃ d, opMatrix (includeOp h (vertexTerm S T x)) = Matrix.diagonal d := by
    refine ⟨_, (isDiag_opMatrix_includeOp h ?_).diagonal_diag.symm⟩
    rw [vertexTerm, opMatrix, StarAlgEquiv.symm_apply_apply]
    exact Matrix.isDiag_diagonal _
  rintro (x | P) (y | Q)
  · refine key (opMatrix_injective ((map_mul _ _ _).trans (Eq.trans ?_ (map_mul _ _ _).symm)))
    obtain ⟨c, hc⟩ := hd x (Finset.subset_union_left : _ ⊆ nodeSites S x ∪ nodeSites S y)
    obtain ⟨d, hd⟩ := hd y (Finset.subset_union_right : _ ⊆ nodeSites S x ∪ nodeSites S y)
    exact (congrArg₂ _ hc hd).trans ((Matrix.commute_diagonal c d).trans
      (congrArg₂ _ hd hc).symm)
  · exact key (commute_vertexTerm_plaquetteTerm _ _)
  · exact (key (commute_vertexTerm_plaquetteTerm _ _)).symm
  · exact key (FurtherTheory.WalkerWang.commute_plaquetteTerm _ _)

end HigherFusion.WalkerWang

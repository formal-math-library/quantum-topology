/-
Homomorphisms into the group of a manifold whose image is in no peripheral subgroup.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SidePieces
import Canon.Lemmas.TopManifold.Boundary

/-!
# Homomorphisms that avoid the boundary

Let `A` be a compact manifold with boundary.  The proofs say that a homomorphism `θ` into `π₁(A, a)`
avoids the boundary when its image keeps no lift of a component of the boundary to the universal
cover.  The subgroups that keep a lift are those of the peripheral structure, so this means that the
image of `θ` is contained in no peripheral subgroup.

## Main results

* `Published3.Links.AvoidsBoundary.stabilizer_of`
* `Published3.Links.AvoidsBoundary.avoidsBoundary_iff`
-/

open Set MulAction BordismB UniversalPairing FundamentalGroup
open FieldTheoryResults.UniversalPairing (boundaryInclusion)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)
open scoped Manifold

namespace Published3.Links.AvoidsBoundary

/-- The stabiliser of a piece over a subset is the subgroup that the subset carries, read along the
path of the piece. -/
theorem stabilizer_of {X : Type*} [TopologicalSpace X] {B : Set X} {x : X} (b : B)
    (γ : Path (b : X) x) : stabilizer (FundamentalGroup X x) (Piece.of b.2 (qmk γ.symm)) =
      peripheralSubgroupB B b γ := by
  have h : (fundamentalGroupMulEquivOfPath γ.symm).symm = fundamentalGroupMulEquivOfPath γ :=
    MulEquiv.ext fun g => (MulEquiv.symm_apply_eq _).2
      (fundamentalGroupMulEquivOfPath_symm_apply γ g).symm
  ext g
  rw [mem_stabilizer_iff, Piece.smul_mk_eq_iff, peripheralSubgroupB, MonoidHom.map_range, ← h]
  rfl

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : SigmaManifold S} {a : A.carrier} {Q : Type}
  [Group Q]

/-- **Homomorphisms that avoid the boundary** are those whose image is in no subgroup of the
peripheral structure. -/
theorem avoidsBoundary_iff (θ : Q →* FundamentalGroup A.carrier a) :
    AvoidsBoundary θ ↔
      ∀ C ∈ peripheralStructureB (m + 1) A.carrier a, ∀ K ∈ C, ¬ θ.range ≤ K := by
  have hA : TopManifold.boundary (m + 1) A.carrier = range (boundaryInclusion A) :=
    TopManifold.boundary_eq_modelBoundary.trans A.isBoundary_boundaryMap.2.2.1.symm
  rw [AvoidsBoundary, peripheralStructureB, hA]
  constructor
  · rintro h _ ⟨b, γ, rfl⟩ _ ⟨g, rfl⟩
    rw [← stabilizer_of, ← stabilizer_smul_eq_stabilizer_map_conj]
    exact h _
  · intro h e
    obtain ⟨x, hx, c, rfl⟩ := e.exists_of
    induction c using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have h1 := stabilizer_of ⟨x, hx⟩ γ.symm
      rw [γ.symm_symm] at h1
      refine h1 ▸ h _ ⟨⟨x, hx⟩, γ.symm, rfl⟩ _ ⟨(1 : FundamentalGroup A.carrier a), ?_⟩
      rw [map_one]
      exact (Subgroup.map_id _).symm

end Published3.Links.AvoidsBoundary

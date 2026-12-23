/-
The maps of a stabilization next to an `X` on the associated graded complexes: they commute or
anticommute with the differentials and are bijective on homology.
-/
import Canon.Lemmas.Grid.SignedStabilizationInstances

/-!
# The stabilization maps of the associated graded complexes

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`, for signs `S'` of `G'` that can serve and their restriction `S` to `G`.  The operator algebra
of `Canon.Lemmas.Grid.SignedStabilizationAlgebra` gives, for the differentials
`Grid.Diagram.blockedBoundary` of the associated graded complexes:

* for a block of the first pattern, the composite of the signed count of the empty rectangles
  through the `X` of the new column and of the projection `Grid.Diagram.stabProj` anticommutes
  with the differentials (`Grid.Diagram.StabX.stabProj_comp_comp_blockedBoundary`) and is
  injective and surjective on homology;
* for a block of the second pattern, the inclusion `Grid.Diagram.stabEmbed` commutes with the
  differentials (`Grid.Diagram.StabX.stabEmbed_comp_blockedBoundary`) and is injective and
  surjective on homology.

These are the hypotheses on the part of a filtered map that preserves the Alexander gradings in
the criterion `Grid.Diagram.filteredEquiv_of_gradedQuasiIso`.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ} {k : Type*} [CommRing k] {G : Diagram n} {G' : Diagram (n + 1)}
  {j : Fin n} {p rO rX : Fin (n + 1)} {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}

/-! ### The first pattern -/

/-- First pattern: the signed count of the rectangles through the `X` of the new column, followed
by the projection, anticommutes with the differentials of the associated graded complexes. -/
theorem StabX.stabProj_comp_comp_blockedBoundary (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S') :
    (stabProj k p (G.X.symm j) j (G.O.symm j) ∘ₗ G'.signedCountOp k S' {p} (Pi.single p 1)) ∘ₗ
        G'.blockedBoundary k S' ∅ =
      ((((-1 : ℤˣ) : ℤ) : k)) • (G.blockedBoundary k S ∅ ∘ₗ
        (stabProj k p (G.X.symm j) j (G.O.symm j) ∘ₗ
          G'.signedCountOp k S' {p} (Pi.single p 1))) := by
  refine LinearMap.ext fun z => ?_
  simp only [blockedBoundary_eq_signedCountOp, LinearMap.comp_apply, LinearMap.smul_apply,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
  exact (h.signedStabOne hB hS' hSS').psi_comm z

/-- First pattern: the signed count of the rectangles through the `X` of the new column, followed
by the projection, is injective on the homology of the associated graded complexes: a cycle
whose image is a boundary is a boundary. -/
theorem StabX.mem_range_of_stabProj_mem_range (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k)
    (hz : G'.blockedBoundary k S' ∅ z = 0)
    (hb : (stabProj k p (G.X.symm j) j (G.O.symm j) ∘ₗ
      G'.signedCountOp k S' {p} (Pi.single p 1)) z ∈ LinearMap.range (G.blockedBoundary k S ∅)) :
    z ∈ LinearMap.range (G'.blockedBoundary k S' ∅) := by
  simp only [blockedBoundary_eq_signedCountOp] at hz hb ⊢
  obtain ⟨b, hb⟩ := hb
  obtain ⟨w, hw⟩ := (h.signedStabOne hB hS' hSS').psi_injective z hz b hb.symm
  exact ⟨w, hw.symm⟩

/-- First pattern: the signed count of the rectangles through the `X` of the new column, followed
by the projection, is surjective on the homology of the associated graded complexes: every cycle
is the image of a cycle. -/
theorem StabX.exists_sub_stabProj_mem_range (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (hc : G.blockedBoundary k S ∅ c = 0) :
    ∃ z, G'.blockedBoundary k S' ∅ z = 0 ∧
      c - (stabProj k p (G.X.symm j) j (G.O.symm j) ∘ₗ
        G'.signedCountOp k S' {p} (Pi.single p 1)) z ∈
        LinearMap.range (G.blockedBoundary k S ∅) := by
  have hA := h.signedStabOne hB hS' hSS'
  simp only [blockedBoundary_eq_signedCountOp] at hc ⊢
  refine ⟨-G'.signedCountOpThrough k S' p 0 (stabEmbed k p (G.X.symm j) j c), ?_, ?_⟩
  · rw [map_neg, hA.phi_comm, hc, map_zero, map_zero, neg_zero, neg_zero]
  · rw [LinearMap.comp_apply, map_neg, map_neg, hA.psi_phi, neg_neg, sub_self]
    exact Submodule.zero_mem _

/-! ### The second pattern -/

/-- Second pattern: the inclusion commutes with the differentials of the associated graded
complexes. -/
theorem StabX.stabEmbed_comp_blockedBoundary (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S') :
    stabEmbed k p (G.X.symm j) j ∘ₗ G.blockedBoundary k S ∅ =
      ((((1 : ℤˣ) : ℤ) : k)) • (G'.blockedBoundary k S' ∅ ∘ₗ stabEmbed k p (G.X.symm j) j) := by
  refine LinearMap.ext fun c => ?_
  simp only [blockedBoundary_eq_signedCountOp, LinearMap.comp_apply, Units.val_one, Int.cast_one,
    one_smul]
  exact ((h.signedStabTwo hB hS' hSS').phi_comm c).symm

/-- Second pattern: the inclusion is injective on the homology of the associated graded
complexes: a chain whose image is a boundary is a boundary. -/
theorem StabX.mem_range_of_stabEmbed_mem_range (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hb : stabEmbed k p (G.X.symm j) j c ∈ LinearMap.range (G'.blockedBoundary k S' ∅)) :
    c ∈ LinearMap.range (G.blockedBoundary k S ∅) := by
  simp only [blockedBoundary_eq_signedCountOp] at hb ⊢
  exact (h.signedStabTwo hB hS' hSS').phi_injective c hb

/-- Second pattern: the inclusion is surjective on the homology of the associated graded
complexes: every cycle is homologous to the image of a cycle. -/
theorem StabX.exists_sub_stabEmbed_mem_range (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k)
    (hz : G'.blockedBoundary k S' ∅ z = 0) :
    ∃ c, G.blockedBoundary k S ∅ c = 0 ∧
      z - stabEmbed k p (G.X.symm j) j c ∈ LinearMap.range (G'.blockedBoundary k S' ∅) := by
  simp only [blockedBoundary_eq_signedCountOp] at hz ⊢
  exact (h.signedStabTwo hB hS' hSS').phi_surjective z hz

end Diagram

end Grid

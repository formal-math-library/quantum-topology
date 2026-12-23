/-
The block sum of two grid diagrams presents a connected sum.
-/
import Canon.Lemmas.Braid.BlockOverlap
import Canon.Lemmas.Braid.BlockSumCycles
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.Torsion.BlockWord
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The block sum of two diagrams of knots presents their connected sum

The knot of a grid diagram closes the braid of the diagram.  The braid of a block sum is Markov
equivalent to the block sum of the braids of the two diagrams, whose closure is a connected sum
of their closures.

## Main results

* `Grid.Diagram.PresentsAt.exists_isConnectedSum_blockSum`: the block sum presents a connected
  sum of the knots that the two diagrams present.
-/

open scoped Manifold

namespace Grid

namespace Diagram

open Braid

variable {n o k : ℕ}

/-- A link of `ℝ³` in grid position closes the braid of its diagram. -/
theorem isClosure_of_isGridLink {G : Diagram n} {l : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} {start : Fin l → Fin n}
    (h : G.IsGridLink L start) :
    IsClosure (BraidGroup.mk _ (FreeGroup.mk G.braidWord)) L := by
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L start h
  exact ⟨_, C, rfl, hC, hLC.symm⟩

/-- A knot of `ℝ³` presented by a diagram closes the braid of the diagram. -/
theorem PresentsAt.isClosure {G : Diagram n} {c : Fin n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : G.PresentsAt ![c] K.toSphere) :
    IsClosure (BraidGroup.mk _ (FreeGroup.mk G.braidWord)) K := by
  obtain ⟨L, hL, hLK⟩ := h
  exact (isClosure_of_isGridLink hL).of_isotopic (Knot.Link.isotopic_toSphere_iff.1 hLK)

/-- **The block sum presents a connected sum** of the knots that the two diagrams present. -/
theorem PresentsAt.exists_isConnectedSum_blockSum {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}
    {c₁ : Fin (o + 1)} {c₂ : Fin (k + 1)} {K J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) (hK : G₁.PresentsAt ![c₁] K.toSphere)
    (hJ : G₂.PresentsAt ![c₂] J.toSphere) :
    ∃ (S : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (c : Fin (o + 1 + k)),
      Knot.IsConnectedSum K J S ∧ (blockSum G₁ h₂).PresentsAt ![c] S.toSphere := by
  obtain ⟨a, b, w₁, w₂, e₁, e₂, e⟩ := exists_markovEquiv_blockSum h₁ h₂
  have hK' := e₁.isClosure_iff.1 hK.isClosure
  have hJ' := e₂.isClosure_iff.1 hJ.isClosure
  have hone : ∀ {m : ℕ} (w : List (Fin (m - 1) × Bool))
      {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1},
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L →
        ClosedBraid.numCycles (strandPerm w) = 1 := fun w L hL => by
    obtain ⟨L', hL'⟩ := ClosedBraid.exists_isClosedBraid w
    exact (ClosedBraid.isClosure_of_isClosedBraid hL').card_eq.symm.trans hL.card_eq
  obtain ⟨start, hstart⟩ := (blockSum G₁ h₂).exists_start
  have hL : (blockSum G₁ h₂).IsGridLink ((blockSum G₁ h₂).gridLink start hstart.1) start :=
    ⟨hstart, isGridCurve_gridLink _ start hstart.1⟩
  suffices key : ∀ (m : ℕ) (start : Fin m → Fin (o + 1 + k))
      (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      (blockSum G₁ h₂).IsGridLink L start →
        ∃ (S : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (c : Fin (o + 1 + k)),
          Knot.IsConnectedSum K J S ∧ (blockSum G₁ h₂).PresentsAt ![c] S.toSphere from
    key _ start _ hL
  intro m start L hL
  have hc := e.isClosure_iff.1 (isClosure_of_isGridLink hL)
  obtain rfl : m = 1 := by
    obtain ⟨L', hL'⟩ := ClosedBraid.exists_isClosedBraid (Braid.blockSum w₁ w₂)
    have hm := hc.card_eq.symm.trans (ClosedBraid.isClosure_of_isClosedBraid hL').card_eq
    have hsum := numCycles_strandPerm_blockSum w₁ w₂
    have ha := hone w₁ hK'
    have hb := hone w₂ hJ'
    omega
  refine ⟨L, start 0, isConnectedSum_of_isClosure_blockSum w₁ w₂ hK' hJ' hc, L, ?_,
    Knot.Link.IsotopicB.refl _⟩
  rwa [show ![start 0] = start from funext fun i => by rw [Subsingleton.elim i 0]; rfl]

end Diagram

end Grid

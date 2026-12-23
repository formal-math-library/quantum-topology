/-
From blocks to all manifolds bounded by a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Induction
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.General
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.PrimeReverse

/-!
# Blocks suffice

Functions which decide connected irreducible three-manifolds bounded by an incompressible surface
are continued to a chain of functions which decides all three-manifolds bounded by a surface, as
long as the same loops of the surface are contractible in both.

## Main definitions and results

* `UniversalPairing.blockChain c`: the longer chain.
* `UniversalPairing.decides_blockChain`.
-/

open BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

/-- Components less handles. -/
theorem isAdditive_handleDeficit : IsAdditive handleDeficit where
  disjointUnion P Q := by
    simp only [handleDeficit, componentNumber_disjointUnion, handleNumber_disjointUnion]
    push_cast
    ring
  reverse P := by simp only [handleDeficit, componentNumber_reverse, handleNumber_reverse]

/-- Sums over the irreducible summands. -/
theorem isAdditive_primeSum {c : DiffeoClass 3 → ℝ} (hc : ∀ P, c P.reverse = c P) :
    IsAdditive (primeSum c) where
  disjointUnion := primeSum_disjointUnion c
  reverse P := by
    classical
    rw [primeSum, summandCount_reverse, Finsupp.sum_mapDomain_index (by simp)
      fun C k k' => by push_cast; ring]
    exact Finset.sum_congr rfl fun C _ => congrArg (_ * ·) (hc C)

/-- Pairs of summands which are the reverse of each other. -/
theorem summandProduct_reverse (P : DiffeoClass 3) :
    summandProduct P.reverse = summandProduct P := by
  rw [summandProduct, summandProduct, involutive_reverse, countProduct_comm, mul_comm]

variable {ι : Type*}

/-- The chain of functions of closed three-manifolds which is built on functions that decide
blocks. -/
def blockChain (c : ι → DiffeoClass 3 → ℝ) :
    WithTop (WithBot (WithTop (WithBot ι))) → DiffeoClass 3 → ℝ :=
  append (prepend (fun P => (componentNumber P : ℝ)) (append
    (prepend handleDeficit fun i => primeSum (c i)) (componentSum summandProduct))) componentProduct

variable [LinearOrder ι] [WellFoundedLT ι] {c : ι → DiffeoClass 3 → ℝ}

/-- **Blocks suffice.** -/
theorem decides_blockChain (hc : ∀ i P, c i P.reverse = c i P) (H : DecidesBlocks c)
    {S : ClosedOrientedManifold 2} {A B : SigmaManifold S} (h : SameKernel A B) :
    Decides (blockChain c) A B :=
  decides_of_sameKernel (isAdditive_append (isAdditive_prepend isAdditive_handleDeficit fun i =>
    isAdditive_primeSum (hc i)) (isAdditive_componentSum summandProduct_reverse))
    (fun h => decides_of_connectedSpace hc (fun hA hB => IsReduced.decides H hA hB) h) h

end UniversalPairing

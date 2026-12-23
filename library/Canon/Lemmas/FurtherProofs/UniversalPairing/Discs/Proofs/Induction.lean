/-
Irreducible manifolds in which the same loops of the boundary are contractible.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Proofs.Base
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Existence
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.CommonDisc
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Defects
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Kernel
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Weight

/-!
# From incompressible surfaces to all surfaces

Two irreducible manifolds are bounded by a surface, all their components meet it, and the same loops
of the surface are contractible in both.  If some essential loop is, then both manifolds are cut
along discs with one rim.  After finitely many cuts the surface is incompressible, and the manifolds
consist of connected blocks.  So functions which decide blocks decide the manifolds, summed over the
irreducible summands.

## Main results

* `UniversalPairing.IsReduced.decides`
-/

open Set Function Topology BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- An irreducible manifold other than the sphere is its only summand. -/
theorem primeSum_of_isIrreducible (c : DiffeoClass 3 → ℝ) (X : ClosedOrientedManifold 3)
    [ConnectedSpace X.carrier] (hX : Manifold3.IsIrreducible X.carrier)
    (hs : IsEmpty (X.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    primeSum c (.mk X) = c (.mk X) := by
  rw [primeSum, summandCount_of_isIrreducible X hX (not_nonempty_iff.2 hs)]
  simp

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- **Reduced manifolds with the same kernel** are decided by sums over the irreducible summands of
functions which decide blocks, after the number of components less that of handles. -/
theorem IsReduced.decides {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {c : ι → DiffeoClass 3 → ℝ}
    (hc : DecidesBlocks c) (hA : IsReduced A) (hB : IsReduced B) (hAB : SameKernel A B) :
    Decides (prepend handleDeficit fun i => primeSum (c i)) A B := by
  induction hn : Canon.surfaceWeight S.carrier using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p)
    · have he : ∀ P Q : DiffeoClass 3, (handleNumber (P.disjointUnion Q) : ℝ) =
          handleNumber P + handleNumber Q := fun P Q => by
        rw [handleNumber_disjointUnion, Int.cast_add]
      exact decides_of_incompressible
        (fun i X _ hX hs => primeSum_of_isIrreducible (c i) X hX hs) hc
        (fun i => additive_empty (primeSum_disjointUnion (c i)))
        (fun i => primeSum_disjointUnion (c i)) (additive_empty he) he
        (fun X _ hX => by rw [handleNumber_of_isIrreducible X hX, Int.cast_zero])
        hA.isIrreducible hB.isIrreducible h
        (fun p => (injective_iff_map_eq_one _).2 fun l hl =>
          (injective_iff_map_eq_one _).1 (h p) l ((hAB p l).2 hl)) hA.exists_mem hB.exists_mem
    · obtain ⟨p, hp⟩ := not_forall.1 h
      obtain ⟨k, hk, hno, ⟨d, hd⟩, d', hd'⟩ := hAB.exists_common_disc hp
      obtain ⟨S', i, e, he, heo⟩ := hk.exists_isCapped
      obtain ⟨A', j, f, hf⟩ := hd.exists_isDiscCut hk he heo
      obtain ⟨B', j', f', hf'⟩ := hd'.exists_isDiscCut hk he heo
      exact hf.decides hf' hA.exists_mem (ih _ (hn ▸ hk.surfaceWeight_lt he hno)
        ⟨hf.isIrreducible hA.isIrreducible, hf.exists_mem_connectedComponent hA.exists_mem⟩
        ⟨hf'.isIrreducible hB.isIrreducible, hf'.exists_mem_connectedComponent hB.exists_mem⟩
        (hf.sameKernel hf' hAB) rfl)

end UniversalPairing

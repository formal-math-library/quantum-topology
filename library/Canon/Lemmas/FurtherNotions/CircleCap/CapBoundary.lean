/-
Capping a circle is a chain map, up to sign.
-/
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.Lemmas.FurtherNotions.CircleCap.CapCell

/-!
# Capping a circle commutes with the boundary

## Main results

* `FurtherNotions.CircleCap.boundaryChain_cap`: up to the sign `(-1) ^ d`, capping a circle is a
  chain map.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization CellList

variable {L : Type u} (K : Type w) [Field K] [CharZero K] (d : ℤ)

theorem degree_capCell (b : L) : (capCell b).degree d = -d := by
  simp [capCell, degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]

omit [CharZero K] in
theorem boundarySum_capCell (b : L) : boundarySum K d (capCell b) = 0 := by
  rw [boundarySum, boundaryTerms_eq_nil d _ fun x hx => ?_, signedSum_nil]
  simp only [capCell, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [CellItem.annulusIndex, CellItem.word]

variable {α X : OpenClosedBoundary L}

/-- **Capping a circle is a chain map**, up to the sign of its degree. -/
theorem boundaryChain_cap (b : L) (x : SurfaceChains K d α (X.union (circleBoundary L))) :
    boundaryChain K d _ _ (cap K d α X b x) =
      ((d.negOnePow : ℤ) : K) • cap K d α X b (boundaryChain K d _ _ x) := by
  have h := unionChains_mem (K := K) (d := d) (surfaceId_mem (α := X)) (chainClass_mem (capCell b))
  have e : boundaryChain K d _ _ (unionChains K d _ _ _ _ (surfaceId K d X)
      (chainClass K d (capCell b))) = 0 := by
    rw [boundaryChain_unionChains _ surfaceId_mem, boundaryChain_chainClass
      (isNodal_capCell b), boundarySum_capCell, map_zero, ← surfaceRelabel_refl,
      boundaryChain_surfaceRelabel, map_zero, LinearMap.zero_apply, zero_add]
    exact smul_zero (M := K) (A := SurfaceChains K d (X.union _) (X.union _)) _
  rw [degree_capCell, zero_add] at h
  refine (boundaryChain_glueChain x h).trans ?_
  rw [e, map_zero, zero_add, Int.negOnePow_neg]
  rfl

end FurtherNotions.CircleCap

end

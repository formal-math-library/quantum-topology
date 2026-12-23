/-
Strings along one open path have the fusion statistics of the category.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PairStatistics
import Canon.Lemmas.FurtherTheorems.WalkerWang.StringFusion

/-!
# The fusion statistics of strings

Two strings along one open path are a sum over their channels of one string, with the gauges of
pairs of junctions at both ends. If the path runs along the two edges at its ends, in one sheet,
then the exchanges in these gauges cancel, and their F-symbols fuse the strings.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.hasFusionStatistics_endOp`
-/

-- the sums over junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

open FusionTheory LatticeConjectures FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K}
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}}

/-- **The strings along an open path have the fusion statistics of the category**, if the path runs
along the two edges at its ends, in one sheet. -/
theorem hasFusionStatistics_endOp (hC : C.stop ≠ C.start)
    (hsheet : C.stop.2.2.1 = C.start.2.2.1) (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1)
    (hb' : b.1 (Γ.edge C.stop.1) ≠ C.stop.1) :
    HasFusionStatistics fun s κ ι => C.endOp T B b s κ ι := by
  rw [show (fun s κ ι => C.endOp T B b s κ ι) = fun s κ ι => C.layOp T B b s ⟨s, κ⟩ ⟨s, ι⟩ from rfl]
  refine hasFusionStatistics_of_bondGauge B C.start.2.2.1
    (W := fun s κ ι => C.layOp T B b s κ ι) fun s t κ ι φ ψ => ?_
  refine (layOp_mul_layOp hC (κ, ι) (φ, ψ)).trans ?_
  rw [show runsAlong Γ b true C.start.1 = true by simp [runsAlong, hb],
    show runsAlong Γ b true C.stop.1 = true by simp [runsAlong, hb'], hsheet]

end FurtherNotions.BoundaryStrings.StringPath

/-
Classes of the coverings of derived subgroups die in the torus.
-/
import Canon.Lemmas.Knot.Solvable.PieceClass
import Canon.Lemmas.SingularHomology.SurfaceClassLift
import Canon.Lemmas.TopManifold.PlumbingSolution

/-!
# Classes of coverings and maps to the torus

Let `E → W` be the covering of a derived subgroup of `π₁(W)` other than the whole group.  Every map
from `W` to the torus lifts, on `E`, to the plane, so it sends the second homology of `E` to zero.

## Main results

* `FurtherNotions.Wall.integralH2Map_torus_eq_zero`: the classes of `E` die in the torus.
-/

open AlgebraicTopology SingularHomology SingularHomology.SphereProduct TopManifold

noncomputable section

/-- **The classes of the covering of a derived subgroup die in the torus.** -/
theorem FurtherNotions.Wall.integralH2Map_torus_eq_zero {E W : Type} [TopologicalSpace E]
    [TopologicalSpace W] [PathConnectedSpace E] [LocallyPathConnectedSpace E] {q : C(E, W)} {e : E}
    {n : ℕ} (hn : 1 ≤ n)
    (hN : (FundamentalGroup.Concat.map q (rfl : q e = q e)).range = derivedSeries _ n)
    (p : C(W, Circle × Circle)) (z : integralH2 E) : integralH2Map p (integralH2Map q z) = 0 := by
  rw [← map_comp_apply]
  refine AlgebraicTopology.integralH2Map_torus_eq_zero (e := e) (fun γ => ?_) z
  have h := map_derivedSeries_le_derivedSeries (FundamentalGroup.map p (q e)) 1
    (Subgroup.mem_map_of_mem _ (derivedSeries_antitone _ hn
      ((range_map_eq_derivedSeries hN).le ⟨γ, rfl⟩)))
  rw [Plumbing.derivedSeries_one_fundamentalGroup, Subgroup.mem_bot] at h
  induction γ using Path.Homotopic.Quotient.ind
  exact h

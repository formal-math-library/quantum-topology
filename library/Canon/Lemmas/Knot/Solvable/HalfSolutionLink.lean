/-
Half-solutions and dual classes.
-/
import Canon.Knot.Solvable.Lagrangian
import Canon.Knot.Solvable.Statements.HalfSolution
import Canon.Lemmas.Knot.Solvable.CyclicCovering
import Canon.Lemmas.Knot.Solvable.DualClasses
import Canon.Lemmas.Knot.Solvable.PushNumber
import Canon.Lemmas.Knot.Solvable.TrivialCovering
import Canon.Lemmas.Knot.Solvable.WallNumber
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.MixedLemmas.HalfSolvable.OrientedCover

/-!
# Half-solutions are bordisms with dual classes

For a space with infinite cyclic first homology the covering of the commutator subgroup is the
infinite cyclic covering.  So a `(0.5)`-solution of a zero surgery is an `H₁`-bordism with dual
classes of the levels `1` and `0`.

## Main results

* `MixedLemmas.isHalfSolution_iff`: the comparison of the definitions.
-/

open Supplements AlgebraicTopology CategoryTheory SingularHomology TopManifold Topology

variable {W : Type} [TopologicalSpace W]

namespace MixedLemmas

/-- **The two definitions of half-solutions agree.**  A `(0.5)`-solution is an `H₁`-bordism with
dual classes of the levels `1` and `0` whose first homology is infinite cyclic. -/
theorem isHalfSolution_iff {M : Type} [TopologicalSpace M] {i : C(M, W)} :
    IsHalfSolution i ↔ IsH1Bordism i ∧ HasDualClasses 1 0 W ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃+ ℤ) := by
  constructor
  · rintro ⟨hW, hc, hi, hr, hb, ⟨a⟩, o, E, _, p, t, o', m, l, d, hp, hll, hld, hrank⟩
    refine ⟨⟨hW, hc, hi, hr, hb⟩, ?_, ⟨a⟩⟩
    have := hp.2.2.1
    have := hp.2.1.pathConnectedSpace p.continuous
    have := hW.1.t2Space
    obtain ⟨e⟩ := (inferInstance : Nonempty E)
    refine ⟨E, W, inferInstance, inferInstance, p, .id W, e, o', o, m, l, d, fun i j =>
      ⟨hp.isNormalCovering, hp.2.1, hp.2.2.1, (hll i j).2.1, hp.range_eq_derivedSeries a e,
        fun τ γ => ?_⟩, fun i j => FurtherNotions.Wall.isIntersectionNumber_id (hld i j), hrank⟩
    obtain ⟨n, hn⟩ := hp.1.exists_zpow_eq_of_comp_eq hp.2.2.2.1 τ.1.continuous (congrFun τ.2)
    have h := (hll i j).2.2 n
    rw [show t ^ n = τ.1 from Homeomorph.ext fun x => (congrFun hn x).symm] at h
    exact h
  · rintro ⟨⟨hW, hc, hi, hr, hb⟩, ⟨E', E, _, _, r, q, e, o', o, m, l, d, hll, hld, hrank⟩, ⟨a⟩⟩
    rcases m with _ | m
    · obtain ⟨oW⟩ := hW.2.2.1
      obtain ⟨F, _, p, t, hp, ⟨oF⟩⟩ := HalfSolvable.exists_oriented_covering hW.1 oW a
      exact ⟨hW, hc, hi, hr, hb, ⟨a⟩, oW, F, _, p, t, oF, 0, Fin.elim0, Fin.elim0, hp,
        fun i => i.elim0, fun i => i.elim0, hrank⟩
    · obtain ⟨hn, hs, _, ho', hN, -⟩ := hll 0 0
      obtain ⟨hnq, hsq, _, ⟨oW, hoW⟩, hNq, -⟩ := hld 0 0
      obtain ⟨t, ht⟩ := FurtherNotions.Wall.exists_isInfiniteCyclicCovering hn hs a hN
      refine ⟨hW, hc, hi, hr, hb, ⟨a⟩, oW, E', _, q.comp r, t, o', _, l,
        fun j => HalfSolvable.push₂ q (d j), ht, fun i j => ⟨ht, ho', fun n => ?_⟩, fun i j => ?_,
        hrank⟩
      · have h := (hll i j).2.2.2.2.2 ⟨t ^ n, funext (t.apply_zpow_eq_of_apply_eq_iff ht.2.2.2.1 n)⟩
          (PathConnectedSpace.somePath e _)
        exact h
      · classical
        have := hW.2.1
        have h := FurtherNotions.Wall.isIntersectionNumber_push_finsum
          (HalfSolvable.isTopologicalManifold_of_isCoveringMap hW.1 hnq.isCoveringMap) hW.1 hnq hsq
          hoW (hld i j).deck
        rw [HalfSolvable.push_comp_apply]
        rw [finsum_eq_single _ 1 fun τ hτ => if_neg fun h => hτ h.2] at h
        simpa using h

end MixedLemmas

/-
A cycle of torsion generators of one degree, row by row.
-/
import Canon.Lemmas.FloerTheory.TopGenerator.Torsion
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# The rows of a torsion cycle

Between torsion generators a disc of index one has the multiplicity at the basepoint fixed by the
degrees, so the differential of `CF^{≤0}` has finite rows on the torsion generators, and a cycle
of them has vanishing sums at every level (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Section 4.2).

## Main results

* `FloerTheory.TriangleEdges.sum_count_eq_zero`: the sums of a cycle.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FloerTheory.TriangleEdges

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
  (hz : z ∈ offCurves (range ∘ α) (range ∘ β))

include hα hβ hαβ hz in
/-- A row of the differential at a torsion generator has finitely many entries. -/
theorem finite_count_ne_zero {M : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → ℤ}
    (hM : IsTorsionDegree (range ∘ α) (range ∘ β) z M)
    {q : ↥(torus (range ∘ α) ∩ torus (range ∘ β))}
    (hq : IsTorsionGenerator (range ∘ α) (range ∘ β) z q)
    (q' : ↥(torus (range ∘ α) ∩ torus (range ∘ β))) :
    {n | DiscLevels.count α β z J q q' n ≠ 0}.Finite := by
  refine (finite_singleton ((1 - (M q - M q')) / 2)).subset fun n hn => ?_
  simp only [mem_ofPred_eq, DiscLevels.count, levelCount] at hn
  split_ifs at hn with hneg
  · exact absurd rfl hn
  obtain ⟨φ, hφ⟩ : ∃ φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) q.1 q'.1,
      IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z φ n := by
    by_contra! h
    refine hn (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_)
    rintro ⟨hμ, -, hk⟩
    exact h φ hμ ((hk n).2 rfl)
  have hq' := TopGenerator.isTorsionGenerator_of_areInOneSpinClass hα hβ hαβ hz hq
    ⟨φ, 1, n, hφ.1, hφ.2⟩
  have := hM q q' hq hq' φ 1 n hφ.1 hφ.2
  simp only [mem_singleton_iff]
  omega

include hα hβ hαβ hz in
/-- **A cycle of torsion generators of one degree has vanishing sums at each level.** -/
theorem sum_count_eq_zero [Finite ↥(torus (range ∘ α) ∩ torus (range ∘ β))]
    {M : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → ℤ}
    (hM : IsTorsionDegree (range ∘ α) (range ∘ β) z M)
    {θ : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : ∀ p ∈ θ.support, IsTorsionGenerator (range ∘ α) (range ∘ β) z p.1)
    (hcyc : nonPositiveDifferential (range ∘ α) (range ∘ β) z J θ = 0)
    (q' : ↥(torus (range ∘ α) ∩ torus (range ∘ β))) (l : ℤ) (hl : l ≤ 0) :
    θ.sum (fun p r => r * DiscLevels.count α β z J p.1 q' ((p.2 : ℤ) - l)) = 0 := by
  classical
  let c : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → ↥(torus (range ∘ α) ∩ torus (range ∘ β)) →
      ℤ → ZMod 2 := fun q q' n =>
    if IsTorsionGenerator (range ∘ α) (range ∘ β) z q then DiscLevels.count α β z J q q' n else 0
  have hfin : FlavourLevels.IsSummable c (Iic 0) := by
    refine FlavourLevels.isSummable_of_finite (fun q q' => ?_) _
    by_cases hq : IsTorsionGenerator (range ∘ α) (range ∘ β) z q
    · simpa only [c, if_pos hq] using finite_count_ne_zero hα hβ hαβ hz hM hq q'
    · simp [c, if_neg hq]
  have heq : levelMap c (Iic 0) θ = 0 := by
    rw [← hcyc]
    simp only [levelMap, nonPositiveDifferential, levelDifferential,
      Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun p hp => ?_
    simp only [c, if_pos (hθ p hp)]
  have h := congrArg (fun v => v (q', (⟨l, hl⟩ : ↥(Iic (0 : ℤ))))) heq
  simp only [FlavourLevels.levelMap_apply hfin, Finsupp.coe_zero, Pi.zero_apply] at h
  refine Eq.trans (Finsupp.sum_congr fun p hp => ?_) h
  simp only [c, if_pos (hθ p hp)]

end FloerTheory.TriangleEdges

end

import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame

/-!
# The hat complexes of the winding diagrams

For a generic path the hat differential of an admissible diagram has square zero and the homology
of the hat rank of the manifold, so a manifold of odd rank has diagrams with an odd number of
generators.  For a winding frame whose knot diagram has an odd number of generators the map to
the circle has a cut potential, so the hat differential of every winding diagram with many turns
keeps a label with odd classes.  When the winding diagram is a diagram of the surgery of slope
`a + b + 1`, its rank is that of the surgery: these are the inputs of the count of classes.
-/

open Set Function Module HeegaardFloer

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

open FloerAnalysis.Isotopy (IsBand)

namespace WindingFrame

open _root_.FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

/-- The cores cross the lower circles at finitely many angles. -/
theorem finite_core_lower (j : Fin d) : {u | ∃ i, F.core j u ∈ range (F.lower i)}.Finite := by
  refine (finite_iUnion fun i => (FloerAnalysis.finite_crossings F.isCurveFamily_lower
    F.isCurveFamily_core F.crosses_lower_core i j).image Prod.snd).subset ?_
  rintro u ⟨i, t, ht⟩
  exact mem_iUnion.2 ⟨i, (t, u), ht, rfl⟩

/-- The winding curves cross the lower circles at finitely many angles. -/
theorem finite_winding_lower (a b : ℕ) (j : Fin d) :
    {u | ∃ i, F.winding a b j u ∈ range (F.lower i)}.Finite := by
  refine (finite_iUnion fun i => (FloerAnalysis.finite_crossings F.isCurveFamily_lower
    (F.isCurveFamily_winding a b) (F.crosses_lower_winding a b) i j).image Prod.snd).subset ?_
  rintro u ⟨i, t, ht⟩
  exact mem_iUnion.2 ⟨i, (t, u), ht, rfl⟩

/-- The longitude and the translates cross the lower circles at finitely many angles. -/
theorem finite_longFamily_lower (j : Fin d) :
    {u | ∃ i, F.longFamily j u ∈ range (F.lower i)}.Finite := by
  refine (F.finite_winding_lower 0 0 j).subset ?_
  rintro u ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [longFamily, update_self] at hi
    by_cases hu : ∀ θ : ℝ, |θ| < 1 / 2 → u ≠ Circle.exp θ
    · rwa [winding_self,
        F.isRadius.windingCurve_eq (F.isBand _) 0 0 isMiddle (by norm_num) hu]
    · push Not at hu
      obtain ⟨θ, hθ, rfl⟩ := hu
      rw [F.isRadius.apply_exp θ (hθ.trans (by norm_num))] at hi
      exact absurd (mem_iUnion.2 ⟨i, hi⟩) (F.notMem_lower (hθ.trans (by norm_num)))
  · rw [winding, windingFamily, update_of_ne hj]
    exact hi

end WindingFrame

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end

/-
The point measure of a periodic domain as a mean of two pushes.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TranslateTorsion
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.IND.Quarters

/-!
# Pushes of a generator in a periodic domain

A periodic domain is up to a constant the domain of a class of discs from a generator to itself.  So
its point measure there is the mean of its values at two small opposite pushes of the generator
that are transverse to all circles.

## Main results

* `FurtherNotions.KnotFloer.eventually_sum_push_periodic`: the mean of the pushes.
-/

open scoped Topology Real Manifold ContDiff ComplexConjugate
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Index
  FloerAnalysis.TransverseField Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a c : Fin d → Circle → S}

/-- **The mean of the pushes.** -/
theorem eventually_sum_push_periodic (hS : Surface.IsOfType S d 0 0) (hd : 0 < d)
    (ha : IsCurveFamily a) (hc : IsCurveFamily c) (hac : Crosses a c) {p : Fin d → S}
    (hp : SymmetricProductSpace.mk p ∈ torus (range ∘ a) ∩ torus (range ∘ c)) {O : Set S}
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet a) (circleSet c) O P) {V : S → ℂ}
    (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVc : ∀ k t, (conj (velocity (c k) t) * V (c k t)).im ≠ 0) {Φ : ℝ → S → S}
    (hΦ : IsPush Φ V) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∑ k, ((P (Φ e (p k)) : ℚ) + P (Φ (-e) (p k))) =
      2 * pointMeasure (range ∘ a) (range ∘ c) P (SymmetricProductSpace.mk p) := by
  have hreg := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjc⟩ := DomainBoundary.exists_boundary ha hc hac hreg
    (DomainBoundary.hasCorners_of_isPeriodicDomain ha hc hac hP _) hp hp
  obtain ⟨φ, n, hφ⟩ := FloerTheory.AbsoluteGrading.exists_class_of_jumps hS (by omega) ha hc hac hs ht
    hs' ht' (fun q hq => DomainBoundary.eventually_eq_of_regions
      (DomainBoundary.isClosed_curves ha) (DomainBoundary.isClosed_curves hc) hreg hq)
    (fun k θ h => hja k θ fun hh => (mem_iUnion.1 hh).elim h)
    fun k θ h => hjc k θ fun hh => (mem_iUnion.1 hh).elim h
  let C : Cells.CurvePair S d :=
    ⟨fun i => if i then c else a, fun i => by cases i <;> assumption, hac⟩
  have hcross : ∀ q ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk p),
      IsCrossing (range ∘ a) (range ∘ c) q := fun q hq => (Cells.CurvePair.isCrossing_iff C).2
    (Cells.CurvePair.mem_crossings_of_mem_points (P := C) hp hq)
  filter_upwards [eventually_sum_push_average ha hc hac hp hp hφ hVa hVc hΦ rfl rfl] with e he
  rw [pointMeasure_add_const P n hcross] at he
  simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_self, zero_div, add_zero] at he ⊢
  linarith

end FurtherNotions.KnotFloer

end

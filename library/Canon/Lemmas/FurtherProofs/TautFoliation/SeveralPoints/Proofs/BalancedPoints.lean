/-
Points balanced between the pieces of the two families filter the hat complex.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.PeriodicIndex

/-!
# Balanced points

On a diagram of a manifold all whose maps to the circle have logarithms a periodic domain that
vanishes at the basepoints is, up to a factor, the difference of two functions, one constant on the
pieces off the lower circles and one on those off the upper circles, which agree at the basepoints.
So its values at points that are balanced, as many in the piece of each basepoint for the one
family as for the other, add up to zero.

## Main results

* `FurtherProofs.TautFoliation.vanishesOnPeriodic_of_card_eq`: balanced points.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}

open Classical in
/-- **Balanced points filter the hat complex.** -/
theorem vanishesOnPeriodic_of_card_eq (hD : D.IsDiagramOf o)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) {z : Finset D.Surface}
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower ∪ circleSet D.upper)
    (h : ∀ m, (z.filter (· ∈ connectedComponentIn (circleSet D.lower)ᶜ (D.w m))).card =
      (z.filter (· ∈ connectedComponentIn (circleSet D.upper)ᶜ (D.w m))).card) :
    D.VanishesOnPeriodic z := fun φ hφ => by
  obtain ⟨r, a, c, hr, ha, hc, hac⟩ := exists_surface_potentials hD hM hφ
  have hw : ∀ m, a (D.w m) = c (D.w m) := fun m => by
    have := hac _ (D.w_notMem m)
    rw [hφ.2.1 _ (mem_range_self m), Int.cast_zero, mul_zero] at this
    exact sub_eq_zero.1 this.symm
  have key : ∀ {γ : Fin D.d → Circle → D.Surface} (_ : INV.IsPointedFamily D.w γ)
      {b : D.Surface → ℝ}, (∀ T : Set D.Surface, IsPreconnected T → T ⊆ (circleSet γ)ᶜ →
        ∀ p ∈ T, ∀ q ∈ T, b p = b q) → (∀ p ∈ z, p ∉ circleSet γ) →
      ∑ p ∈ z, b p = ∑ m, b (D.w m) *
        (z.filter (· ∈ connectedComponentIn (circleSet γ)ᶜ (D.w m))).card := fun hγ b hb hzγ => by
    rw [Finset.sum_congr rfl fun p hp => eq_sum_indicator hγ hb (hzγ p hp), Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, Finset.card_filter]
    push_cast
    exact congrArg _ (Finset.sum_congr rfl fun p _ => by
      rw [indicator_apply]; split_ifs <;> simp_all [circleSet])
  have e : r * ((∑ p ∈ z, φ p : ℤ) : ℝ) = 0 := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_congr rfl fun p hp => hac p (hz p hp), Finset.sum_sub_distrib,
      key (INV.isPointedFamily_lower D) ha fun p hp h => hz p hp (Or.inl h),
      key (INV.isPointedFamily_upper D) hc fun p hp h => hz p hp (Or.inr h), sub_eq_zero]
    exact Finset.sum_congr rfl fun m _ => by rw [hw, h]
  exact_mod_cast (mul_eq_zero.1 e).resolve_left hr

end FurtherProofs.TautFoliation

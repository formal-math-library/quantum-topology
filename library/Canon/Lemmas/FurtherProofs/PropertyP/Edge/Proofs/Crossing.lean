/-
Fields that cross the edge of a side where a sign tells.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge.Basic
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Fields across the edge of a side

A field crosses the edge of the side `0 ≤ h` along the sign `s` when it leaves where `s` is
positive, enters where `s` is negative and touches the side from outside where `s` vanishes, all
to first order.  This depends only on the side and on the signs of `s` on its edge.

## Main definitions and results

* `FurtherProofs.PropertyP.CrossesEdge`
* `FurtherProofs.PropertyP.CrossesEdge.congr_sign`
-/

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The field leaves the side `0 ≤ h` where `s` is positive on its edge, enters where `s` is
negative and touches it from outside where `s` vanishes. -/
structure CrossesEdge (X : N → EuclideanSpace ℝ (Fin 3)) (h s : N → ℝ) : Prop where
  rate_height : ∃ c : N → ℝ, Continuous c ∧
    ∀ x, h x = 0 → 0 < c x ∧ rateAlong X h x = -(c x * s x)
  rate_sign : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong X s x

/-- Crossing the edge depends only on the signs on the edge. -/
theorem CrossesEdge.congr_sign [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {X : N → EuclideanSpace ℝ (Fin 3)} {h s s' : N → ℝ} (H : CrossesEdge X h s)
    (hh : Chartwise.IsCompactSide h)
    (hsign : ∀ x, h x = 0 → (0 < s x ↔ 0 < s' x) ∧ (s x = 0 ↔ s' x = 0))
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
    (ht : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (ht' : ∀ x, h x = 0 → s' x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s' y)) x)) :
    CrossesEdge X h s' := by
  obtain ⟨v, hvpos, hveq, hvd⟩ := exists_edge_ratio hh hs hs' hsign ht ht'
  obtain ⟨c, hc, hedge⟩ := H.rate_height
  obtain ⟨c', hc'⟩ := ContinuousMap.exists_restrict_eq
    (isClosed_eq hh.contMDiff.continuous continuous_const : IsClosed {x | h x = 0})
    (⟨fun z => c z.1 * v z, (hc.comp continuous_subtype_val).mul v.continuous⟩ :
      C({x | h x = 0}, ℝ))
  refine ⟨⟨c', c'.continuous, fun y hy => ?_⟩, fun y hy hy' => ?_⟩
  · have hval : c' y = c y * v ⟨y, hy⟩ := DFunLike.congr_fun hc' ⟨y, hy⟩
    rw [hval]
    refine ⟨mul_pos (hedge y hy).1 (hvpos _), (hedge y hy).2.trans ?_⟩
    rw [show s y = v ⟨y, hy⟩ * s' y from hveq ⟨y, hy⟩]
    ring
  · have hs0 : s y = 0 := (hsign y hy).2.2 hy'
    have hw : mvfderiv (𝓡 3) h y (X y) = 0 := by
      refine (hedge y hy).2.trans ?_
      rw [hs0, mul_zero, neg_zero]
    have hpos : (0 : ℝ) < mvfderiv (𝓡 3) s y (X y) := H.rate_sign y hy hs0
    rw [hvd ⟨y, hy⟩ hs0 (X y) hw] at hpos
    exact pos_of_mul_pos_right hpos (hvpos _).le

end FurtherProofs.PropertyP

end

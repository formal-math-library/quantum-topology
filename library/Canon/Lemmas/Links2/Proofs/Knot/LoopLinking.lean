import Canon.Knot.PairLinkingNumber
import Canon.Lemmas.Knot.CrossingTwist.Linking
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Skein.Homotopy.Dense

/-!
# The linking number of a knot with a loop

The linking number of a knot of `ℝ³` with a loop off the knot (`Knot.CrossingTwist.knotLinking`) is
defined for every continuous loop, the official linking number `Knot.lk` by the integral of Gauss,
for smooth closed curves.

## Main results

* `knotLinking_eq_lk`: for a continuously differentiable loop the two agree.
* `knotLinking_eq_lk_of_homotopy`, `exists_homotopy_knotLinking_eq_lk`: every loop off the knot can
  be deformed off the knot to a smooth closed curve, and its linking number is that of each such
  curve.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Links.LoopLinking

variable (y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
  (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range (y 0))

/-- For a loop that runs along a continuously differentiable closed curve, the linking number of a
knot with the loop is the official linking number of the knot with the curve. -/
theorem knotLinking_eq_lk {β : ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : ContDiff ℝ 1 β)
    (h : ∀ t, ℓ (Circle.exp t) = β t) :
    Knot.CrossingTwist.knotLinking y ℓ hℓ = Knot.lk (y 0) β := by
  rw [Knot.lk, Knot.integral_det_eq_linkingIntegral, Knot.CrossingTwist.knotLinking,
    ← Knot.curveLinkingNumber_eq_linkingWith _ _ hβ ℓ hℓ h, Knot.curveLinkingNumber]

/-- If a loop can be deformed off a knot to a continuously differentiable closed curve, the linking
number of the knot with the loop is the official linking number of the knot with the curve. -/
theorem knotLinking_eq_lk_of_homotopy {β : ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : ContDiff ℝ 1 β)
    (H : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3))) (hH : ∀ p, H p ∉ range (y 0))
    (h₀ : ∀ z, H (0, z) = ℓ z) (h₁ : ∀ t, H (1, Circle.exp t) = β t) :
    Knot.CrossingTwist.knotLinking y ℓ hℓ = Knot.lk (y 0) β := by
  rw [← knotLinking_eq_lk y ⟨fun z => H (1, z), by fun_prop⟩ (fun z => hH _) hβ h₁]
  exact Knot.linkingWith_eq_of_homotopy _ _ hℓ _ H hH h₀ fun _ => rfl

/-- Every loop off a knot can be deformed off the knot to a smooth closed curve; the linking number
of the knot with the loop is its official linking number with this curve. -/
theorem exists_homotopy_knotLinking_eq_lk :
    ∃ (β : ℝ → EuclideanSpace ℝ (Fin 3)) (H : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3))),
      ContDiff ℝ ∞ β ∧ (∀ p, H p ∉ range (y 0)) ∧ (∀ z, H (0, z) = ℓ z) ∧
      (∀ t, H (1, Circle.exp t) = β t) ∧
      Knot.CrossingTwist.knotLinking y ℓ hℓ = Knot.lk (y 0) β := by
  have hdisj : Disjoint (range ℓ) (range (y 0)) :=
    disjoint_left.2 fun _ ⟨z, hz⟩ h => hℓ z (hz ▸ h)
  obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings (isCompact_range ℓ.continuous)
    (y.isCompact_range_component 0).isClosed
  obtain ⟨k, κ, hk, hκ, hκN, -⟩ := Skein.Homotopy.exists_knot_mem_of_isOpen (I := 𝓡 3)
    (by simp) ℓ (fun z => BoundarylessManifold.isInteriorPoint) Metric.isOpen_ball
    (Metric.mem_ball_self (x := ℓ) hδ) (n := 0) (fun j => j.elim0) fun j => j.elim0
  have hβ : ContDiff ℝ ∞ fun t => k (t / (2 * Real.pi)) :=
    (hk.1 0).contDiff.comp (contDiff_id.div_const _)
  let H : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => AffineMap.lineMap (ℓ p.2) (κ p.2) (p.1 : ℝ), by
      simp only [AffineMap.lineMap_apply_module]; fun_prop⟩
  have hH : ∀ p, H p ∉ range (y 0) := fun p hp => by
    refine disjoint_left.1 hd ?_ (Metric.self_subset_thickening hδ _ hp)
    refine Metric.ball_subset_thickening (mem_range_self p.2) δ ?_
    exact (convex_ball _ _).lineMap_mem (Metric.mem_ball_self hδ)
      ((ContinuousMap.dist_apply_le_dist p.2).trans_lt hκN) p.1.2
  have h₀ : ∀ z, H (0, z) = ℓ z := fun z => by simp [H]
  have h₁ : ∀ t, H (1, Circle.exp t) = k (t / (2 * Real.pi)) := fun t => by
    rw [← hκ, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    simp [H]
  exact ⟨_, H, hβ, hH, h₀, h₁,
    knotLinking_eq_lk_of_homotopy y ℓ hℓ (hβ.of_le (by simp)) H hH h₀ h₁⟩

end Published2.Links.LoopLinking

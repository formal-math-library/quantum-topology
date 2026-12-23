/-
Lemmas only: the jumps between two polygons with the same vertices are a relation of circles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.TurnDomain

/-!
# The relation of the turns of two polygons

Two maps of a polygon to a symmetric product with the same vertices turn differently round the
circles of their edges, and these differences are the jumps of the difference of their domains.
Along the circles taken that often no map to the circle turns in total.

## Main results

* `FurtherProofs.FloerNaturality.exists_turn_relation`: the differences of the turns.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Bubble
open scoped Real

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **The relation of the turns.**  Off the other curves the difference of the domains of two
polygons with the same vertices has one jump along each circle of an edge, and the circles taken as
often as these jumps turn no map to the circle. -/
theorem exists_turn_relation {m : ℕ} (hm : 2 ≤ m) {t : ℕ → ℝ} (hmono : ∀ i < m, t i ≤ t (i + 1))
    (hend : t m = t 0 + 2 * π) {c : ℕ → Fin d → Circle → S} (hc : ∀ i, IsCurveFamily (c i))
    {p : ℕ → SymmetricProductSpace S d} {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : Polygon.IsPolygonMap SymmetricProductSpace.mk m t c p u)
    (hu₀ : Polygon.IsPolygonMap SymmetricProductSpace.mk m t c p u₀) {f f₀ : S → ℤ}
    (hf : ∀ q, (∀ i < m, ∀ k, q ∉ range (c i k)) → HasWindingAt q u (f q))
    (hf₀ : ∀ q, (∀ i < m, ∀ k, q ∉ range (c i k)) → HasWindingAt q u₀ (f₀ q)) :
    ∃ n : ℕ → Fin d → ℤ, (∀ i < m, ∀ k θ,
      (∀ i' < m, i' ≠ i → ∀ j, c i k (Circle.exp θ) ∉ range (c i' j)) →
        HasJump (f - f₀) (c i k) θ (n i k)) ∧
      ∀ U : C(S, Circle), ∑ i ∈ Finset.range m, ∑ k,
        n i k * Circle.degree (U.comp ⟨c i k, (hc i).continuous k⟩) = 0 := by
  choose! v hv using fun i hi => exists_isBoundaryLift (hc i) (hu.2 i hi)
  choose! w hw using fun i hi => exists_isBoundaryLift (hc i) (hu₀.2 i hi)
  have hends : ∀ i < m, ∀ j ≤ m, t j ∈ Icc (t i) (t (i + 1)) → ∀ k, ∃ a : ℤ,
      v i k (t j) = w i k (t j) + a * (2 * π) := fun i hi j hj hjI k =>
    Circle.exp_eq_exp.1 (congrFun ((isClosedEmbedding_mk_curves (hc i)).injective
      ((((hv i hi).2 _ hjI).trans (hu.1 j hj)).trans
        (((hw i hi).2 _ hjI).trans (hu₀.1 j hj)).symm)) k)
  choose! a ha using fun i (hi : i < m) => hends i hi i hi.le (left_mem_Icc.2 (hmono i hi))
  choose! b hb using fun i (hi : i < m) => hends i hi (i + 1) hi (right_mem_Icc.2 (hmono i hi))
  refine ⟨fun i k => b i k - a i k, fun i hi k θ hθ => ?_, fun U => ?_⟩
  · have h := (hasJump_polygon hm hmono hend (fun i _ => hc i) hv hf hi k θ hθ).sub
      (hasJump_polygon hm hmono hend (fun i _ => hc i) hw hf₀ hi k θ hθ)
    have e := DomainDetermines.crossCount_add_int_mul θ
    have h₁ := crossCount_add θ (w i k (t i)) (v i k (t i)) (v i k (t (i + 1)))
    have h₂ := crossCount_add θ (w i k (t i)) (w i k (t (i + 1))) (v i k (t (i + 1)))
    convert h using 1
    rw [ha i hi k, e] at h₁
    rw [hb i hi k, e] at h₂
    rw [ha i hi k, hb i hi k]
    rw [hb i hi k] at h₁
    dsimp only
    omega
  · choose H hH using fun i k => Circle.exists_lift (U.comp ⟨c i k, (hc i).continuous k⟩)
    have hsum : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
        {v : ℕ → Fin d → ℝ → ℝ}, (∀ i < m, IsBoundaryLift (c i) u (t i) (t (i + 1)) (v i)) →
        ∑ i ∈ Finset.range m, ∑ k, (H i k (v i k (t (i + 1))) - H i k (v i k (t i))) = 0 := by
      intro u v hv
      obtain ⟨Θ, hΘ⟩ := exists_angle_closedBall ((ClassExistence.productMap (d := d) U).comp u)
      let pt : ℝ → closedBall (0 : ℂ) 1 := fun s => ⟨Complex.exp (s * Complex.I),
        mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le⟩
      have hpt : pt (t m) = pt (t 0) := by
        refine Subtype.ext ?_
        show Complex.exp _ = Complex.exp _
        rw [hend, exp_add_two_pi_mul_I]
      rw [Finset.sum_congr rfl fun i hi => (turn_eq_sum (hmono i (Finset.mem_range.1 hi))
        (hv i (Finset.mem_range.1 hi)) (fun k θ => hH i k θ) hΘ (z₀ := pt (t i))
        (z₁ := pt (t (i + 1))) rfl rfl).symm, Finset.sum_range_sub fun i => Θ (pt (t i)), hpt,
        sub_self]
    have key := (sub_eq_zero.2 ((hsum hv).trans (hsum hw).symm))
    rw [← Finset.sum_sub_distrib] at key
    have hone : ∀ i ∈ Finset.range m, ∑ k, (H i k (v i k (t (i + 1))) - H i k (v i k (t i))) -
        ∑ k, (H i k (w i k (t (i + 1))) - H i k (w i k (t i))) =
        ((∑ k, (b i k - a i k) * Circle.degree (U.comp ⟨c i k, (hc i).continuous k⟩) : ℤ) : ℝ) *
          (2 * π) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha i hi k, hb i hi k, Circle.lift_add_int_mul (H i k).continuous (hH i k),
        Circle.lift_add_int_mul (H i k).continuous (hH i k)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hone, ← Finset.sum_mul, ← Int.cast_sum, mul_eq_zero,
      or_iff_left Real.two_pi_pos.ne', Int.cast_eq_zero] at key
    exact key

end FurtherProofs.FloerNaturality

end

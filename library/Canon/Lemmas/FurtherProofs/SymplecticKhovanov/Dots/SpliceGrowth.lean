/-
The growth of a value along a curve of maps that breaks into two pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.ValueGrowth
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction

/-!
# The growth of a value along a breaking curve

A half line of maps breaks into two pieces, one of which moves off while the other stays.  Where the
value of a form at a point grows with positive speed as the moving piece is moved in time, the value
at the point that follows it changes along short intervals of the half line on which the maps, moved
to the middle, stay near one splice.

## Main results

* `SeidelSmith.eventually_exists_increase_fst`: the value grows if the first piece moves.
* `SeidelSmith.eventually_exists_decrease_snd`: the value falls if the second piece moves.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer
open FloerAnalysis
open FloerAnalysis.GLUB (stripCurve splice IsSplicedAt)
open FarFloer.Signs (coordinate exists_forall_value_lt)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y z : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
  {u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z u}}
  {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {v T₀ ε : ℝ} {γ : ℝ → C(closedBall (0 : ℂ) 1, X)}

/-- **The first piece moves.** -/
theorem eventually_exists_increase_fst (h : TR.IsDiscChart Tα Tβ x y Φ Ψ₁ V W ρ R)
    (hp₀ : p₀ ∈ HeegaardFloer.strip) (hW : (p₀, stripForm u₁.1 p₀) ∈ W) (hv : 0 < v)
    (hder : HasDerivAt (fun h => coordinate Ψ₁ p₀ ℓ h u₁.1) v 0)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε
      (-(T₀ + l)) 0 (stripCurve id (γ l))) (l₀ : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ l₁ > l₀, ∃ l₂ > l₁,
      (∀ l ∈ Icc l₁ l₂, ∀ s t, dist (stripCurve id (translate (-T) (γ l)) s t)
        (splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε) ∧
      coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (p₀.1, p₀.2 - T) ℓ (-T) (γ l₁) <
        coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (p₀.1, p₀.2 - T) ℓ (-T) (γ l₂) := by
  obtain ⟨η, hη, G, hclose⟩ := GLUB.exists_dist_splice_le
    (GLUB.hasLimits_stripCurve continuous_id u₁.2) (GLUB.hasLimits_stripCurve continuous_id u₂.2)
    (GLUB.continuous_stripCurve continuous_id _) (GLUB.continuous_stripCurve continuous_id _)
    (half_pos hε)
  obtain ⟨s, ⟨hs0, hsη⟩, ε', hε', hgrow⟩ :=
    exists_forall_value_lt h hp₀ hW hv hder (k := 1) (.inl rfl) hη
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hsp (min (ε / 2) (ε' / 2)) (by positivity))
  filter_upwards [eventually_gt_atTop G, eventually_gt_atTop 0, eventually_gt_atTop p₀.2,
    eventually_gt_atTop (p₀.2 + s), eventually_gt_atTop ((L + T₀) / 2),
    eventually_gt_atTop ((l₀ + T₀) / 2)] with T hTG hT0 hTp hTs hTL hTl
  have hnear : ∀ u ∈ Icc (2 * T - T₀) (2 * T - T₀ + s), ∀ x t,
      dist (stripCurve id (translate (-T) (γ u)) x t) (splice (stripCurve id u₁.1)
        (stripCurve id u₂.1) (-T - (u - (2 * T - T₀))) T x t) ≤ min (ε / 2) (ε' / 2) :=
    fun u hu x t => by
      have := ((hL u (by linarith [hu.1])).shift (-T)).2 x t
      rw [show -(T₀ + u) - -T = -T - (u - (2 * T - T₀)) by ring, zero_sub, neg_neg] at this
      simpa [stripCurve, GLUB.translate_stripPointIn] using this
  have hval : ∀ u ∈ Icc (2 * T - T₀) (2 * T - T₀ + s),
      coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (p₀.1, p₀.2 - T) ℓ (-T) (γ u) =
        ℓ (Ψ₁ (p₀, stripForm (translate (-T) (γ u)) (p₀.1, p₀.2 - T))) ∧
      dist (stripForm (translate (-T) (γ u)) (p₀.1, p₀.2 - T))
        (stripForm u₁.1 (p₀.1, p₀.2 + (u - (2 * T - T₀)))) < ε' := fun u hu => by
    refine ⟨by simp [coordinate, GLUB.glueTime, hTp.le], ?_⟩
    have := hnear u hu ⟨p₀.1, hp₀.1⟩ (p₀.2 - T)
    simp only [splice, stripCurve, id_eq, GLUB.apply_stripPointIn] at this
    rw [if_pos (by linarith [hu.2]), show p₀.2 - T - (-T - (u - (2 * T - T₀))) =
      p₀.2 + (u - (2 * T - T₀)) by ring] at this
    exact this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε'))
  refine ⟨2 * T - T₀, by linarith, 2 * T - T₀ + s, by linarith, fun u hu x t => ?_, ?_⟩
  · refine (dist_triangle _ _ _).trans ((add_le_add ((hnear u hu x t).trans (min_le_left _ _))
      ((dist_comm _ _).trans_le (hclose (-T) T _ T (by linarith) ?_ (by simpa using hη.le)
        x t))).trans (by linarith))
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  obtain ⟨e₀, d₀⟩ := hval _ (left_mem_Icc.2 (by linarith))
  obtain ⟨e₁, d₁⟩ := hval _ (right_mem_Icc.2 (by linarith))
  rw [e₀, e₁]
  simpa using hgrow _ _ (by simpa using d₀) (by simpa using d₁)

/-- **The second piece moves.** -/
theorem eventually_exists_decrease_snd (h : TR.IsDiscChart Tα Tβ y z Φ Ψ₂ V W ρ R)
    (hp₀ : p₀ ∈ HeegaardFloer.strip) (hW : (p₀, stripForm u₂.1 p₀) ∈ W) (hv : 0 < v)
    (hder : HasDerivAt (fun h => coordinate Ψ₂ p₀ ℓ h u₂.1) v 0)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε
      0 (T₀ + l) (stripCurve id (γ l))) (l₀ : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ l₁ > l₀, ∃ l₂ > l₁,
      (∀ l ∈ Icc l₁ l₂, ∀ s t, dist (stripCurve id (translate T (γ l)) s t)
        (splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε) ∧
      coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (p₀.1, p₀.2 + T) ℓ T (γ l₂) <
        coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (p₀.1, p₀.2 + T) ℓ T (γ l₁) := by
  obtain ⟨η, hη, G, hclose⟩ := GLUB.exists_dist_splice_le
    (GLUB.hasLimits_stripCurve continuous_id u₁.2) (GLUB.hasLimits_stripCurve continuous_id u₂.2)
    (GLUB.continuous_stripCurve continuous_id _) (GLUB.continuous_stripCurve continuous_id _)
    (half_pos hε)
  obtain ⟨s, ⟨hs0, hsη⟩, ε', hε', hgrow⟩ :=
    exists_forall_value_lt h hp₀ hW hv hder (k := -1) (.inr rfl) hη
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hsp (min (ε / 2) (ε' / 2)) (by positivity))
  filter_upwards [eventually_gt_atTop G, eventually_gt_atTop 0, eventually_gt_atTop (-p₀.2),
    eventually_gt_atTop (-p₀.2 + s), eventually_gt_atTop ((L + T₀) / 2),
    eventually_gt_atTop ((l₀ + T₀) / 2)] with T hTG hT0 hTp hTs hTL hTl
  have hnear : ∀ u ∈ Icc (2 * T - T₀) (2 * T - T₀ + s), ∀ x t,
      dist (stripCurve id (translate T (γ u)) x t) (splice (stripCurve id u₁.1)
        (stripCurve id u₂.1) (-T) (T + (u - (2 * T - T₀))) x t) ≤ min (ε / 2) (ε' / 2) :=
    fun u hu x t => by
      have := ((hL u (by linarith [hu.1])).shift T).2 x t
      rw [show T₀ + u - T = T + (u - (2 * T - T₀)) by ring, zero_sub] at this
      simpa [stripCurve, GLUB.translate_stripPointIn] using this
  have hval : ∀ u ∈ Icc (2 * T - T₀) (2 * T - T₀ + s),
      coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (p₀.1, p₀.2 + T) ℓ T (γ u) =
        ℓ (Ψ₂ (p₀, stripForm (translate T (γ u)) (p₀.1, p₀.2 + T))) ∧
      dist (stripForm (translate T (γ u)) (p₀.1, p₀.2 + T))
        (stripForm u₂.1 (p₀.1, p₀.2 + -1 * (u - (2 * T - T₀)))) < ε' := fun u hu => by
    refine ⟨by simp [coordinate, GLUB.glueTime, show ¬ p₀.2 + T ≤ 0 by linarith], ?_⟩
    have := hnear u hu ⟨p₀.1, hp₀.1⟩ (p₀.2 + T)
    simp only [splice, stripCurve, id_eq, GLUB.apply_stripPointIn] at this
    rw [if_neg (by linarith [hu.1, hu.2]), show p₀.2 + T - (T + (u - (2 * T - T₀))) =
      p₀.2 + -1 * (u - (2 * T - T₀)) by ring] at this
    exact this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε'))
  refine ⟨2 * T - T₀, by linarith, 2 * T - T₀ + s, by linarith, fun u hu x t => ?_, ?_⟩
  · refine (dist_triangle _ _ _).trans ((add_le_add ((hnear u hu x t).trans (min_le_left _ _))
      ((dist_comm _ _).trans_le (hclose (-T) T (-T) _ (by linarith) (by simpa using hη.le) ?_
        x t))).trans (by linarith))
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  obtain ⟨e₀, d₀⟩ := hval _ (left_mem_Icc.2 (by linarith))
  obtain ⟨e₁, d₁⟩ := hval _ (right_mem_Icc.2 (by linarith))
  rw [e₀, e₁]
  simpa using hgrow _ _ (by simpa using d₀) (by simpa using d₁)

end SeidelSmith

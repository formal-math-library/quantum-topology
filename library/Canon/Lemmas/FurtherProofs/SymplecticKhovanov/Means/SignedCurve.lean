/-
The curve of a disc with the time of the strip counted forward or backward.
-/
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluing
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SplicedDiscs

/-!
# Curves with the time counted in one of the two directions

A disc that is close to two consecutive discs is, with the time reversed, close to the second one
followed by the first.  So the ends where a disc moves off to early times are treated like those
where it moves off to late times.

## Main definition and results

* `SeidelSmith.signedCurve`: the curve with the time multiplied by one or minus one.
* `SeidelSmith.isSplicedAt_signedCurve_neg_one`, `SeidelSmith.isNearVertex_signedCurve_neg_one`: the
  reversed curves near two discs.
-/

open Set Metric
open FloerAnalysis FloerAnalysis.GLUB

noncomputable section

namespace SeidelSmith

section Splice

variable {S X : Type*} [MetricSpace X] {w f₁ f₂ : S → ℝ → X} {a b δ : ℝ}

/-- Continuous maps that are close to a splice are close to both pieces where they meet. -/
theorem forall_dist_splice_le_iff (hw : ∀ s, Continuous (w s)) (h₂ : ∀ s, Continuous (f₂ s)) :
    (∀ s t, dist (w s t) (splice f₁ f₂ a b s t) ≤ δ) ↔
      (∀ s, ∀ t ≤ (a + b) / 2, dist (w s t) (f₁ s (t - a)) ≤ δ) ∧
        ∀ s, ∀ t ≥ (a + b) / 2, dist (w s t) (f₂ s (t - b)) ≤ δ := by
  refine ⟨fun h => ⟨fun s t ht => ?_, fun s => ?_⟩, fun h s t => ?_⟩
  · simpa only [splice, if_pos ht] using h s t
  · have hc : IsClosed {t | dist (w s t) (f₂ s (t - b)) ≤ δ} :=
      isClosed_le ((hw s).dist ((h₂ s).comp (continuous_sub_right b))) continuous_const
    have h1 : Ioi ((a + b) / 2) ⊆ {t | dist (w s t) (f₂ s (t - b)) ≤ δ} := fun t ht => by
      simpa only [splice, if_neg (not_le.2 (mem_Ioi.1 ht)), mem_ofPred_eq] using h s t
    rw [← hc.closure_subset_iff, closure_Ioi] at h1
    exact fun t ht => h1 ht
  · rw [splice]
    split_ifs with ht
    · exact h.1 s t ht
    · exact h.2 s t (not_le.1 ht).le

/-- The distance to a splice with the time reversed. -/
theorem forall_dist_splice_neg_le_iff (hw : ∀ s, Continuous (w s)) (h₁ : ∀ s, Continuous (f₁ s))
    (h₂ : ∀ s, Continuous (f₂ s)) :
    (∀ s t, dist (w s (-t)) (splice (fun s t => f₂ s (-t)) (fun s t => f₁ s (-t)) (-b) (-a) s t) ≤
      δ) ↔ ∀ s t, dist (w s t) (splice f₁ f₂ a b s t) ≤ δ := by
  have h := forall_dist_splice_le_iff (w := fun s t => w s (-t)) (f₁ := fun s t => f₂ s (-t))
    (f₂ := fun s t => f₁ s (-t)) (a := -b) (b := -a) (δ := δ) (fun s => (hw s).comp continuous_neg)
    fun s => (h₁ s).comp continuous_neg
  rw [h, forall_dist_splice_le_iff hw h₂, and_comm]
  have hneg (t c : ℝ) : -(-t - -c) = t - c ∧ -(t - -c) = -t - c := ⟨by ring, by ring⟩
  refine and_congr (forall_congr' fun s => ?_) (forall_congr' fun s => ?_)
  all_goals
    refine ⟨fun h t ht => ?_, fun h t ht => ?_⟩
    · simpa only [neg_neg, (hneg t _).1] using h (-t) (by linarith)
    · simpa only [(hneg t _).2] using h (-t) (by linarith)

end Splice

variable {X E : Type*} [TopologicalSpace X] {e : X → E} {σ ε T b R : ℝ}
  {u v w r : C(closedBall (0 : ℂ) 1, X)}

/-- The curve of a disc with the time of the strip multiplied by `σ`. -/
def signedCurve (e : X → E) (σ : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) : Icc (0 : ℝ) 1 → ℝ → E :=
  fun s t => e (w (stripPointIn s (σ * t)))

/-- The curve with the time counted forward. -/
theorem signedCurve_one (w : C(closedBall (0 : ℂ) 1, X)) : signedCurve e 1 w = stripCurve e w := by
  funext s t
  rw [signedCurve, one_mul, stripCurve]

/-- The curve with the time counted backward. -/
theorem signedCurve_neg_one (w : C(closedBall (0 : ℂ) 1, X)) :
    signedCurve e (-1) w = fun s t => stripCurve e w s (-t) := by
  funext s t
  rw [signedCurve, neg_one_mul, stripCurve]

variable [MetricSpace E]

/-- A disc close to another one near some time, after the translation. -/
theorem dist_stripCurve_translate_le (hσ : σ = 1 ∨ σ = -1) (h : ∀ s t, |t| ≤ R →
      dist (signedCurve e σ w s (b + t)) (signedCurve e σ r s t) ≤ ε) (s : Icc (0 : ℝ) 1) {t : ℝ}
    (ht : |t| ≤ R) : dist (stripCurve e (translate (σ * b) w) s t) (stripCurve e r s t) ≤ ε := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 := h s (σ * t) (by rcases hσ with rfl | rfl <;> simpa using ht)
  rw [signedCurve, signedCurve, mul_add, ← mul_assoc, hσ2, one_mul, add_comm] at h1
  rwa [stripCurve, stripCurve, translate_stripPointIn]

/-- The curves with the time counted in one of the directions are continuous. -/
theorem continuous_signedCurve (he : Continuous e) (σ : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) :
    Continuous fun p : Icc (0 : ℝ) 1 × ℝ => signedCurve e σ w p.1 p.2 := by
  have h : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => (p.1, σ * p.2) := by fun_prop
  have h' := continuous_stripPointIn.comp h
  exact he.comp (w.continuous.comp h')

/-- The limits with the time counted backward. -/
theorem hasLimits_signedCurve_neg_one {x y : E} (h : HasLimits (stripCurve e w) x y) :
    HasLimits (signedCurve e (-1) w) y x := by
  rw [signedCurve_neg_one]
  exact ⟨fun ε hε => (h.atTop ε hε).elim fun R h => ⟨-R, fun s t ht => h s _ (by linarith)⟩,
    fun ε hε => (h.atBot ε hε).elim fun R h => ⟨-R, fun s t ht => h s _ (by linarith)⟩⟩

/-- The discs close to two consecutive discs, with the time counted backward. -/
theorem isSplicedAt_signedCurve_neg_one (he : Continuous e) :
    IsSplicedAt (signedCurve e (-1) v) (signedCurve e (-1) u) ε 0 T (signedCurve e (-1) w) ↔
      IsSplicedAt (stripCurve e u) (stripCurve e v) ε (-T) 0 (stripCurve e w) := by
  have h := forall_dist_splice_neg_le_iff (a := -T) (b := 0) (δ := ε)
    (continuous_stripCurve_apply he w) (continuous_stripCurve_apply he u)
    (continuous_stripCurve_apply he v)
  rw [neg_zero, neg_neg] at h
  simp only [IsSplicedAt, signedCurve_neg_one, sub_zero, zero_sub, neg_neg, h]

/-- The neighbourhoods of the end where the first disc moves off. -/
theorem isNearVertex_signedCurve_neg_one (he : Continuous e) {S : Set C(closedBall (0 : ℂ) 1, X)} :
    {w : S | IsNearVertex (signedCurve e (-1) v) (signedCurve e (-1) u) ε
      (signedCurve e (-1) w.1)} = earlierDiscs e S u v ε := by
  ext w
  refine exists_congr fun b => exists_congr fun δ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have h := forall_dist_splice_neg_le_iff (a := -b) (b := 0) (δ := δ)
    (continuous_stripCurve_apply he w.1) (continuous_stripCurve_apply he u)
    (continuous_stripCurve_apply he v)
  rw [neg_zero, neg_neg] at h
  simp only [signedCurve_neg_one, h]

end SeidelSmith

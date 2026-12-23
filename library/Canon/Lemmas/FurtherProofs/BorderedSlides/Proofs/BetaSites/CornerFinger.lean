/-
Fingers to the corners of a region.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CornerWay
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.FingerEdges

/-!
# Fingers to a corner

A finger can cross an alpha edge next to a corner, inside the component of the complement of the
curves and a closed set in which the corner lies.  Then the piece of the edge between the corner and
the finger is off the set.

## Main results

* `FurtherProofs.BorderedSlides.exists_cornerChart`: the chart for such a finger.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.CurveSystem.CurveFrame

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H : CurveSystem S m k} (F : H.CurveFrame o) {Z : Set S} {z₀ : S}

/-- **A chart for a finger to a corner** off a closed set. -/
theorem exists_cornerChart (hZ : IsClosed Z) (hbase : ∀ l, H.base l ∈ Z) {i : Fin m} {u : ℝ}
    {v : Bool} (hu : u ∉ F.times false i) (huZ : F.core false i u ∉ Z)
    (hs : SideIn F Z z₀ false i u v) {d : H.Dart} (hdZ : (d.1 : S) ∉ Z) (hd : CornerIn F Z z₀ d)
    {j : Fin m} {t : ℝ} {σ v' : Bool} (hdt : F.DartAt true j t σ v' d) :
    ∃ (c : H.FingerChart o) (u₁ u₂ : ℝ), Disjoint c.chart.source Z ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), w 1 ∈ Ioo 0 1 →
        c.chart.symm w ∈ connectedComponentIn (H.complement \ Z) z₀) ∧
      (∀ x ∈ uIcc u u₁, x ∉ F.times false i) ∧ 0 < sgn σ * (u₂ - t) ∧
      (∀ x, 0 < sgn σ * (x - t) → 0 ≤ sgn σ * (u₂ - x) →
        F.OnEdge true j x v' d ∧ F.core true j x ∉ Z ∧ SideIn F Z z₀ true j x v') ∧
      c.chart.symm !₂[0, 0] = F.core false i u₁ ∧ c.chart.symm !₂[0, 1] = F.core true j u₂ ∧
      (∀ᶠ w in 𝓝[>] 0, F.band false i (u₁, sgn v * w) ∈ c.chart.source ∧
        0 < c.chart (F.band false i (u₁, sgn v * w)) 1) ∧
      ∀ᶠ w in 𝓝[>] 0, F.band true j (u₂, sgn v' * w) ∈ c.chart.source ∧
        c.chart (F.band true j (u₂, sgn v' * w)) 1 < 1 := by
  have hcore : ∀ᶠ x in 𝓝 0, F.core true j (t + x) ∉ Z := by
    refine ((F.continuous_band true j).comp ((continuous_const.add continuous_id).prodMk
      continuous_const)).continuousAt.eventually (hZ.isOpen_compl.mem_nhds ?_)
    simpa [hdt.1] using hdZ
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhdsWithin_iff.1 (hdt.eventually_onEdge.and
    ((hcore.filter_mono nhdsWithin_le_nhds).and (hd _ _ _ _ _ hdt)))
  have hσ : |sgn σ| = 1 := by cases σ <;> simp
  have key : ∀ x, 0 < sgn σ * (x - t) → sgn σ * (x - t) < r →
      F.OnEdge true j x v' d ∧ F.core true j x ∉ Z ∧ SideIn F Z z₀ true j x v' := fun x h1 h2 => by
    have := hnear (a := x - t) ⟨?_, fun h => by simp [show x - t = 0 from h] at h1⟩
    · rw [mem_ofPred_eq, add_sub_cancel] at this
      exact ⟨this.1 h1, this.2.1, this.2.2 h1⟩
    · rwa [mem_ball_zero_iff, Real.norm_eq_abs, ← one_mul |x - t|, ← hσ, ← abs_mul,
        abs_of_pos h1]
  have hr' : sgn σ * (sgn σ * (r / 3)) = r / 3 := by rw [← mul_assoc, sgn_mul_self, one_mul]
  obtain ⟨h₁, h₂, h₃⟩ := key (t + sgn σ * (r / 3)) (by rw [add_sub_cancel_left, hr']; linarith)
    (by rw [add_sub_cancel_left, hr']; linarith)
  obtain ⟨c, u₁, u₂, -, hu₂, hcZ, hstrip, hu₁, -, h⟩ := exists_fingerChart_avoiding F hZ hbase hu
    h₁.1 huZ h₂ hs h₃ (show 0 < r / 3 by linarith)
  have hu₂' : |sgn σ * (u₂ - t) - r / 3| < r / 3 := by
    rwa [show sgn σ * (u₂ - t) - r / 3 = sgn σ * (u₂ - (t + sgn σ * (r / 3))) by
      linear_combination hr', abs_mul, hσ, one_mul]
  rw [abs_lt] at hu₂'
  exact ⟨c, u₁, u₂, hcZ, hstrip, hu₁, by linarith, fun x h1 h2 => key x h1 (by linarith), h⟩

end FurtherProofs.BorderedSlides

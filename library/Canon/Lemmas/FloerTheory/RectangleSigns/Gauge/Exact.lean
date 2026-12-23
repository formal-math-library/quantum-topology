/-
Gauges that are exact at the two infinite ends along sections that vanish there.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exists

/-!
# Gauges exact at the infinite ends

Along a section that decays and vanishes beyond a bound of the time there is a gauge that, beyond
some time at either infinite end, is the value it tends to there.

## Main results

* `FloerTheory.RectangleSigns.exists_exact_rectangleGauge`: the gauge.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Ta Tb Tc Td : Set X}
  {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r' N K κ : ℝ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {f : ℝ × ℝ → Fin d → ℂ}

/-- **A gauge exact at both infinite ends** along a section that vanishes there. -/
theorem exists_exact_rectangleGauge (hF : F.ExtendsLocally)
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (hr' : r' < ρ)
    (hle : ∀ p, ‖f p‖ ≤ r') (hfs : ContDiffOn ℝ ∞ f (rectangleStrip h))
    (hfr : ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ m, (f p m).im = 0)
    (hκ : 0 < κ) (hf : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f)
    (hzero : ∀ p ∈ rectangleStrip h, N ≤ |p.2| → f p = 0) :
    ∃ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps d) (M : ℝ),
      IsRectangleGauge F h Φ x y z v k f G ∧ N ≤ M ∧ R < M ∧ h + 1 ≤ M ∧
      (∀ p ∈ rectangleStrip h, p.2 ≤ -M → fibreDeriv Φ (p, 0) * G p =
        F.endFrames x y z v 0 * TR.endRotation (F.angles x y z v k 0) p.1) ∧
      ∀ p ∈ rectangleStrip h, M ≤ p.2 → fibreDeriv Φ (p, 0) * G p =
        F.endFrames x y z v 3 * TR.endRotation (F.angles x y z v k 3) p.1 := by
  obtain ⟨r, hr'r, hrρ⟩ := exists_between hr'
  have hr : 0 < r := ((norm_nonneg _).trans (hle 0)).trans_lt hr'r
  obtain ⟨Q, T, k, hRT, hhT, hQs, hQu, hQT, hQe, hQend⟩ :=
    exists_rectangle_exact_frame hF H hr.le hrρ
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hrρ hw
  have hQ : IsStripFrame (rectangleStrip h) Φ Q f ρ r r' :=
    { radius_pos := hr
      radius_lt := hrρ
      value_lt := hr'r
      norm_le := hle
      smooth := hfs
      real := hfr
      frame_smooth := hQs
      frame := hQu
      frame_real := fun p hp he w hw hwr u => by
        obtain ⟨i, hi⟩ := exists_isRectangleEdge hp he
        obtain ⟨e1, -, -, e4⟩ := edgeField_of_isRectangleEdge (F := F) H hi (hball w hw) hwr
        rw [(isUnit_of_isInvertible (H.isInvertible _ (H.subset_source
          (mk_mem_prod hp (hball w hw))))).mul_left_cancel ((hQe i p hi w hw hwr).trans e1.symm)]
        exact e4 u }
  refine ⟨k, _, max N T, isRectangleGauge_of_frame H hQ hRT hQT hQe hQend hκ hf, le_max_left _ _,
    hRT.trans_le (le_max_right _ _), hhT.trans (le_max_right _ _), fun p hp ht => ?_,
    fun p hp ht => ?_⟩
  · have h₁ := le_max_left N T
    have h₂ := le_max_right N T
    have habs := neg_le_abs p.2
    show fibreDeriv Φ (p, 0) * Q (p, f p) = _
    rw [hzero p hp (by linarith)]
    simpa [rectangleEndCoord] using hQend 0 p hp (by simp [rectangleEndCoord]; linarith)
  · have h₁ := le_max_left N T
    have h₂ := le_max_right N T
    have habs := le_abs_self p.2
    show fibreDeriv Φ (p, 0) * Q (p, f p) = _
    rw [hzero p hp (by linarith)]
    simpa [rectangleEndCoord] using hQend 3 p hp (by simp [rectangleEndCoord]; linarith)

end FloerTheory.RectangleSigns

end

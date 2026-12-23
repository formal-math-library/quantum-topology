/-
One bounded frame for all small sections of a chart family of a rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exists
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FrameBounds

/-!
# Common frames

An exact frame of a chart family of a rectangle and its inverse are bounded fields, and along
every decaying section below its radius it is a gauge, with one shift.

## Main definitions

* `FloerTheory.RectangleSigns.IsCommonFrame`: such a frame.

## Main results

* `FloerTheory.RectangleSigns.exists_commonFrame`: common frames exist.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}

/-- The field `Q` is smooth on the ball of radius `r`, bounded there with its inverse, and along
every decaying section below this radius a gauge with the shift `k`. -/
structure IsCommonFrame (F : FramedQuadruple (d := d) Ta Tb Tc Td) (h : ℝ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (x y z v : X) (k : ℤ) (r : ℝ)
    (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) : Prop where
  smooth : ContDiffOn ℝ ∞ Q (rectangleStrip h ×ˢ closedBall 0 r)
  bounded : ∃ L, IsBoundedField h r Q L
  inverse : ∃ L, IsBoundedField h r (fun q => Ring.inverse (Q q)) L
  gauge : ∀ (f : ℝ × ℝ → Fin d → ℂ) (r' K κ : ℝ), r' < r → (∀ p, ‖f p‖ ≤ r') →
    ContDiffOn ℝ ∞ f (rectangleStrip h) →
    (∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ m, (f p m).im = 0) → 0 < κ →
    Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f →
    IsRectangleGauge F h Φ x y z v k f fun p => Q (p, f p)

variable {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td}

/-- **Common frames exist** on every ball inside the radius. -/
theorem exists_commonFrame [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hF : F.ExtendsLocally)
    (hh : 1 / 5 ≤ h) (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (hr : 0 < r)
    (hrρ : r < ρ) : ∃ k Q, IsCommonFrame F h Φ x y z v k r Q := by
  obtain ⟨Q, T, k, hRT, -, hQs, hQu, hQT, hQe, hQend⟩ :=
    exists_rectangle_exact_frame hF H hr.le hrρ
  refine ⟨k, Q, hQs, exists_isBoundedField hh hr hQs hQT,
    exists_isBoundedField hh hr (contDiffOn_ringInverse hQs fun q hq => (hQu q hq).1)
      (T := T) (fun p hp p' hp' he w hw => congrArg Ring.inverse (hQT p hp p' hp' he w hw)),
    fun f r' K κ hr' hle hfs hfr hκ hf => ?_⟩
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hrρ hw
  have hQ : IsStripFrame (rectangleStrip h) Φ Q f ρ r r' :=
    { radius_pos := hr
      radius_lt := hrρ
      value_lt := hr'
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
  exact isRectangleGauge_of_frame H hQ hRT hQT hQe hQend hκ hf

end FloerTheory.RectangleSigns

end

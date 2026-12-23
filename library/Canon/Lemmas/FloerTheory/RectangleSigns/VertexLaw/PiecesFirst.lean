/-
The gauges of a rectangle and of a disc at the first end, with one angle where they meet.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ShiftedGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscPiece

/-!
# The pieces at the first end

A disc before the first end has a gauge that starts with the angle of the vertex there.  Where it
ends with that of the next vertex shifted by `k₂` turns, the gauge of the rectangle followed by
those turns across the strip meets it: it is one of the quadruple shifted at the lower end, with as
many more turns at the last end.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleGauge.mul_turns_start`: the rotated gauge of the rectangle.
* `FloerTheory.RectangleSigns.exists_discPiece_start`: the gauge of the disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Continuation FloerAnalysis.IndexBridge
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {h : ℝ} {x y z v w : X} {k n : ℤ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **A gauge followed by turns across the strip** has the quadruple shifted at the lower end and
the shift at the last end changed by as many. -/
theorem IsRectangleGauge.mul_turns_start (hh : 1 / 5 ≤ h) {f : ℝ × ℝ → Fin d → ℂ}
    {G : ℝ × ℝ → RealLinearMaps d} (hG : IsRectangleGauge F h Φ x y z v k f G)
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (n : ℤ) :
    IsRectangleGauge (F.shifted (-n)) h Φ x y z v (k - n) f fun p => G p * rotationField d n p := by
  refine hG.mul_field H (F.frames_shifted (-n) x y z v).1 (F.frames_shifted (-n) x y z v).2
    (contDiff_rotationField d n).contDiffOn
    (fun p _ => ⟨isUnit_zeroRotation n _, commute_endRotation _ _⟩)
    (fun p _ he => zeroRotation_edge n he) (m := ![n, 0, 0, n]) (fun j s => ?_)
    (tendsto_rotationField_end hh n)
  rw [← endRotation_add, FramedQuadruple.angles_shifted]
  congr 1
  funext i
  fin_cases j <;> simp [FramedQuadruple.angles, shiftEnd]
  all_goals split_ifs <;> ring

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {R₀ R' S : ℝ} {φ : WhitneyClass Ta Tb w x}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}
  (hc : TR.IsDiscChart Ta Tb w x Φ Ψ V W ρ R) (hL : IsStraightJoining Ta Tb (fun _ => J) S)
  (hr : (memberRep Φ (fun _ => J) f).IsOver φ)
  (hf : ∀ q ∈ strip, R₀ ≤ |q.2| → f q = 0) (h₀ : R₀ < R') (hR : R + 1 ≤ R')
include hc hL hr hf h₀ hR

/-- **The gauge of a disc before the first end**: it starts with the angle of the quadruple and
ends with that of the quadruple shifted at the lower end. -/
theorem exists_discPiece_start (hF : F.ExtendsLocally) :
    ∃ (k₂ : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (M : ℝ),
      IsGauge (shiftAngle F.abc.ab 0) (stillRep (memberRep Φ (fun _ => J) f) R') w x k₂ G ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| → G (s, t) = G (s, t')) ∧
      R' ≤ M ∧ ContDiffOn ℝ ∞ G strip ∧
      (∀ p ∈ strip, IsUnit (G p) ∧ G p * Gauge.mulI d = chartI Φ (p, f p) * G p) ∧
      (∀ t, GLUB.fibreDeriv Φ ((0, t), f (0, t)) * G (0, t) =
        (F.edgeFrame 1 (Φ ((0, t), f (0, t)))).restrictScalars ℝ) ∧
      (∀ t, GLUB.fibreDeriv Φ ((1, t), f (1, t)) * G (1, t) =
        (F.edgeFrame 0 (Φ ((1, t), f (1, t)))).restrictScalars ℝ) ∧
      (∀ p ∈ strip, M ≤ p.2 → GLUB.fibreDeriv Φ (p, 0) * G p =
        F.endFrames x y z v 0 *
          TR.endRotation ((F.shifted k₂).angles x y z v k 0) p.1) ∧
      ∀ p ∈ strip, p.2 ≤ -M → GLUB.fibreDeriv Φ (p, 0) * G p =
        F.endFrames w y z v 0 * TR.endRotation (F.angles w y z v k 0) p.1 := by
  obtain ⟨k₂, G, M, hG, hst, hM, hsm, hu, he₀, he₁, hend, hend'⟩ :=
    exists_toriPiece hc hL hr hf h₀ hR (F₀ := F.abc.ab) hF.1.1 0
  refine ⟨k₂, G, M, hG, hst, hM, hsm, hu, he₀, he₁, fun p hp hpM => (hend p hp hpM).trans ?_,
    fun p hp hpM => (hend' p hp hpM).trans ?_⟩
  · rw [zero_add, FramedQuadruple.angles_shifted]
    rfl
  · rw [shiftEnd_zero]
    rfl

end FloerTheory.RectangleSigns

end

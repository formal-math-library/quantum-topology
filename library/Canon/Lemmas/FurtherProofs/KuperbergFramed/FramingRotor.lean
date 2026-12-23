/-
Homotopic framings presented by one Heegaard diagram differ by unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StartSetPath

/-!
# The quaternions between two framings of one diagram

Two homotopic framings which are loosely presented by one Heegaard diagram, in one chart around the
singular point, differ by a continuous family of unit quaternions, when one of them is replaced by
the end of a path of framings which keep their form on both sides of the surface.

## Main results

* `FurtherProofs.KuperbergFramed.exists_rotor`: the quaternions.
-/

open Set Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {h : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M} {χ : VecThree → M}
  {F F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The quaternions between two framings** which are presented by one diagram and homotopic. They
are one near the singular point. -/
theorem exists_rotor (hF : IsLooselyPresented o F h α β χ) (hF' : IsLooselyPresented o F' h α β χ)
    (hFF' : FramingHomotopic o F F') (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hα : ∀ i, Continuous (α i)) (hβ : ∀ j, Continuous (β j)) :
    ∃ (f : M → ℍ[ℝ]) (G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p), Continuous f ∧
      (∀ p, Quaternion.normSq (f p) = 1) ∧ (∀ p ∈ startSet χ, f p = 1) ∧
      (∀ p v, G p v = F p (rotor (f p) v)) ∧ IsPinnedHomotopic o h α β χ F' G := by
  obtain ⟨F₁, hF₁, hF₁F⟩ := exists_isPinnedHomotopic_startSet hF hF' hh hα hβ
  obtain ⟨R, -, hR1, hRχ, hRF⟩ := exists_isPinnedHomotopic_rotation hFF'.isFraming_left
    (hF₁.isLooselyPresented hF') hF₁F
  obtain ⟨f, hf, hf1, hfχ⟩ := exists_lift_of_framingHomotopic hR1
    (hFF'.trans (hF₁.trans hRF).framingHomotopic) ((starConvex_startBall.isPathConnected
      (.inl (zero_mem_startBall (.inl rfl)))).isConnected.isPreconnected.image χ
        hF.chart.1.continuous.continuousOn) hRχ
  refine ⟨f, frameMul F R, hf, fun p => (hf1 p).1, hfχ, fun p v => ?_, hF₁.trans hRF⟩
  rw [← (hf1 p).2]
  refine frameMul_apply F R (bijective_of_det_pos ?_) v
  rw [(hf1 p).2, det_rotor, (hf1 p).1, one_pow]
  exact one_pos

end FurtherProofs.KuperbergFramed

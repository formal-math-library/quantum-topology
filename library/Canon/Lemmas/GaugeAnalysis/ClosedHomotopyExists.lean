/-
Between which choices of frames interpolating data exist.
-/
import Canon.InstantonFloer.Closed.Continuation

/-!
# Existence of interpolating data

Interpolating data between two choices of perturbations ask of the two frames alone: they must be
joined by a smooth path of frames which rests before the time `0` and after the time `1`.

* `GaugeAnalysis.ClosedHomotopyExists.nonempty_homotopy_iff`: that criterion.
-/

open scoped Manifold ContDiff
open InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.ClosedHomotopyExists

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e e' : OrientedFrame o}

/-- **Interpolating data exist exactly between frames joined by a smooth path of frames**, which
is the first frame up to the time `0` and the second from the time `1` on; the perturbations do
not matter, as the extra coefficients may vanish. -/
theorem nonempty_homotopy_iff (P : PerturbationFamily e) (π : P.Element)
    (P' : PerturbationFamily e') (π' : P'.Element) :
    Nonempty (Homotopy P π P' π') ↔
      ∃ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = e) ∧ (∀ t, 1 ≤ t → F t = e') ∧
        ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          fun p : ℝ × M => e.transition (F p.1) p.2 a b :=
  ⟨fun ⟨H⟩ => ⟨H.frame, H.frame_left, H.frame_right, H.smooth_frame⟩, fun ⟨F, h0, h1, hF⟩ => ⟨{
    frame := F
    coeff := fun _ _ => 0
    frame_left := h0
    frame_right := h1
    smooth_frame := hF
    smooth_coeff := fun _ => contDiff_const
    coeff_support := fun _ _ => rfl
    coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩ }⟩⟩

end GaugeAnalysis.ClosedHomotopyExists

end

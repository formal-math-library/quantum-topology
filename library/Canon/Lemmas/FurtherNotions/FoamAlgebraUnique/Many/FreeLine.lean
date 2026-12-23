/-
Lines that miss a surface in four-space.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.DenseComplImage

/-!
# Lines that miss a surface

The projection of a surface in four-space to the hyperplane at right angles to the first axis
leaves out a dense open set.  So there are lines parallel to the axis, as close to it as we like,
with a tube around them that misses the surface.

## Main results

* `Lasagna.Surface.exists_tube_disjoint`: the tube.
* `Lasagna.Surface.exists_line_disjoint`: the line.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Lasagna.Surface

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Arbitrarily close to the first axis there is a line parallel to it with a tube around it that
misses the surface. -/
theorem exists_tube_disjoint (S : Surface (𝓡 4) E4) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : E4, y 0 = 0 ∧ ‖y‖ < ε ∧ ∃ δ > 0, ∀ (t : ℝ) (z : E4), dist z y < δ →
      EuclideanSpace.single 0 t + z ∉ S.carrier := by
  obtain ⟨M, _, _, _, _, _, _, ι, _, hι, _, _, _, _, _, hc, _⟩ := S.exists_parametrization'
  have _ : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  let p : E4 →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.succ
  have hd : Dense (p '' S.carrier)ᶜ := by
    have h := Manifold.dense_compl_image_of_contMDiffOn (I := 𝓡∂ 2) (f := p ∘ ι) isOpen_univ
      ((p.contMDiff.comp (hι.of_le (by simp))).contMDiffOn) (by simp)
    rwa [image_univ, range_comp, ← hc] at h
  have hK : IsClosed (p '' S.carrier) := by
    rw [hc]
    exact ((isCompact_range hι.continuous).image p.continuous).isClosed
  let q : (Fin 3 → ℝ) → E4 := fun y => WithLp.toLp 2 (Fin.cons 0 y)
  have hq : Continuous q := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi (Fin.cases continuous_const fun i => continuous_apply i))
  have hq0 : q 0 = 0 := by
    ext i
    refine Fin.cases rfl (fun i => rfl) i
  obtain ⟨y, hn, hy⟩ := hd.inter_open_nonempty (q ⁻¹' ball 0 ε) (isOpen_ball.preimage hq)
    ⟨0, by simpa [hq0] using hε⟩
  obtain ⟨δ, hδ, hball⟩ := isOpen_iff.1 hK.isOpen_compl y hy
  refine ⟨q y, rfl, by simpa using hn, δ, hδ, fun t z hzy hx => hball (a := p z) ?_ ⟨_, hx, ?_⟩⟩
  · refine (dist_pi_lt_iff hδ).2 fun i => lt_of_le_of_lt ?_ hzy
    have h := PiLp.norm_apply_le (z - q y) i.succ
    rwa [← dist_eq_norm] at h
  · ext i
    simp [p]

/-- Arbitrarily close to the first axis there is a line parallel to it that misses the surface. -/
theorem exists_line_disjoint (S : Surface (𝓡 4) E4) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : E4, y 0 = 0 ∧ ‖y‖ < ε ∧ ∀ t : ℝ, EuclideanSpace.single 0 t + y ∉ S.carrier :=
  let ⟨y, hy, hn, _, hδ, h⟩ := exists_tube_disjoint S hε
  ⟨y, hy, hn, fun t => h t y (by simpa using hδ)⟩

end Lasagna.Surface

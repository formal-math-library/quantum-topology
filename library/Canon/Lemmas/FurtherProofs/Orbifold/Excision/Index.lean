/-
Cut-offs on necks of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic

/-!
# Cut-offs on necks of orbifolds

## Main result

* `FurtherProofs.Orbifold.frameDeriv_neckLeft_comp`: the derivatives vanish off the neck.
-/

open scoped Manifold Topology
open Set
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_one neckLeft_eq_zero)

namespace FurtherProofs.Orbifold

/-- The derivatives of a cut-off vanish off the neck. -/
theorem frameDeriv_neckLeft_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
    {h : X → ℝ} (hh : Continuous h) {y : X} (hy : 1 / 2 < |h y|) (i : Fin n) :
    T.frameDeriv i (neckLeft ∘ h) y = 0 := by
  have h1 : ∃ c, neckLeft ∘ h =ᶠ[𝓝 y] fun _ => c := by
    rcases lt_abs.1 hy with h1 | h1
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_lt continuous_const hh).mem_nhds h1] with z hz
      exact neckLeft_eq_zero (le_of_lt hz)
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_lt continuous_const hh.neg).mem_nhds h1] with z hz
      have hz' : 1 / 2 < -h z := hz
      exact neckLeft_eq_one (by linarith)
  obtain ⟨c, hc⟩ := h1
  rw [T.frameDeriv_congr i hc, T.frameDeriv_fun_const]

end FurtherProofs.Orbifold

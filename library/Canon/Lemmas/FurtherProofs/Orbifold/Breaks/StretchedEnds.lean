/-
Connections on the ends of a four-orbifold in the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.EndExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.EndEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Ends in the frames of another metric

A metric on a four-orbifold with ends is changed on a bounded set.  Then the ends begin later, but
connections are quiet there for both metrics, and they are near the same critical points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_time_stretch_pos`: sets which reach the
  ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_lintegral_stretch_le`: connections
  with little energy far out.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_isNear_of_stretch`: slices near
  critical points.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  {G : T.Stretch} {R : ℝ} (hR : 0 ≤ R) (hG : ∀ x, R < W.time x → G.toFun x = 1)

/-- Unions of components of strata which reach the ends reach them after any time. -/
theorem exists_time_stretch_pos {U : Set M} (hU : IsClopenOnStrata I U)
    (h : ∃ y ∈ U, 0 < W.time y) : ∃ y ∈ U, 0 < (W.stretch hR hG).time y :=
  (W.isEndSystem.exists_lt_of_isClopenOnStrata hU h R).imp fun _ hx => ⟨hx.1, sub_pos.2 hx.2⟩

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {A : ι → M → FormSpace}

/-- **Slices near critical points** for another metric. -/
theorem exists_forall_isNear_of_stretch [J.Boundaryless] {u : ∀ k, (N k).CriticalClass} {δ : ℝ}
    (h : ∃ S, ∀ᶠ n in l, ∀ k r, S ≤ ε k * r → ε k * r ≤ t n - R →
      (N k).IsNear δ (((W.stretch hR hG).toEnd k).slice (G.components (A n)) r) (u k)) :
    ∃ S, ∀ᶠ n in l, ∀ k r, S ≤ ε k * r → ε k * r ≤ t n →
      (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨max S 0 + R + 1, hS.mono fun n hn k r hr hr' => ?_⟩
  have h1 : ε k * (r - ε k * R) = ε k * r - R := by
    rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
  have h2 := hn k (r - ε k * R) (by linarith [le_max_left S 0]) (by linarith)
  rwa [W.slice_stretch hR hG _ (by linarith [le_max_right S 0]), sub_add_cancel] at h2

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Connections with little energy far out** for another metric. -/
theorem exists_forall_lintegral_stretch_le (hA : ∀ n, F.IsConnection (A n))
    (h : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R', ∀ r, ∀ᶠ n in l,
      ∫⁻ x in {x | R' < (W.stretch hR hG).time x ∧ (W.stretch hR hG).time x < t n - R + r},
        (F.stretch G).endDensity (W.stretch hR hG).time (G.components (A n)) x
          ∂(T.stretch G).volume ≤ ENNReal.ofReal δ := by
  by_contra hgoal
  obtain ⟨C, hC0, hC⟩ := W.exists_lintegral_stretch_le_of_lt hR hG
  obtain ⟨S, hS⟩ := h (δ / C) (by positivity)
  refine hgoal ⟨max S 0, fun r => ?_⟩
  filter_upwards [hS r] with n hn
  have h1 (x : M) (hx : max S 0 < (W.stretch hR hG).time x ∧
      (W.stretch hR hG).time x < t n - R + r) :
      R < W.time x ∧ S < W.time x ∧ W.time x < t n + r := by
    have h1 : max S 0 < W.time x - R ∧ W.time x - R < t n - R + r := hx
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left S 0, le_max_right S 0, h1.1, h1.2]
  have hτ : Measurable (W.stretch hR hG).time :=
    (W.stretch hR hG).isEndSystem.contMDiff.continuous.measurable
  refine (hC (A n) _ (hA n) (hτ measurableSet_Ioo) fun x hx => (h1 x hx).1).trans ?_
  refine (mul_le_mul' le_rfl ((lintegral_mono_set fun x hx => (h1 x hx).2).trans hn)).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    mul_div_cancel₀ _ (by positivity)]

end FurtherProofs.Orbifold.QuaternionBundle.Ends

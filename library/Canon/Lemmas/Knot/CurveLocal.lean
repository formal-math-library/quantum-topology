/-
Curves that start in an open set, slowed down so as to stay in it.
-/
import Canon.Lemmas.Knot.SeifertNormal

/-!
# Slowing down a curve

The conditions on the normal field of an oriented surface are stated with curves that stay in
the surface for all times `s ≥ 0`.  A curve that starts in an open set `U` stays in `U` for a
short time only; run through at the speed of `s ↦ δ s / (1 + s²)` it stays in `U` for all
times, and its velocity at time `0` is multiplied by `δ > 0`.  This makes those conditions local.

* `Knot.exists_slow_curve_mem_inter`: the slowed down curve.
-/

open Set
open scoped Topology

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Slowing down a curve.**  Let `γ` be a curve that stays in the set `G` for the times
`s ≥ 0`, with velocity `w` at time `0` from the right, and starts in the open set `U`.  Then
there are `δ > 0` and a curve that stays in `G ∩ U` for the times `s ≥ 0`, starts at the same
point and has the velocity `δ • w` at time `0` from the right. -/
theorem exists_slow_curve_mem_inter {G U : Set E} (hU : IsOpen U) {γ : ℝ → E} {w : E}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ G) (hw : HasDerivWithinAt γ w (Ici 0) 0) (h0 : γ 0 ∈ U) :
    ∃ (γ' : ℝ → E) (δ : ℝ), 0 < δ ∧ (∀ s, 0 ≤ s → γ' s ∈ G ∩ U) ∧
      HasDerivWithinAt γ' (δ • w) (Ici 0) 0 ∧ γ' 0 = γ 0 := by
  have hcont : ContinuousWithinAt γ (Ici 0) 0 := hw.continuousWithinAt
  have hpre : γ ⁻¹' U ∈ 𝓝[Ici 0] (0 : ℝ) := hcont (hU.mem_nhds h0)
  obtain ⟨c, hc, hcU⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (zero_lt_one' ℝ)).1 hpre
  have hc0 : (0 : ℝ) < c := hc
  have hslow : HasDerivAt (fun s : ℝ => c / 2 * (s / (1 + s ^ 2))) (c / 2) 0 :=
    hasDerivAt_slowParam (c / 2)
  have hmaps : MapsTo (fun s : ℝ => c / 2 * (s / (1 + s ^ 2))) (Ici 0) (Ici 0) :=
    fun s hs => (slowParam_mem (by positivity) hs).1
  have hz : c / 2 * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2)) = 0 := by simp
  have hw' : HasDerivWithinAt γ w (Ici 0) (c / 2 * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) := by
    rw [hz]
    exact hw
  refine ⟨γ ∘ fun s : ℝ => c / 2 * (s / (1 + s ^ 2)), c / 2, by positivity, fun s hs => ?_,
    hw'.scomp 0 hslow.hasDerivWithinAt hmaps, ?_⟩
  · obtain ⟨h1, h2⟩ := slowParam_mem (δ := c / 2) (by positivity) hs
    exact ⟨hγ _ h1, hcU ⟨h1, by linarith⟩⟩
  · rw [Function.comp_apply, hz]

end Knot

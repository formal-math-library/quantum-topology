/-
A Seifert map of a knot meets the tube in radii and turns positively.
-/
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Sphere
import Canon.Sutured.KnotExterior

/-!
# What a Seifert map gives for cappings in closures

For a map `θ` as in `GaugeAnalysis.exists_seifertMap`, the Seifert surface meets the tube in radii
and `θ`, read on a manifold mapped onto the exterior of the tube, turns once, positively, round
the meridians.  These are the conditions on the surface and on the dual function in
`Sutured.SuturedManifold.Closure.IsSeifertCapping` that lie in the exterior of the knot.

## Main results

* `GaugeAnalysis.meetsTubeInRadii_of_seifertMap`: the surface meets the tube in radii.
* `GaugeAnalysis.turnsPositively_of_seifertMap`: the map turns positively.
-/

open Set
open scoped Real Manifold ContDiff

noncomputable section

namespace GaugeAnalysis

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {F : Set Z} {δ : ℝ} {θ : Z → ℂ}

/-- A Seifert surface that is the fibre over `1` of a collapse of the angle of a tube meets the
tube in radii. -/
theorem meetsTubeInRadii_of_seifertMap (hF : Knot.IsSeifertSurface K F) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h1 : ∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F)
    (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖)) :
    Sutured.SuturedManifold.MeetsTubeInRadii T F := by
  refine ⟨fun _ => 1, continuous_const, fun _ => rfl, fun t w hw => ?_⟩
  rw [Circle.coe_one, mul_one]
  rcases eq_or_ne w 0 with rfl | hw0
  · have h0 : T 0 (t, 0) ∈ K.carrier := by
      rw [T.core, carrier_eq_range]
      exact mem_range_self t
    exact iff_of_true ((hF.2.2 _ h0).mem h0) (by simp)
  · have hK : T 0 (t, w) ∉ K.carrier := by
      rw [carrier_eq_range]
      exact T.apply_mem_compl_range 0 t hw0
    have hn : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0)]
    rw [← h1 _ hK, hT t w hw0 (by linarith), collapse_eq_one_iff hδ hδ1 hn,
      div_eq_one_iff_eq (by exact_mod_cast norm_ne_zero_iff.2 hw0)]

/-- A collapse of the angle of a tube, read on a manifold mapped to the ambient one, turns once,
positively, round the meridians. -/
theorem turnsPositively_of_seifertMap {M : Type*} (j : M → Z) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖)) :
    Sutured.SuturedManifold.TurnsPositively T j fun x => θ (j x) := by
  intro t₀ c φ hφ hc hg
  refine add_one_of_collapse_eq_exp hδ hδ1 hφ fun s => ?_
  have hn : ‖Complex.exp ((2 * π * s : ℝ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [← hg s]
  change _ = θ (j (c s))
  rw [hc s, hT t₀ _ (Complex.exp_ne_zero _) (by linarith), hn, Complex.ofReal_one,
    div_one]

end GaugeAnalysis

end

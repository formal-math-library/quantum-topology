/-
Integrals over an end of a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.TurnedFrames
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral

/-!
# Integrals over an end

An end of a punctured surface is a half-cylinder of circumference one.  So a function on the
cylinder with compact support that is carried far out into the end has the same integral there.

## Main result

* `FarFloer.Taubes.eventually_integral_end`
-/

universe u

open Complex EmbeddedContact Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {p : v.Domain} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × ℝ → W} {D : ℝ}

/-- **Integrals over an end.** -/
theorem eventually_integral_end (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures)
    (hF : ∀ s t, F (s, t + 1) = F (s, t)) (hD : ∀ s t, D < |s| → F (s, t) = 0) :
    ∀ᶠ x : ℝ in atTop, ∫ z : surface v, (chartAt ℂ p).source.indicator (fun z =>
        F ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x, (endCoordinate v p (σ p) z).im)) z
      ∂(surfaceMetric hX).volume = ∫ q, onCylinder F q ∂circleMetric.cylinder.volume := by
  obtain ⟨R₁, hR₁⟩ := exists_circularCylinder hX hp
  obtain ⟨R₂, hR₂⟩ := exists_endMap (p := p) (P := fun _ => True) (σ p)
    (.of_forall fun _ => trivial)
  filter_upwards [eventually_gt_atTop (max R₁ R₂ + |D| + 1)] with x hx
  set f : v.Domain → W := (chartAt ℂ p).source.indicator fun z =>
    F ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x, (endCoordinate v p (σ p) z).im)
  have hf {z : v.Domain} (hz : z ∈ (chartAt ℂ p).source) : f z =
      F ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x, (endCoordinate v p (σ p) z).im) :=
    indicator_of_mem hz _
  set ε : ℝ := ((σ p : ℤ) : ℝ)
  have hε : ε * ε = 1 := by rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hε' (a : ℝ) : ε * a ≤ |a| := by
    rcases Int.units_eq_one_or (σ p) with h | h
    · simpa [ε, h] using le_abs_self a
    · simpa [ε, h] using neg_le_abs a
  have hR := le_max_left R₁ R₂
  have hR' := le_max_right R₁ R₂
  set c : ℝ := ε * (|D| + 1)
  have hc : ε * c = |D| + 1 := by rw [← mul_assoc, hε, one_mul]
  set w : ℂ := ((ε * x - c : ℝ) : ℂ)
  have hw : ε * w.re = x - (|D| + 1) := by
    rw [ofReal_re, mul_sub, hc, ← mul_assoc, hε, one_mul]
  obtain ⟨j, hs, hj, h1, h2, -, h3⟩ := hR₁ w (by linarith)
  have h4 : circleMetric.cylinder.IsIsometry (surfaceMetric hX) j := ⟨h1, h2, fun q hq =>
    ⟨_, turnMatrix_mem _, fun i => (h3 i q hq).trans (sum_turnMatrix_smul
      ⟨endTurn v p (σ p) (l p) (j q), mem_sphere_zero_iff_norm.2 (norm_endTurn _ _)⟩
        (X (j q)) i).symm⟩⟩
  set S : Set (ℝ × Circle) := {q | |q.1 - c| ≤ |D|}
  have hS' (ζ : ℂ) (h : |ζ.re - c| ≤ |D|) : 1 ≤ ε * ζ.re := by
    have h5 := hε' (c - ζ.re)
    rw [abs_sub_comm, mul_sub, hc] at h5
    linarith
  have hS : S ⊆ j.source := fun q hq => (hs q).2 (one_pos.trans_le (hS' q.1 hq))
  have h5 (q : ℝ × Circle) (hq : q ∈ S) : f (j q) = onCylinder F (q.1 + -c, q.2) := by
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective q
    obtain ⟨h6, -⟩ := hR₂ (ζ + w) (by
      rw [add_re, mul_add, hw]
      linarith [hS' ζ hq])
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h6
    have h7 : Function.Periodic (fun t => F (ζ.re + -c, t)) 1 := hF _
    rw [hj ζ (one_pos.trans_le (hS' ζ hq)),
      hf (endMap_eq v p _ _ ▸ (chartAt ℂ p).map_target h6), hn]
    refine Eq.trans ?_ (onCylinder_exp hF (ζ.re + -c) ζ.im).symm
    refine Eq.trans (congrArg F (Prod.ext ?_ ?_)) (h7.sub_int_mul_eq n)
    · simp [w]
      ring
    · simp [w]
  have h6 (z : surface v) (hz : z ∉ j '' S) : f z = 0 := by
    by_contra h
    have h7 : (z : v.Domain) ∈ (chartAt ℂ p).source := mem_of_indicator_ne_zero h
    rw [hf h7] at h
    have h8 : |(endCoordinate v p (σ p) z - w).re - c| ≤ |D| := by
      have h8 : (endCoordinate v p (σ p) z - w).re - c =
          (endCoordinate v p (σ p) z).re - ε * x := by
        simp [w]
        ring
      exact h8 ▸ (le_of_not_gt fun h' => h (hD _ _ h')).trans (le_abs_self D)
    refine hz ⟨circularPoint (endCoordinate v p (σ p) z - w), h8, Subtype.ext ?_⟩
    rw [hj _ (one_pos.trans_le (hS' _ h8)), sub_add_cancel,
      endMap_endCoordinate _ h7 fun e => z.2 (e ▸ hp)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h6, h4.setIntegral_image hS,
    setIntegral_congr_fun (isClosed_le (by fun_prop) continuous_const).measurableSet h5,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_]
  · have h7 := (circleMetric.isIdentification_translate (-c)).setIntegral_image subset_rfl
      (onCylinder F)
    rw [OpenPartialHomeomorph.image_source_eq_target] at h7
    exact (setIntegral_univ.symm.trans h7.symm).trans setIntegral_univ
  · exact hD _ _ ((le_abs_self D).trans_lt (not_le.1 hq))

end FarFloer.Taubes

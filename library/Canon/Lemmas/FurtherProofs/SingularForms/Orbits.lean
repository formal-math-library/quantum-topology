/-
Paths of connections on the complement of a link and over the orbifold have the same orbits under
gauge transformations and translations.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge

/-!
# Orbits of paths of singular connections

Two paths of singular connections have the same orbit under gauge transformations and translations
when one is carried to the other.  Over the orbifold the same holds for the gauge transformations
of its bundle.

## Main results

* `SingularInstanton.trajectoryOrbit_eq_iff`: the orbits of paths are classes.
* `FurtherProofs.Orbifold.IsSphere.trajectoryOrbit_eq_iff`: orbits over the orbifold.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Set

noncomputable section

namespace SingularInstanton

variable {U V : Set ℍ[ℝ]} {A A' : ℝ → Form}

/-- **The orbits of paths** of connections are classes. -/
theorem trajectoryOrbit_eq_iff (hU : IsOpen U) (hV : V = U ∩ Metric.sphere 0 1) :
    trajectoryOrbit V A = trajectoryOrbit V A' ↔ A' ∈ trajectoryOrbit V A := by
  have key {A A' : ℝ → Form} (h : A' ∈ trajectoryOrbit V A) :
      trajectoryOrbit V A' ⊆ trajectoryOrbit V A := by
    obtain ⟨g, hg, c, h⟩ := h
    rintro B ⟨k, hk, d, hB⟩
    refine ⟨fun y => g y * k y, mul_mem_gaugeGroup hg hk, d + c, fun t b x hx => ?_⟩
    rw [hB t b x hx, gaugeTransform_mul hU hV hg hk _ b hx,
      gaugeTransform_congr (h (t + d) b x hx), add_assoc]
  refine ⟨fun h => h ▸ ⟨fun _ => 1, ⟨contDiffOn_const, fun _ _ => norm_one⟩, 0,
    fun t b x hx => ?_⟩, fun h => (key ?_).antisymm (key h)⟩
  · rw [add_zero, gaugeTransform_of_eq_one hU hV (fun _ _ => rfl) _ b hx]
  · obtain ⟨g, hg, c, h⟩ := h
    exact ⟨_, star_mem_gaugeGroup hg, -c, fun t b x hx => by
      rw [gaugeTransform_congr (h (t + -c) b x hx),
        gaugeTransform_star_gaugeTransform hU hV hg _ b hx, neg_add_cancel_right]⟩

end SingularInstanton

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]} {A A' : ℝ → Form}
  [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace (Cover I X)]

/-- **The orbits of paths** of singular connections are those of paths over the orbifold. -/
theorem IsSphere.trajectoryOrbit_eq_iff (h : IsSphere V G A₀ R F r)
    (hA : ∀ t, A t ∈ configurationSpace V G A₀) (hA' : ∀ t, A' t ∈ configurationSpace V G A₀) :
    trajectoryOrbit V A = trajectoryOrbit V A' ↔ ∃ u ∈ F.gaugeGroup, ∃ c : ℝ, ∀ t,
      toForm V R r F (A' t - A₀) = F.gaugeTransform u (toForm V R r F (A (t + c) - A₀)) := by
  rw [SingularInstanton.trajectoryOrbit_eq_iff h.isReading.isOpen h.eq_inter_sphere]
  constructor
  · rintro ⟨g, hg, c, hc⟩
    have h1 (t : ℝ) := h.exists_mem_gaugeGroup (hA (t + c)) (hA' t) hg
      fun i q hq => (hc t i q hq).symm
    obtain ⟨u, hu, h2, -⟩ := h1 0
    refine ⟨u, hu, c, fun t => ?_⟩
    obtain ⟨v, hv, h3, h4⟩ := h1 t
    refine h.eq_of_isConnection (h.isConnection_toForm (hA' t))
      ((h.isConnection_toForm (hA (t + c))).gaugeTransform hu) fun x hx => ?_
    rw [← h4, h.gaugeTransform_toForm hg h3 _ hx, h.gaugeTransform_toForm hg h2 _ hx]
  · rintro ⟨u, hu, c, hc⟩
    obtain ⟨k, hk, h2, h3⟩ := h.exists_gaugeTransform_eq hu
    refine ⟨k, hk, c, fun t i q hq => ?_⟩
    rw [h3 _ (hA _) i q hq, ← hc t, Pi.add_apply, Pi.add_apply, h.ofForm_toForm _ _ hq,
      Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

end FurtherProofs.Orbifold

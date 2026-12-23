/-
The part of the front boundary between the feet, drawn in space.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Lifts
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardPieces

/-!
# Drawing the front boundary in space

In the standard form the points of the front boundary between the standing 1-handles and the ceiling
are points of space.  Bands in the front boundary are drawn there by smooth maps.

## Main definitions

* `FurtherNotions.RelativeHandlebody.frontHeight`: the height of a point of the front boundary.
* `FurtherNotions.RelativeHandlebody.Region.draw`: a point of space that gives a point of the front
  boundary.

## Main results

* `FurtherNotions.RelativeHandlebody.eventually_contDiffAt_draw`
-/

open Set Function Metric Topology Skein Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A point of space that gives the point `x` of the front boundary. -/
def Region.draw {R : Region} (x : R.Front) : Space :=
  (Quotient.out x : R.outside)

/-- The drawing of a point of the front boundary gives this point. -/
theorem Region.draw_mem_trace {R : Region} (x : R.Front) : R.draw x ∈ R.trace {x} :=
  ⟨(Quotient.out x : R.outside).2, Quotient.out_eq x⟩

variable {s m t : ℕ} {h : ℝ} (hh : 2 < h)

/-- Points of the feet that are identified lie both below or both above the part of space without
feet. -/
theorem max_min_eq_of_rel {p q : Space} (hpq : (standingBase s m t hh).region.Rel p q) :
    max (3 / 4) (min (p 2) (h - 1 / 4)) = max (3 / 4) (min (q 2) (h - 1 / 4)) := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := hpq
  · rfl
  obtain ⟨e, rfl⟩ : ∃ e : Stand s m t, φ = standardFoot e.number (e.level h) := mem_feet_iff.1 hφ
  have h1 := abs_le.1 (abs_apply_le (mem_closedBall_of_mem_shell hv) 2)
  have h2 := abs_le.1 (abs_apply_le (mem_closedBall_of_mem_shell (invert_mem_shell hv)) 2)
  rw [standardFoot_apply_two, standardFoot_apply_two]
  obtain i | i | i := e <;> simp only [Stand.level]
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)),
      max_eq_left ((min_le_left _ _).trans (by linarith))]
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)),
      max_eq_left ((min_le_left _ _).trans (by linarith))]
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]

/-- The height of a point of the front boundary, bounded by the heights `3 / 4` and `h - 1 / 4`
between which there are no feet. -/
def frontHeight : (standingBase s m t hh).region.Front → ℝ :=
  Quotient.lift (fun p => max (3 / 4) (min ((p : Space) 2) (h - 1 / 4)))
    fun _ _ => max_min_eq_of_rel hh

/-- The height is a continuous function on the front boundary. -/
theorem continuous_frontHeight : Continuous (frontHeight (s := s) (m := m) (t := t) hh) := by
  refine Region.isOpenQuotientMap_toFront.isQuotientMap.continuous_iff.2 ?_
  show Continuous fun p : (standingBase s m t hh).region.outside =>
    max (3 / 4) (min ((p : Space) 2) (h - 1 / 4))
  fun_prop

variable {hh} {x : (standingBase s m t hh).region.Front} {p : Space}

/-- The height of a point of the front boundary is given by every point of space that gives it. -/
theorem frontHeight_eq (hp : p ∈ (standingBase s m t hh).region.trace {x}) :
    frontHeight hh x = max (3 / 4) (min (p 2) (h - 1 / 4)) := by
  obtain ⟨h1, rfl⟩ := hp
  rfl

/-- Between the feet the height is that of the drawing. -/
theorem draw_apply_two (hx : frontHeight hh x ∈ Ioo (3 / 4) (h - 1 / 4)) :
    (standingBase s m t hh).region.draw x 2 = frontHeight hh x := by
  have h1 := frontHeight_eq (Region.draw_mem_trace x)
  rw [h1] at hx ⊢
  have h2 := (lt_max_iff.1 hx.1).resolve_left (lt_irrefl _)
  rw [max_eq_right h2.le] at hx ⊢
  exact (min_eq_left (min_lt_iff.1 hx.2 |>.resolve_right (lt_irrefl _)).le).symm

/-- The drawing of a point between the feet is unique. -/
theorem draw_eq (hp : p ∈ (standingBase s m t hh).region.trace {x}) (h1 : 3 / 4 < p 2)
    (h2 : p 2 < h - 1 / 4) : (standingBase s m t hh).region.draw x = p :=
  ((rel_iff_of_between hh h1 h2).1 (Region.rel_of_mem_trace hp (Region.draw_mem_trace x))).symm

/-- **Between the feet bands are drawn by smooth maps.** -/
theorem eventually_contDiffAt_draw {g : ℝ × ℝ → (standingBase s m t hh).region.Front}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g) {q : ℝ × ℝ}
    (hq : frontHeight hh (g q) ∈ Ioo (3 / 4) (h - 1 / 4)) :
    ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ (fun z => (standingBase s m t hh).region.draw (g z)) z := by
  obtain ⟨k, hk, h1⟩ := Region.exists_lift hg (Region.draw_mem_trace (g q))
  have h2 : ∀ᶠ z in 𝓝 q, k z 2 ∈ Ioo (3 / 4) (h - 1 / 4) := by
    have hc : ContinuousAt (fun z => k z 2) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
        h1.self_of_nhds.1.continuousAt
    refine hc.eventually_mem (isOpen_Ioo.mem_nhds ?_)
    rw [hk, draw_apply_two hq]
    exact hq
  have h3 : ∀ᶠ z in 𝓝 q, (standingBase s m t hh).region.draw (g z) = k z := by
    filter_upwards [h1, h2] with z h3 h4
    exact draw_eq h3.2 h4.1 h4.2
  filter_upwards [h1, h3.eventually_nhds] with z h4 h5
  exact h4.1.congr_of_eventuallyEq h5

end FurtherNotions.RelativeHandlebody

end

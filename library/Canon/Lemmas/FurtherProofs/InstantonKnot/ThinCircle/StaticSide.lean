/-
Connections on a cylinder which do not depend on the time off a neighbourhood of a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TemporalGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SolidTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeBox

/-!
# Static connections off a neighbourhood of a knot

Off a neighbourhood of a knot at the time zero, a connection on a cylinder has no curvature in the
direction of the time.  In the temporal gauge it is constant on both sides of the neighbourhood.
If it is flat near the knot, the two constant connections are gauge equivalent by a section which is
one off the solid torus, so they fit together.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isGaugeEquivalentOn_constant`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {τ : Circle × ℂ → Y}
  {b b' : ℝ}

/-- In the temporal gauge the curvature in the direction of the time is the velocity. -/
private theorem hasDerivAt_timeSlice {A : ℝ × Y → FormSpace} (hA : F.cylinder.IsConnection A)
    (h0 : ∀ q, A q 0 = 0) {q : ℝ × Y} (h : ∀ i : Fin 3, F.cylinder.curvature A 0 i.succ q = 0) :
    HasDerivAt (fun t => timeSlice A t q.2) 0 q.1 := by
  have h1 := MetricBundle.hasDerivAt_cylinder (hA.isConnectionPath_timeSlice.isSmooth.isDiffAt q)
  refine h1.congr_deriv (h1.deriv.symm.trans (PiLp.ext fun i => ?_))
  have h2 := (hA.curvature_cylinder_zero_eq q i).symm.trans (h i)
  have h3 : F.covForm (timeSlice A q.1) (fun y => A (q.1, y) 0) q.2 = 0 :=
    QuaternionBundle.covForm_eq_zero_of_notMem_tsupport _ (by simp [h0])
  rwa [h3, sub_zero] at h2

/-- A connection on the cylinder that has no curvature in the direction of the time off a
neighbourhood of a knot at the time zero, and is flat near the knot, is **static off the
neighbourhood** in a suitable gauge. -/
theorem QuaternionBundle.exists_isGaugeEquivalentOn_constant [T2Space Y] (hτ : IsTube τ)
    (hb : 0 < b) (hb' : b < b') {A : ℝ × Y → FormSpace} (hA : F.cylinder.IsConnection A)
    (h : ∀ q ∉ tubeBox τ b, ∀ i : Fin 3, F.cylinder.curvature A 0 i.succ q = 0)
    (h' : ∀ t, |t| < b' → ∀ p, ‖p.2‖ < b' → (t, τ p) ∉ tubeBox τ b →
      ∀ i j, F.cylinder.curvature A i j (t, τ p) = 0) :
    ∃ B, F.IsConnection B ∧
      F.cylinder.IsGaugeEquivalentOn (tubeBox τ b)ᶜ A fun q => liftForm (B q.2) := by
  obtain ⟨u, hu, -, hu0⟩ := F.exists_temporalGauge hA
  set A' := F.cylinder.gaugeTransform u A with hA'
  have hA1 : F.cylinder.IsConnection A' := hA.gaugeTransform hu
  have hcurv {q : ℝ × Y} {i j : Fin 4} (hq : F.cylinder.curvature A i j q = 0) :
      F.cylinder.curvature A' i j q = 0 := by
    rw [hA', curvature_gaugeTransform (hA.1.isDiffAt q) (hu.1.isSmoothAt q)
      (norm_ne_zero_iff.1 (by simp [hu.2 q])), hq, mul_zero, zero_mul]
  -- the slices are constant on each side
  have hconst {y : Y} {S : Set ℝ} (hS : Convex ℝ S) (hy : ∀ t ∈ S, (t, y) ∉ tubeBox τ b) {s t : ℝ}
      (hs : s ∈ S) (ht : t ∈ S) : timeSlice A' s y = timeSlice A' t y := by
    have h1 := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => timeSlice A' t y)
      (f' := fun _ => 0) (C := 0) (fun r hr => (hasDerivAt_timeSlice hA1 hu0 (q := (r, y)) fun i =>
        hcurv (h _ (hy r hr) i)).hasDerivWithinAt) (fun _ _ => norm_zero.le) ht hs
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  have hfar {t : ℝ} (ht : b < |t|) (y : Y) : (t, y) ∉ tubeBox τ b := fun hq => hq.1.not_gt ht
  have hoff {y : Y} (hy : ∀ p, ‖p.2‖ ≤ b → τ p ≠ y) (t : ℝ) : (t, y) ∉ tubeBox τ b :=
    fun ⟨_, p, hp, hpy⟩ => hy p hp hpy
  obtain ⟨c, hc, hc'⟩ := exists_between hb'
  have hflat {t : ℝ} (ht : |t| = c) (p : Circle × ℂ) (hp : ‖p.2‖ < b') (i j : Fin 3) :
      F.curvature (timeSlice A' t) i j (τ p) = 0 :=
    (F.curvature_cylinder_succ (hA1.1.isDiffAt (t, τ p)) i j).symm.trans
      (hcurv (h' t (ht ▸ hc') p hp (hfar (ht ▸ hc) _) _ _))
  have hslice (t : ℝ) : F.IsConnection (timeSlice A' t) :=
    hA1.isConnectionPath_timeSlice.isConnection t
  obtain ⟨v, hv, hv1, hvA⟩ := F.exists_gaugeTransform_eq_of_curvature_eq_zero hτ hb hb'
    (hslice c) (hslice (-c)) (fun y hy => hconst convex_univ (fun t _ => hoff hy t) trivial trivial)
    (hflat (abs_of_pos (hb.trans hc))) (hflat (by rw [abs_neg, abs_of_pos (hb.trans hc)]))
  refine ⟨timeSlice A' (-c), hslice _, (IsGaugeEquivalent.isGaugeEquivalentOn ⟨u, hu, rfl⟩ _).trans
    (?_ : F.cylinder.IsGaugeEquivalentOn _ A' _)⟩
  have key (q : ℝ × Y) (hq : q ∉ tubeBox τ b) : ∃ g ∈ F.gaugeGroup,
      (fun q : ℝ × Y => if 0 < q.1 then v q.2 else 1) =ᶠ[𝓝 q] (fun q => g q.2) ∧
        F.gaugeTransform g (timeSlice A' q.1) q.2 = timeSlice A' (-c) q.2 := by
    by_cases hy : ∀ p, ‖p.2‖ ≤ b → τ p ≠ q.2
    · refine ⟨1, one_mem _, ?_, ?_⟩
      · have h1 : Continuous fun r : ℝ × Y => ((0 : ℝ), r.2) := by fun_prop
        filter_upwards [h1.continuousAt.eventually
          ((hτ.isCompact_tubeBox b).isClosed.isOpen_compl.mem_nhds (hoff hy 0))] with r hr
        rw [hv1 r.2 fun p hp hpr => hr ⟨abs_zero.trans_le hb.le, p, hp, hpr⟩, ite_self,
          Pi.one_apply]
      · rw [gaugeTransform_one]
        exact hconst convex_univ (fun t _ => hoff hy t) trivial trivial
    push Not at hy
    have h1 : b < |q.1| := lt_of_not_ge fun h1 => hq ⟨h1, hy⟩
    rcases lt_abs.1 h1 with h1 | h1
    · refine ⟨v, hv, ?_, ?_⟩
      · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (hb.trans h1))]
          with r hr
        exact if_pos hr
      · rw [← hvA]
        exact gaugeTransform_apply_congr v (hconst (convex_Ioi b) (fun t ht =>
          hfar (ht.trans_le (le_abs_self t)) _) h1 hc)
    · refine ⟨1, one_mem _, ?_, ?_⟩
      · filter_upwards [continuous_fst.continuousAt.eventually
          (gt_mem_nhds (neg_pos.1 (hb.trans h1)))] with r hr
        exact if_neg (not_lt.2 (le_of_lt hr))
      · rw [gaugeTransform_one]
        exact hconst (convex_Iio (-b)) (fun t ht => hfar ((lt_neg.1 ht).trans_le (neg_le_abs t)) _)
          (lt_neg.1 h1) (neg_lt_neg hc)
  refine ⟨fun q => if 0 < q.1 then v q.2 else 1, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨g, hg, hgv, -⟩ := key q hq
    have h1 := static_mem_gaugeGroup hg
    exact ⟨(h1.1.isSmoothAt q).congr_of_eventuallyEq hgv, by rw [hgv.self_of_nhds]; exact h1.2 q⟩
  · obtain ⟨g, hg, hgv, hgA⟩ := key q hq
    rw [gaugeTransform_congr hgv, gaugeTransform_static hg hu0 q.1 q.2, hgA]

end FurtherProofs.InstantonKnot

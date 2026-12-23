/-
Holonomies around the circles of a sum along the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeHolonomy

/-!
# Holonomies around the circles of a tube

The metrics of a sum along the circles of latitude agree in the tube.  So the holonomies of a
connection around the circles of the tube are the same for all of them.

## Main results

* `FurtherProofs.InstantonKnot.LatitudeSum.metric_inner_eq`
* `FurtherProofs.InstantonKnot.LatitudeSum.holonomy_components_eq`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {G G' : T.Stretch} {k : T.Index} {x : M}

/-- The coefficients of the new frame of a gauge. -/
private theorem coeff_gauge_stretch (hk : x ∈ T.source k) (i j : Fin n) :
    T.coeff j x ((T.stretch G).gauge k i x) = (T.turn k x * G.toFun x) i j := by
  have h1 : (T.stretch G).gauge k i x = ∑ l, (G.turned k x i l) • T.gauge k l x := by
    have h := sum_mul_smul (G.turned k x) (T.turn k x) (fun j => T.frame j x) i
    rw [G.turned_mul_turn, sum_mul_smul] at h
    exact h
  rw [h1, map_sum, ← G.turned_mul_turn, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, T.coeff_gauge_apply hk, smul_eq_mul]

/-- A metric is determined by the frame of one gauge. -/
private theorem toFun_eq_of_gauge_eq (hk : x ∈ T.source k)
    (h : ∀ i, (T.stretch G).gauge k i x = (T.stretch G').gauge k i x) :
    G.toFun x = G'.toFun x := by
  have h1 : T.turn k x * G.toFun x = T.turn k x * G'.toFun x := by
    ext i j
    rw [← coeff_gauge_stretch hk, ← coeff_gauge_stretch hk, h]
  have h2 := congrArg ((T.turn k x).transpose * ·) h1
  simpa only [← Matrix.mul_assoc, T.transpose_mul_turn, one_mul] using h2

end Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The frame of the gauge of a tube. -/
private theorem mfderiv_eq_gauge {T : MetricFrame I M 4} {ℓ σ ρ : ℝ} {U : FlatTube T ℓ 1 σ ρ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → M} (hu : U.map = u) {k : T.Index} (hk : U.gauge = k)
    {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain σ ρ) : u v ∈ T.source k ∧
      ∀ i, mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I u v (tubeVec i) = T.gauge k i (u v) := by
  subst hu hk
  exact ⟨U.map_mem hv, fun i => (U.mfderiv_map i hv).trans (one_smul ℝ _)⟩

namespace LatitudeSum

/-- The metrics on the plane agree in the tube. -/
private theorem planeMetric_eq (D : LatitudeSum W) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain (-1) (2 * D.width)) (s s' : ℝ) :
    (D.planeMetric s).toFun (latitudeMap (1 / 2) v) =
      (D.planeMetric s').toFun (latitudeMap (1 / 2) v) := by
  have h (s : ℝ) := mfderiv_eq_gauge (D.map_tube s) (D.gauge_tube s) hv
  exact toFun_eq_of_gauge_eq (k := D.gauge) (h s).1 fun i => ((h s).2 i).symm.trans ((h s').2 i)

/-- **The metrics agree in the tube.** -/
theorem metric_inner_eq (D : LatitudeSum W) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain (D.sum.radius 0) (2 * D.width)) (s s' : ℝ) :
    (D.metric s).toFun (D.sum.inner (latitudeMap (1 / 2) v)) =
      (D.metric s').toFun (D.sum.inner (latitudeMap (1 / 2) v)) := by
  have h0 : D.sum.radius 0 < D.width / 4 :=
    (D.sum.strictMono_radius (by decide)).trans D.radius_lt
  have hw := D.sum.radius_pos
  refine D.metric_congr s s' ?_
  rintro ⟨y, hy, hyv⟩
  have h1 {w : ℝ × EuclideanSpace ℝ (Fin 3)} (hw : ‖w.2‖ ≤ 2 * D.width) :
      latitudeMap (1 / 2) w ∈ (D.tube 0).core (2 * D.width) := ⟨w, hw, congrFun (D.map_tube 0) w⟩
  have h2 : y ∈ D.sum.inner.source := by
    rw [D.sum.source_inner]
    rintro ⟨w, hw, rfl⟩
    exact hy (h1 (le_trans (show ‖w.2‖ ≤ D.sum.radius 0 from hw) (by linarith)))
  have h3 : latitudeMap (1 / 2) v ∈ D.sum.inner.source := by
    rw [D.sum.source_inner]
    rintro ⟨w, hw, hwv⟩
    exact not_le_of_gt hv.1 (((D.tube 0).map_mem_core_iff neg_one_lt_zero (by linarith)
      ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv.2⟩).1 ⟨w, hw, by rwa [D.map_tube]⟩)
  exact hy (D.sum.inner.injOn h2 h3 hyv ▸ h1 hv.2.le)

/-- **The holonomy of a connection** around the circles of the tube is the same for all metrics. -/
theorem holonomy_components_eq (D : LatitudeSum W) {A : M → FormSpace}
    {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain (D.sum.radius 0) (D.sum.radius 1)) (s s' : ℝ) :
    (D.tube s).holonomy (D.side s) ((D.metric s).components A ∘ D.sum.inner)
      (latitudeMap (1 / 2) v) =
    (D.tube s').holonomy (D.side s') ((D.metric s').components A ∘ D.sum.inner)
      (latitudeMap (1 / 2) v) := by
  have h1 : D.sum.radius 1 < D.width / 4 :=
    (D.sum.strictMono_radius (by decide)).trans D.radius_lt
  have hw := D.sum.radius_pos.trans (D.sum.strictMono_radius (show 0 < 1 by decide))
  have hv' : v ∈ tubeDomain (-1) (2 * D.width) :=
    ⟨by linarith [norm_nonneg v.2], hv.2.trans (by linarith)⟩
  have h2 (s : ℝ) := (D.tube s).holonomy_map (F := D.side s)
    (A := (D.metric s).components A ∘ D.sum.inner) hv'
  have h3 (s : ℝ) := (D.tube s).alongCurve_eq (F := D.side s)
    (A := (D.metric s).components A ∘ D.sum.inner) hv'
  simp only [D.map_tube, D.gauge_tube, one_smul] at h2 h3
  rw [h2, h2]
  refine congrArg (PropertyP.transport · Real.pi) (funext fun t => ?_)
  rw [h3, h3]
  set x := latitudeMap (1 / 2) (v.1 + t, v.2)
  have h4 : (D.planeMetric s).toFun x = (D.planeMetric s').toFun x :=
    D.planeMetric_eq (v := (v.1 + t, v.2)) hv' s s'
  have h5 : (D.metric s).toFun (D.sum.inner x) = (D.metric s').toFun (D.sum.inner x) :=
    D.metric_inner_eq (v := (v.1 + t, v.2)) ⟨hv.1, hv'.2⟩ s s'
  have h6 : ((D.metric s).components A ∘ D.sum.inner) x =
      ((D.metric s').components A ∘ D.sum.inner) x := by
    simp only [Function.comp_apply, MetricFrame.Stretch.components, h5]
  congr 1
  · exact congrArg (fun a => D.bundle.forms.turn D.gauge x a 0) h6
  · refine Finset.sum_congr rfl fun j _ => congrArg (D.frame.turn D.gauge x 0 j • ·) ?_
    rw [QuaternionBundle.potential_stretch, QuaternionBundle.potential_stretch, h4]

end LatitudeSum

end FurtherProofs.InstantonKnot

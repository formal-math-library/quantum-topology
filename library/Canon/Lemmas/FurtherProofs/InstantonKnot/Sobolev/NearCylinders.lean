/-
Near bundles over cylinders and over their slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.NearBundles

/-!
# Near bundles over cylinders

If the bundles over two cylinders are near each other, then so are the bundles over the slices.
Isometric maps which are parallel carry near bundles to near bundles.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.of_isParallel`: isometric bundles.
* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.of_cylinder`: **the slices.**
-/

open scoped ContDiff ENNReal NNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle.IsNear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T T' : MetricFrame I M n} {δ : ℝ≥0}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {G : MetricBundle T W} {G' : MetricBundle T' W}
  {L : V ≃ₗᵢ[ℝ] W}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem isSmooth_iff_of_isParallel (hL : IsParallel F G L.toLinearEquiv.toLinearMap)
    {u : M → W} : G.IsSmooth u ↔ F.IsSmooth fun x => L.symm (u x) := by
  refine ⟨fun hu => hL.symm.isSmooth hu, fun hu => ?_⟩
  have h1 := hL.isSmooth hu
  convert h1 with x
  exact (L.apply_symm_apply _).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem gradient_eq_of_isParallel (hL : IsParallel F G L.toLinearEquiv.toLinearMap)
    {u : M → W} (hu : G.IsSmooth u) (x : M) : G.gradient u x =
      LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin n => L)
        (F.gradient (fun x => L.symm (u x)) x) := PiLp.ext fun i => by
  have h1 := hL.deriv ((isSmooth_iff_of_isParallel hL).1 hu |>.isDiffAt x) i
  refine Eq.trans ?_ h1
  exact congrArg (fun u => G.deriv i u x) (funext fun x => (L.apply_symm_apply _).symm)

/-- Isometric bundles. -/
theorem of_isParallel (h : F.IsNear F' δ) (hL : IsParallel F G L.toLinearEquiv.toLinearMap)
    (hL' : IsParallel F' G' L.toLinearEquiv.toLinearMap) : G.IsNear G' δ := by
  have h1 {u : M → W} : G'.IsSmooth u ↔ G.IsSmooth u := (isSmooth_iff_of_isParallel hL').trans
    (h.isSmooth_iff.trans (isSmooth_iff_of_isParallel hL).symm)
  have h2 {u : M → W} (hu : G.IsSmooth u) (x : M) : ‖G'.gradient u x - G.gradient u x‖ =
      ‖F'.gradient (fun x => L.symm (u x)) x - F.gradient (fun x => L.symm (u x)) x‖ := by
    rw [gradient_eq_of_isParallel hL' (h1.2 hu), gradient_eq_of_isParallel hL hu, ← map_sub,
      LinearIsometryEquiv.norm_map]
  refine ⟨h.volume_le, h.volume_ge, h1, fun {u} x hu => ?_, fun {u} x hu => ?_⟩
  · rw [h2 hu, gradient_eq_of_isParallel hL hu, LinearIsometryEquiv.norm_map, ← L.symm.norm_map]
    exact h.norm_sub_le x ((isSmooth_iff_of_isParallel hL).1 hu)
  · rw [h2 hu, gradient_eq_of_isParallel hL' (h1.2 hu), LinearIsometryEquiv.norm_map,
      ← L.symm.norm_map]
    exact h.norm_sub_ge x ((isSmooth_iff_of_isParallel hL).1 hu)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] in
private theorem isSmooth_comp_snd {u : M → V} (hu : F.IsSmooth u) :
    F.cylinder.IsSmooth fun p => u p.2 :=
  fun k => (hu k).comp contMDiff_snd.contMDiffOn fun _ hp => hp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] in
private theorem gradient_comp_snd {u : M → V} (hu : F.IsSmooth u) (p : ℝ × M) :
    F.cylinder.gradient (fun p => u p.2) p =
      consForm n V (WithLp.toLp 2 (0, F.gradient u p.2)) := PiLp.ext fun i => by
  have h1 := (isSmooth_comp_snd hu).isDiffAt p
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (cylinder_deriv_zero h1).trans (deriv_const p.1 (u p.2))
  · exact cylinder_deriv_succ h1 i

omit [FiniteDimensional ℝ V] in
/-- **Slices of near cylinders** are near each other. -/
theorem of_cylinder [BoundarylessManifold I M] [SigmaCompactSpace M]
    (h : F.cylinder.IsNear F'.cylinder δ) : F.IsNear F' δ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h1 {T T' : MetricFrame I M n} (h : T'.cylinder.volume ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) •
      T.cylinder.volume) : T'.volume ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) • T.volume :=
    Measure.le_iff'.2 fun s => by
      have h2 := Measure.le_iff'.1 h (Icc 0 1 ×ˢ s)
      simpa [MetricFrame.volume_cylinder, Measure.prod_prod] using h2
  have h2 {u : M → V} : F'.IsSmooth u ↔ F.IsSmooth u :=
    ⟨fun hu => (h.isSmooth_iff.1 (isSmooth_comp_snd hu)).slice 0,
      fun hu => (h.isSmooth_iff.2 (isSmooth_comp_snd hu)).slice 0⟩
  have h3 (a b : PiLp 2 fun _ : Fin n => V) : ‖consForm n V (WithLp.toLp 2 (0, a)) -
      consForm n V (WithLp.toLp 2 (0, b))‖ = ‖a - b‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
    exact WithLp.norm_toLp_snd 2 V _ _
  have h4 (a : PiLp 2 fun _ : Fin n => V) : ‖consForm n V (WithLp.toLp 2 (0, a))‖ = ‖a‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact WithLp.norm_toLp_snd 2 V _ _
  refine ⟨h1 h.volume_le, h1 h.volume_ge, h2, fun {u} x hu => ?_, fun {u} x hu => ?_⟩
  · have h5 := h.norm_sub_le (0, x) (isSmooth_comp_snd hu)
    rwa [gradient_comp_snd hu, gradient_comp_snd (h2.2 hu), h3, h4] at h5
  · have h5 := h.norm_sub_ge (0, x) (isSmooth_comp_snd hu)
    rwa [gradient_comp_snd hu, gradient_comp_snd (h2.2 hu), h3, h4] at h5

end FurtherProofs.InstantonKnot.MetricBundle.IsNear

/-
Volumes of cone manifolds with isometric smooth parts.
-/
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Volumes and the singular set

The singular set of a cone manifold is locally a geodesic, so it has no volume; hence a map that
is injective and locally isometric on the smooth part bounds the volume from above.

## Main results

* `Hyperbolic.Branched.measure_sing_eq_zero`.
* `Hyperbolic.Branched.hausdorffVolume_le_of_injOn`.
-/

open Set Metric MeasureTheory Topology Hyperbolic.ConeModel
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.Branched

/-- **The singular set has no volume.** -/
theorem measure_sing_eq_zero {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {S : Set Y} {α : Y → ℝ}
    (h : ∀ y ∈ S, HasConeChart Y S (α y) y) : (μHE[3] : Measure Y) S = 0 := by
  refine measure_null_of_locally_null S fun y hy => ?_
  obtain ⟨ε, hε, ψ, h1, h2, -⟩ := h y hy
  refine ⟨S ∩ ball y ε, inter_mem_nhdsWithin S (ball_mem_nhds y hε), ?_⟩
  set T := S ∩ ball y ε with hT
  have hiso : Isometry fun a : T => (ψ a.1).2 := Isometry.of_dist_eq fun a b => by
    have ea : ψ a.1 = ((0 : ℂ), (ψ a.1).2) := Prod.ext ((h1 _ a.2.2).2 a.2.1) rfl
    have eb : ψ b.1 = ((0 : ℂ), (ψ b.1).2) := Prod.ext ((h1 _ b.2.2).2 b.2.1) rfl
    show dist (ψ a.1).2 (ψ b.1).2 = dist a.1 b.1
    rw [← h2 _ a.2.2 _ b.2.2, ea, eb, rawDist_axis, Real.dist_eq]
  have hd : dimH T < ((3 : ℝ≥0) : ℝ≥0∞) := by
    have e1 : dimH T = dimH (univ : Set T) := by
      conv_lhs => rw [← Subtype.range_coe (s := T), ← image_univ]
      exact isometry_subtype_coe.dimH_image univ
    rw [e1, ← hiso.dimH_image]
    refine (dimH_mono (subset_univ _)).trans_lt ?_
    rw [Real.dimH_univ]
    norm_num
  have h3 : μH[((3 : ℕ) : ℝ)] T = 0 := by simpa using hausdorffMeasure_of_dimH_lt hd
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, h3, smul_zero]

/-- **Comparison of volumes**: a map that is injective and locally isometric off a null set. -/
theorem hausdorffVolume_le_of_injOn {Y₀ Y : Type*} [MetricSpace Y₀] [SecondCountableTopology Y₀]
    [MeasurableSpace Y₀] [BorelSpace Y₀] [MetricSpace Y] {U : Set Y₀} (f : Y₀ → Y)
    (hinj : InjOn f U)
    (hf : ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧
      (∀ p ∈ ball x r, ∀ q ∈ ball x r, dist (f p) (f q) = dist p q) ∧
        f '' ball x r = ball (f x) r)
    (hnull : (μHE[3] : Measure Y₀) Uᶜ = 0) : hausdorffVolume 3 Y₀ ≤ hausdorffVolume 3 Y := by
  have hU : IsOpen U := Metric.isOpen_iff.2 fun x hx =>
    let ⟨r, hr, hsub, _⟩ := hf x hx
    ⟨r, hr, hsub⟩
  let φ : U → f '' U := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have hφ : ∀ x : U, ∃ r > 0, (∀ p ∈ ball x r, ∀ q ∈ ball x r, dist (φ p) (φ q) = dist p q) ∧
      φ '' ball x r = ball (φ x) r := fun x => by
    obtain ⟨r, hr, hsub, hd, himg⟩ := hf x x.2
    refine ⟨r, hr, fun p hp q hq => hd p hp q hq, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      show dist (f p) (f x) < r
      rw [hd p hp x (mem_ball_self hr)]
      exact hp
    · intro z hz
      obtain ⟨p, hp, hpz⟩ := (himg ▸ (show z.1 ∈ ball (f x) r from hz) : z.1 ∈ f '' ball (x : Y₀) r)
      exact ⟨⟨p, hsub hp⟩, hp, Subtype.ext hpz⟩
  have hu : φ '' univ = univ := eq_univ_of_forall fun z => by
    obtain ⟨p, hp, hpz⟩ := z.2
    exact ⟨⟨p, hp⟩, trivial, Subtype.ext hpz⟩
  have h := hausdorffVolume_eq_of_locally_isometric 3 φ hφ MeasurableSet.univ
    (fun p _ q _ e => Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val e))) hu
  have h1 : (μHE[3] : Measure U) univ = (μHE[3] : Measure Y₀) univ := by
    have e := (isometry_subtype_coe : Isometry (Subtype.val : U → Y₀))
      |>.euclideanHausdorffMeasure_image (d := 3) univ
    rw [image_univ, Subtype.range_coe] at e
    rw [← e, ← measure_add_measure_compl hU.measurableSet, hnull, add_zero]
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  rw [hausdorffVolume_eq 3 Y₀, ← h1, ← h, hausdorffVolume_eq 3 Y, hausdorffVolume_eq 3 (f '' U)]
  have e := (isometry_subtype_coe : Isometry (Subtype.val : f '' U → Y))
    |>.euclideanHausdorffMeasure_image (d := 3) univ
  rw [← e]
  exact measure_mono (subset_univ _)

end Hyperbolic.Branched

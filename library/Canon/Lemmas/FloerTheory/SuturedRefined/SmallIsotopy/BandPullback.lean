/-
Bands inside an open part of a surface, read on the part.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Sublevels
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Bands read on an open part

Bands of a surface that keep in an open part which sits smoothly in it are carried back to the
part: on the strip a band at half height is followed by the inverse of the inclusion, and outside
the height is cut off, so that the map stays smooth everywhere.  A small wave in the given bands
is the image of the wave of twice the size in the new ones.

## Main results

* `FarFloer.Sutured.exists_bandLift`: the bands.
* `FarFloer.Sutured.circleSet_bandCurve_lift`: the waves.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve wave)
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- The bands `G'` of an open part are the bands `G` at half height. -/
def IsBandLift (ι : OpenPartialHomeomorph X Y) {n : ℕ} (G : Fin n → ℝ × ℝ → Y)
    (G' : Fin n → ℝ × ℝ → X) : Prop :=
  IsBandFamily ∅ G' ∧
    ∀ i θ y, |y| ≤ 1 → G' i (θ, y) ∈ ι.source ∧ ι (G' i (θ, y)) = G i (θ, y / 2)

/-- **Bands read on an open part.** -/
theorem exists_bandLift [RiemannSurface Y] (ι : OpenPartialHomeomorph X Y)
    (hι : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι ι.source)
    (hι' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι.symm ι.target) {n : ℕ} {K : Set Y}
    {G : Fin n → ℝ × ℝ → Y} (hG : IsBandFamily K G) (hK : ι.targetᶜ ⊆ K) :
    ∃ G', IsBandLift ι G G' := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  set φ : ℝ → ℝ := fun y => y / 2 * b y
  have hφ : ContDiff ℝ ∞ φ := (contDiff_id.div_const 2).mul b.contDiff
  have hφlin : ∀ y, |y| ≤ 1 → φ y = y / 2 := fun y hy => by
    simp only [φ, b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), mul_one]
  have hφlt : ∀ y, |φ y| < 1 := fun y => by
    rcases le_or_gt (3 / 2) |y| with h | h
    · simp [φ, b.zero_of_le_dist (show (3 / 2 : ℝ) ≤ dist y 0 by rwa [Real.dist_0_eq_abs])]
    · rw [abs_mul, abs_div, abs_two, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_right (by positivity) b.le_one).trans_lt (by linarith)
  have hmem : ∀ i θ y, G i (θ, φ y) ∈ ι.target := fun i θ y =>
    not_not.1 fun h => hG.notMem i (θ, φ y) (hφlt y) (hK h)
  have hGh : IsBandFamily K fun i (p : ℝ × ℝ) => G i (p.1, (0 : ℝ) + 1 / 2 * p.2) :=
    FarFloer.Signs.isBandFamily_shear hG (fun _ => contDiff_const) (fun _ => contDiff_const)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by norm_num) fun _ _ y hy => by
        rw [zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [abs_nonneg y]
  have hhalf : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 →
      G i (p.1, φ p.2) = G i (p.1, (0 : ℝ) + 1 / 2 * p.2) := fun i p hp => by
    rw [hφlin _ hp, zero_add, div_eq_inv_mul, one_div]
  refine ⟨fun i p => ι.symm (G i (p.1, φ p.2)),
    ⟨fun i => ⟨?_, fun θ y => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩,
      fun i j p q hp hq h => ?_, fun _ _ _ => notMem_empty _⟩, fun i θ y hy => ⟨?_, ?_⟩⟩
  · exact hι'.comp_contMDiff
      ((hG.isBand i).contMDiff.comp (contDiff_fst.prodMk (hφ.comp contDiff_snd)).contMDiff)
      fun p => hmem i p.1 p.2
  · simp only [(hG.isBand i).periodic]
  · have hy : G i (p.1, (0 : ℝ) + 1 / 2 * p.2) ∈ ι.target := hhalf i p hp.le ▸ hmem i p.1 p.2
    let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y X ∞ :=
      { toPartialEquiv := ι.symm.toPartialEquiv
        open_source := ι.open_target
        open_target := ι.open_source
        contMDiffOn_toFun := hι'
        contMDiffOn_invFun := hι }
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) X ((hGh.isBand i).isLocalDiffeomorphAt p hp)
        (PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ hy)) ?_
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp] with q hq
    show ι.symm _ = ι.symm _
    rw [hhalf i q hq.le]
  · have h' := ι.symm.injOn (hmem i _ _) (hmem i _ _) h
    rw [hhalf i p hp.le, hhalf i q hq.le] at h'
    exact (hGh.isBand i).injective p q hp hq h'
  · have h' := ι.symm.injOn (hmem i _ _) (hmem j _ _) h
    exact hG.eq_of_apply_eq i j _ _ (hφlt p.2) (hφlt q.2) h'
  · exact ι.map_target (hmem i θ y)
  · show ι (ι.symm _) = _
    rw [ι.right_inv (hmem i θ y), hφlin y hy]

/-- The small waves in the given bands are the images of the waves of twice the size. -/
theorem circleSet_bandCurve_lift {ι : OpenPartialHomeomorph X Y} {n : ℕ} {K : Set Y}
    {G : Fin n → ℝ × ℝ → Y} {G' : Fin n → ℝ × ℝ → X} (hG : IsBandFamily K G)
    (hG' : IsBandLift ι G G') {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 2) :
    circleSet (bandCurve G' ((2 : ℝ) • v)) ⊆ ι.source ∧
      ι '' circleSet (bandCurve G' ((2 : ℝ) • v)) = circleSet (bandCurve G v) := by
  have h2 : ∀ t, wave ((2 : ℝ) • v) t = 2 * wave v t := fun t => by
    simp [wave]
    ring
  have hle : ∀ t, |wave ((2 : ℝ) • v) t| ≤ 1 := fun t => by
    rw [h2, abs_mul, abs_two]
    linarith [FloerAnalysis.Isotopy.abs_wave_le v t]
  refine ⟨iUnion_subset fun i => ?_, ?_⟩
  · rw [hG'.1.range_bandCurve]
    exact range_subset_iff.2 fun t => (hG'.2 i t _ (hle t)).1
  · simp only [circleSet, image_iUnion, hG'.1.range_bandCurve, hG.range_bandCurve, ← range_comp]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    rw [comp_apply, (hG'.2 i t _ (hle t)).2, h2, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

end FarFloer.Sutured

end

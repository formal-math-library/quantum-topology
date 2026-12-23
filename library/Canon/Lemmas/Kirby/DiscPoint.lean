/-
The closed disc as a hemisphere, and its points given by vectors.
-/
import Canon.Lemmas.Knot.GreatCircleDisc

/-!
# The closed disc and its points

The disc of `S² × D²`: the closed upper half of the 2-sphere, seen in the plane by stereographic
projection.

## Main results

* `Kirby.UnknotZeroTrace.val_toDisc`, `Kirby.UnknotZeroTrace.contMDiffWithinAt_toDisc_comp`: a
  vector of norm at most one gives a point of the disc, smoothly.
* `Kirby.UnknotZeroTrace.disc`: the discriminant of the coordinates of the ball in `S² × D²`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module

noncomputable section

namespace Kirby.UnknotZeroTrace

/-- `ℝ⁴`, the space of the ball. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- `ℝ³`, the space of the 2-sphere. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `ℝ²`, the space of the disc. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

open SeifertSurface.Hemisphere SeifertSurface.GreatCircleDisc in
/-- The disc: the closed upper half of the 2-sphere, seen in the plane by stereographic
projection. -/
def Disc : Type := hemi

namespace Disc

open SeifertSurface.Hemisphere SeifertSurface.GreatCircleDisc

instance : TopologicalSpace Disc := inferInstanceAs (TopologicalSpace Hemi)

instance : T2Space Disc := inferInstanceAs (T2Space Hemi)

instance : CompactSpace Disc := hemiCompactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) Disc := hemiChartedSpace

instance : IsManifold (𝓡∂ 2) ∞ Disc := hemiIsManifold

/-- The point of the plane underlying a point of the disc. -/
def val (x : Disc) : EuclideanSpace ℝ (Fin 2) := planeProj (Subtype.val x).1

/-- A point of the disc is determined by its point of the plane. -/
theorem ext {x y : Disc} (h : x.val = y.val) : x = y := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [← planeLift_planeProj x, ← planeLift_planeProj y]
  exact congrArg planeLift h

/-- The squared norm of the plane point, in the height of the point on the sphere. -/
theorem norm_val_sq (x : Disc) :
    ‖x.val‖ ^ 2 = (1 - (Subtype.val x).1 2) / (1 + (Subtype.val x).1 2) := by
  have hd : 1 + (Subtype.val x).1 2 ≠ 0 := (denom_hemi_pos x).ne'
  have hn := norm_sq_E4 (Subtype.val x).1
  rw [norm_eq_of_mem_sphere (Subtype.val x), (Subtype.property x).1] at hn
  rw [val, norm_sq_E2]
  simp [planeProj]
  field_simp
  linear_combination -hn

/-- The plane points of the disc have norm at most one. -/
theorem norm_val_le (x : Disc) : ‖x.val‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_val_sq, div_le_one (denom_hemi_pos x)]
  linarith [(Subtype.property x).2]

/-- The projection to the plane is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ val :=
  contMDiff_planeProj

/-- The projection to the plane is continuous. -/
theorem continuous_val : Continuous val := contMDiff_val.continuous

/-- The orientation of the disc taken from the plane. -/
def orientation : Manifold.Orientation (𝓡∂ 2) Disc := hemiOrientation

/-- The projection to the plane is an embedding. -/
theorem isEmbedding_val : Topology.IsEmbedding val :=
  (continuous_val.isClosedEmbedding fun _ _ h => Disc.ext h).isEmbedding

/-- The stereographic projection undoes the lift. -/
theorem planeProj_planeLift (u : EuclideanSpace ℝ (Fin 2)) : planeProj (planeLift u) = u := by
  have hn : (1 + ‖u‖ ^ 2) ≠ 0 := by positivity
  have h2 : 1 + planeLift u 2 = 2 / (1 + ‖u‖ ^ 2) := by
    simp [planeLift]; field_simp; ring
  unfold planeProj
  rw [h2]
  ext i
  fin_cases i <;> simp [planeLift] <;> field_simp

/-- The point of the disc over a point of the plane of norm at most one. -/
def mk (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1) : Disc :=
  ⟨⟨planeLift v, by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        norm_sq_E4]
      have hn := norm_sq_E2 v
      simp [planeLift]
      field_simp
      linear_combination -4 * hn⟩,
    by simp [planeLift], by
      simp [planeLift]
      have hn := pow_le_one₀ (n := 2) (norm_nonneg v) hv
      positivity⟩

/-- The point built over `v` projects to `v`. -/
theorem val_mk (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1) : (mk v hv).val = v :=
  planeProj_planeLift v

/-- The boundary of the disc lies over the unit circle. -/
theorem norm_val_eq_one_iff (x : Disc) : ‖x.val‖ = 1 ↔ x ∈ (𝓡∂ 2).boundary Disc := by
  rw [show (𝓡∂ 2).boundary Disc = {p : Disc | (Subtype.val p).1 2 = 0} from boundary_hemi,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_val_sq,
    div_eq_one_iff_eq (denom_hemi_pos x).ne', mem_ofPred_eq]
  constructor <;> intro h <;> linarith

end Disc

/-- The point of the closed disc given by a vector, the centre for the vectors outside it. -/
def toDisc (v : R2) : Disc :=
  if h : ‖v‖ ≤ 1 then Disc.mk v h else Disc.mk 0 (by simp)

/-- A vector of norm at most one is the projection of its disc point. -/
theorem val_toDisc {v : R2} (h : ‖v‖ ≤ 1) : (toDisc v).val = v := by
  rw [toDisc, dif_pos h, Disc.val_mk]

/-- A smooth map into the closed unit disc is smooth as a map into `Disc`. -/
theorem contMDiffWithinAt_toDisc_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → R2} {s : Set V} {p : V} (hf : ContDiffAt ℝ ∞ f p) (hs : ∀ q ∈ s, ‖f q‖ ≤ 1)
    (hp : p ∈ s) : ContMDiffWithinAt 𝓘(ℝ, V) (𝓡∂ 2) ∞ (fun q => toDisc (f q)) s p := by
  have hval : ∀ q ∈ s, (toDisc (f q)).val = f q := fun q hq => val_toDisc (hs q hq)
  set b := SeifertSurface.Hemisphere.idx (toDisc (f p))
  have hlift : ∀ q ∈ s, (Subtype.val (toDisc (f q))).1 =
      SeifertSurface.GreatCircleDisc.planeLift (f q) := fun q hq => by
    rw [toDisc, dif_pos (hs q hq)]
    rfl
  have hne : SeifertSurface.GreatCircleDisc.planeLift (f p) ≠ SeifertSurface.Hemisphere.pole b := by
    rw [← hlift p hp]
    exact SeifertSurface.Hemisphere.ne_pole_idx (toDisc (f p))
  have hsrc : toDisc (f p) ∈ (chartAt (EuclideanHalfSpace 2) (toDisc (f p))).source :=
    mem_chart_source _ _
  refine (contMDiffWithinAt_iff_target_of_mem_maximalAtlas (f := fun q => toDisc (f q))
    (IsManifold.chart_mem_maximalAtlas _) hsrc).2
    ⟨Disc.isEmbedding_val.isInducing.continuousWithinAt_iff.2
      (hf.continuousAt.continuousWithinAt.congr hval (hval p hp)), ?_⟩
  have hd : 1 - SeifertSurface.Hemisphere.sg b *
      SeifertSurface.GreatCircleDisc.planeLift (f p) 0 ≠ 0 := by
    rw [← hlift p hp] at hne ⊢
    exact (SeifertSurface.Hemisphere.denom_pos b
      (norm_eq_of_mem_sphere (Subtype.val (toDisc (f p))))
      (Subtype.property (toDisc (f p))).1 hne).ne'
  have hsm : ContDiffAt ℝ ∞ (fun q : V => SeifertSurface.Hemisphere.phi b
      (SeifertSurface.GreatCircleDisc.planeLift (f q))) p :=
    ContDiffAt.comp (g := SeifertSurface.Hemisphere.phi b)
      (f := fun q => SeifertSurface.GreatCircleDisc.planeLift (f q)) p
      (SeifertSurface.Hemisphere.contDiffAt_phi b hd)
      (SeifertSurface.GreatCircleDisc.contDiff_planeLift.contDiffAt.comp p hf)
  refine hsm.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    modelWithCornersEuclideanHalfSpace_toFun]
  rw [← hlift q hq]
  rfl

/-- `S² × D²`. -/
abbrev Space : Type := sphere (0 : R3) 1 × Disc

/-- The square modulus of the first complex coordinate. -/
def fstSq (p : R4) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- The square modulus of the second complex coordinate. -/
def sndSq (p : R4) : ℝ := p 2 ^ 2 + p 3 ^ 2

/-- The discriminant of the quadratic equation for `|u|²`. -/
def disc (p : R4) : ℝ := (2 + fstSq p - sndSq p) ^ 2 - 8 * fstSq p

end Kirby.UnknotZeroTrace

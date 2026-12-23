/-
Convex parts of the rings in which the two sheets of a neck are glued.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.CoordinatePaths
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.CoreCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PieceCover
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TransportLoops
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TwoLines
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Convex parts of the ring

The two sheets of the product of a circle and a surface of genus two are glued in a ring about each
hole.  Four convex parts cover the ring, one for each direction of the coordinates, and the gluing
map preserves them.  So transports along segments in the ring can be compared in the coordinates of
the two sheets.

## Main definitions

* `FurtherProofs.PropertyP.ringLens`: a convex part of the ring.
* `FurtherProofs.PropertyP.IsUnitDirection`: the four directions.
* `FurtherProofs.PropertyP.ringCorner`: the images of the base point under the reflections.

## Main results

* `FurtherProofs.PropertyP.ringMap_mem_ringLens`: the gluing map preserves the convex parts.
* `FurtherProofs.PropertyP.IsGenusTwoNeck.norm_segmentTransport_sub_le`: segments in the ring.
-/

open scoped ContDiff Quaternion
open Set FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- A convex part of the ring, symmetric in the direction `u`. -/
def ringLens (u : ℂ) : Set (ℝ × ℂ) :=
  {x | 7 / 50 < inner ℝ u x.2 ∧ x.2 ∈ Metric.ball ((25 / 112 : ℝ) • u) (25 / 112)}

theorem ringInversion_eq_inversion (z : ℂ) :
    ringInversion z = EuclideanGeometry.inversion 0 (1 / 4) z := by
  rw [ringInversion, EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero, Complex.normSq_eq_norm_sq, div_pow, div_pow, one_pow]
  congr 1
  rw [div_div, one_div]
  norm_num

theorem norm_fderiv_ringMap_le {x : ℝ × ℂ} (hx : 7 / 50 ≤ ‖x.2‖) : ‖fderiv ℝ ringMap x‖ ≤ 4 := by
  have h0 : x.2 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have h1 := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : ℂ)) (R := 1 / 4) h0
  have h2 : HasFDerivAt ringMap ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (((1 / 4 / dist x.2 0) ^ 2 • ((ℝ ∙ (x.2 - 0))ᗮ.reflection : ℂ →L[ℝ] ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) x := by
    refine hasFDerivAt_fst.prodMk ?_
    rw [show ringInversion = EuclideanGeometry.inversion 0 (1 / 4) from
      funext ringInversion_eq_inversion]
    exact h1.comp x hasFDerivAt_snd
  rw [h2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have h3 : (1 / 4 / dist x.2 0) ^ 2 ≤ 4 := by
    rw [dist_zero_right, div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  refine max_le ((norm_fst_le v).trans (by linarith [norm_nonneg v])) ?_
  show ‖(1 / 4 / dist x.2 0) ^ 2 • (ℝ ∙ (x.2 - 0))ᗮ.reflection v.2‖ ≤ 4 * ‖v‖
  rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul h3 (norm_snd_le v) (norm_nonneg _) (by norm_num)

theorem isOpen_ringLens (u : ℂ) : IsOpen (ringLens u) :=
  ((isOpen_Ioi (a := (7 / 50 : ℝ))).preimage
    ((innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).continuous).inter
      (Metric.isOpen_ball.preimage continuous_snd)

theorem convex_ringLens (u : ℂ) : Convex ℝ (ringLens u) := by
  refine Convex.inter ?_ ((convex_ball _ _).linear_preimage (LinearMap.snd ℝ ℝ ℂ))
  exact (convex_Ioi (7 / 50 : ℝ)).linear_preimage
    (((innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).toLinearMap)

theorem mem_ringLens_iff {u : ℂ} (hu : ‖u‖ = 1) {x : ℝ × ℂ} : x ∈ ringLens u ↔
    7 / 50 < inner ℝ u x.2 ∧ 56 / 25 * Complex.normSq x.2 < inner ℝ u x.2 := by
  have h : ‖x.2 - (25 / 112 : ℝ) • u‖ ^ 2 =
      Complex.normSq x.2 - 25 / 56 * inner ℝ u x.2 + (25 / 112) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, hu,
      Complex.normSq_eq_norm_sq, Real.norm_of_nonneg (by norm_num)]
    ring
  refine and_congr_right fun _ => ?_
  rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), h]
  constructor <;> intro h1 <;> linarith

/-- The gluing map preserves the convex parts of the ring. -/
theorem ringMap_mem_ringLens {u : ℂ} (hu : ‖u‖ = 1) {x : ℝ × ℂ} (hx : x ∈ ringLens u) :
    ringMap x ∈ ringLens u := by
  rw [mem_ringLens_iff hu] at hx ⊢
  have h0 : 0 < Complex.normSq x.2 := by
    rw [Complex.normSq_pos]
    rintro h
    rw [h, inner_zero_right] at hx
    linarith [hx.1]
  have h1 : inner ℝ u (ringMap x).2 = (16 * Complex.normSq x.2)⁻¹ * inner ℝ u x.2 :=
    inner_smul_right _ _ _
  have h2 : Complex.normSq (ringMap x).2 = (16 * Complex.normSq x.2)⁻¹ ^ 2 * Complex.normSq x.2 :=
    normSq_ringInversion
  rw [h1, h2]
  have h3 : 0 < 16 * Complex.normSq x.2 := by positivity
  constructor
  · rw [inv_mul_eq_div, lt_div_iff₀ h3]
    linarith [hx.2]
  · rw [show 56 / 25 * ((16 * Complex.normSq x.2)⁻¹ ^ 2 * Complex.normSq x.2) =
      (16 * Complex.normSq x.2)⁻¹ * (7 / 50) by field_simp; norm_num]
    exact mul_lt_mul_of_pos_left hx.1 (by positivity)

theorem ringLens_subset {u : ℂ} (hu : ‖u‖ = 1) {x : ℝ × ℂ} (hx : x ∈ ringLens u) :
    7 / 50 ≤ ‖x.2‖ := by
  have h := (real_inner_le_norm u x.2).trans_eq (by rw [hu, one_mul])
  exact hx.1.le.trans h

/-- The four directions of the coordinates. -/
def IsUnitDirection (u : ℂ) : Prop :=
  ‖u‖ = 1 ∧ ∀ z : ℂ, inner ℝ u z ≤ max |z.re| |z.im|

theorem ringLens_subset_gluingRing {u : ℂ} (hu : IsUnitDirection u) {x : ℝ × ℂ}
    (hx : x ∈ ringLens u) : x.2 ∈ gluingRing := by
  rw [mem_ringLens_iff hu.1] at hx
  have h := hu.2 x.2
  have h0 := Complex.normSq_nonneg x.2
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem ringLens_subset_coreSheet {u : ℂ} (hu : IsUnitDirection u) : ringLens u ⊆ coreSheet := by
  intro x hx m n
  have h1 := max_lt_iff.1 (max_lt_of_mem_gluingRing (ringLens_subset_gluingRing hu hx))
  have key : ∀ {r : ℝ} {m : ℤ}, |r| < 1 / 2 → m ≠ 0 → 7 / 50 < |r - m| := fun {r m} hr hm => by
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h2 := abs_sub_abs_le_abs_sub (m : ℝ) r
    rw [abs_sub_comm] at h2
    linarith
  rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa using lt_max_iff.1 (hx.1.trans_le (hu.2 x.2))
    · exact Or.inr (key h1.2 hn)
  · exact Or.inl (key h1.1 hm)

section Ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {A : ι → N → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {δ : ℝ}

/-- **Segments in the ring** in the coordinates of the two sheets. -/
theorem IsGenusTwoNeck.norm_segmentTransport_sub_le (hN : IsGenusTwoNeck I d d' up low)
    (hα : IsConnectionOn (formPullback he low A) sheet) (hδ0 : 0 ≤ δ) (hδ : ∀ x ∈ coreSheet, ∀ v w,
      ‖formCurvature (formPullback he low A) x v w‖ ≤ δ * ‖v‖ * ‖w‖) {u : ℂ}
    (hu : IsUnitDirection u) {x y : ℝ × ℂ} (hx : x ∈ ringLens u) (hy : y ∈ ringLens u) :
    ‖segmentTransport (formPullback he up A) x y -
      segmentTransport (formPullback he low A) (ringMap x) (ringMap y)‖ ≤
        δ * (4 * ‖y - x‖) ^ 2 :=
  norm_segmentTransport_sub_le_of_comp
    (hα.mono ((ringLens_subset_coreSheet hu).trans coreSheet_subset)) (isOpen_ringLens u)
    (convex_ringLens u) hδ0 (fun x hx => hδ x (ringLens_subset_coreSheet hu hx)) (isOpen_ringLens u)
    (convex_ringLens u)
    (fun _ hx => (contDiffAt_ringMap (ringLens_subset_gluingRing hu hx)).contDiffWithinAt)
    (fun _ hx => ringMap_mem_ringLens hu.1 hx)
    (fun _ hx => hN.formPullback_up he A (ringLens_subset_gluingRing hu hx))
    (fun _ hx => norm_fderiv_ringMap_le (ringLens_subset hu.1 hx)) hx hy

end Ring

theorem inner_eq_re_add_im (u z : ℂ) : inner ℝ u z = u.re * z.re + u.im * z.im := by
  rw [Complex.inner]
  simp
  ring

theorem isUnitDirection_one : IsUnitDirection 1 :=
  ⟨by simp, fun z => by simpa [inner_eq_re_add_im] using Or.inl (le_abs_self z.re)⟩

theorem isUnitDirection_neg_one : IsUnitDirection (-1) :=
  ⟨by simp, fun z => by simpa [inner_eq_re_add_im] using Or.inl (neg_le_abs z.re)⟩

theorem isUnitDirection_I : IsUnitDirection Complex.I :=
  ⟨by simp, fun z => by simpa [inner_eq_re_add_im] using Or.inr (le_abs_self z.im)⟩

theorem isUnitDirection_neg_I : IsUnitDirection (-Complex.I) :=
  ⟨by simp, fun z => by simpa [inner_eq_re_add_im] using Or.inr (neg_le_abs z.im)⟩

/-- The translates of the base point by the symmetries of the ring. -/
def ringCorner (a b : ℝ) : ℝ × ℂ := (0, ⟨a * (3 / 20), b * (1 / 5)⟩)

theorem ringMap_ringCorner {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    ringMap (ringCorner a b) = ringCorner a b := by
  have h : (16 * Complex.normSq (ringCorner a b).2)⁻¹ = 1 := by
    have h1 : Complex.normSq (ringCorner a b).2 = a ^ 2 * (3 / 20) ^ 2 + b ^ 2 * (1 / 5) ^ 2 := by
      rw [ringCorner, Complex.normSq_apply]
      ring
    rw [h1, ha, hb]
    norm_num
  rw [ringMap, ringInversion, h, one_smul]

end FurtherProofs.PropertyP

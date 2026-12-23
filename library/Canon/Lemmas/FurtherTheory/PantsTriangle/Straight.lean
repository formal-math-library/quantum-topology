/-
The straight triangle bounds a convex disc in the pair of pants.
-/
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Surface.Curve
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The disc bounded by the straight triangle

The three segments between the lowest points of the boundary circles of the standard pair of pants
are the frontier of the plane triangle with these corners, which lies below the holes.

## Main results

* `FurtherTheory.PantsTriangle.exists_convex`.
* `FurtherTheory.PantsTriangle.boundsDisk_standardSeams`.
-/

open Metric Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory.PantsTriangle

/-- A point of a segment in coordinates. -/
theorem mem_segment_iff {p q z : ℂ} : z ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    z.re = p.re + t * (q.re - p.re) ∧ z.im = p.im + t * (q.im - p.im) := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨t, h0, h1, ?_, ?_⟩ <;> simp [AffineMap.lineMap_apply_module] <;> ring
  · rintro ⟨t, h0, h1, h2, h3⟩
    refine ⟨t, ⟨h0, h1⟩, Complex.ext ?_ ?_⟩ <;>
      simp [AffineMap.lineMap_apply_module, h2, h3] <;> ring

/-- The linear function with coefficients `a`, `b` and `c`. -/
def form (a b c : ℝ) (z : ℂ) : ℝ :=
  a * z.re + b * z.im + c

theorem continuous_form (a b c : ℝ) : Continuous (form a b c) := by
  unfold form
  fun_prop

theorem convex_form (a b c : ℝ) : Convex ℝ {z | 0 ≤ form a b c z} := by
  intro z (hz : 0 ≤ form a b c z) w (hw : 0 ≤ form a b c w) s t hs ht hst
  have : form a b c (s • z + t • w) = s * form a b c z + t * form a b c w := by
    simp only [form, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    linear_combination (-c) * hst
  show 0 ≤ form a b c (s • z + t • w)
  rw [this]
  positivity

/-- On a subset of a half plane the linear function vanishes in no interior point. -/
theorem form_ne_zero {a b c : ℝ} (h : 0 < a ^ 2 + b ^ 2) {K : Set ℂ}
    (hK : K ⊆ {z | 0 ≤ form a b c z}) {z : ℂ} (hz : z ∈ interior K) : form a b c z ≠ 0 := by
  intro h0
  have hc : Continuous fun t : ℝ => z - t * (a + b * Complex.I) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in nhds 0, z - t * (a + b * Complex.I) ∈ interior K :=
    hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by simpa using hz))
  obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h2 := hK (interior_subset ht)
  have h3 : form a b c (z - t * (a + b * Complex.I)) = form a b c z - t * (a ^ 2 + b ^ 2) := by
    simp [form]
    ring
  rw [mem_ofPred_eq, h3, h0] at h2
  have := mul_pos ht0 h
  linarith

/-- **The straight triangle bounds a convex disc.** -/
theorem exists_convex : ∃ K ⊆ holedDisc 2 pantsHoles, Convex ℝ K ∧ IsCompact K ∧
    frontier K = ⋃₀ standardSeams := by
  have hl : leftPoint.re = -1 ∧ leftPoint.im = -1 / 2 := by
    constructor <;> norm_num [leftPoint]
  have hr : rightPoint.re = 1 ∧ rightPoint.im = -1 / 2 := by
    constructor <;> norm_num [rightPoint]
  have ho : outerPoint.re = 0 ∧ outerPoint.im = -2 := by
    constructor <;> norm_num [outerPoint]
  set K : Set ℂ := {z | 0 ≤ form 0 (-2) (-1) z} ∩
    ({z | 0 ≤ form 3 2 4 z} ∩ {z | 0 ≤ form (-3) 2 4 z}) with hK
  have hmem : ∀ {z : ℂ}, z ∈ K ↔ z.im ≤ -1 / 2 ∧ 0 ≤ 3 * z.re + 2 * z.im + 4 ∧
      0 ≤ -3 * z.re + 2 * z.im + 4 := by
    intro z
    simp only [hK, form, mem_inter_iff, mem_ofPred_eq]
    refine and_congr_left' ⟨fun h => ?_, fun h => ?_⟩ <;> linarith
  have hclosed : IsClosed K := by
    refine (isClosed_le continuous_const (continuous_form _ _ _)).inter
      ((isClosed_le continuous_const (continuous_form _ _ _)).inter
        (isClosed_le continuous_const (continuous_form _ _ _)))
  have hnorm : K ⊆ closedBall 0 2 := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hmem.1 hz
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) two_pos.le, Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith
  have hcK : Convex ℝ K :=
    (convex_form _ _ _).inter ((convex_form _ _ _).inter (convex_form _ _ _))
  refine ⟨K, fun z hz => ⟨hnorm hz, fun h => ?_⟩, hcK,
    (isCompact_closedBall 0 2).of_isClosed_subset hclosed hnorm, ?_⟩
  · simp only [pantsHoles, mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton] at h
    obtain ⟨a, ha, h⟩ := h
    rw [mem_ball, dist_eq_norm] at h
    have h1 := (Complex.abs_im_le_norm (z - a)).trans_lt h
    have h2 : (z - a).im = z.im := by rcases ha with rfl | rfl <;> simp
    rw [h2, abs_lt] at h1
    linarith [(hmem.1 hz).1]
  · have hseg : ∀ {p q z : ℂ} {a b c : ℝ}, 0 < a ^ 2 + b ^ 2 → K ⊆ {z | 0 ≤ form a b c z} →
        form a b c p = 0 → form a b c q = 0 → p ∈ K → q ∈ K → z ∈ segment ℝ p q →
          z ∈ K \ interior K := by
      intro p q z a b c h0 hKf hp hq hpK hqK hz
      refine ⟨hcK.segment_subset hpK hqK hz, fun hzi => form_ne_zero h0 hKf hzi ?_⟩
      obtain ⟨t, -, -, h1, h2⟩ := mem_segment_iff.1 hz
      simp only [form] at hp hq ⊢
      rw [h1, h2]
      linear_combination (1 - t) * hp + t * hq
    have hle : ∀ a b c, {z | 0 < form a b c z} ⊆ {z | 0 ≤ form a b c z} := fun a b c z hz =>
      (show 0 < form a b c z from hz).le
    rw [hclosed.frontier_eq]
    ext z
    simp only [standardSeams, sUnion_insert, sUnion_singleton, mem_union]
    constructor
    · rintro ⟨hz, hzi⟩
      obtain ⟨h1, h2, h3⟩ := hmem.1 hz
      by_contra hne
      simp only [not_or, mem_segment_iff, hl, hr, ho, not_exists, not_and] at hne
      obtain ⟨hne1, hne2, hne3⟩ := hne
      refine hzi (interior_maximal (s := K) (t := {z | 0 < form 0 (-2) (-1) z} ∩
        ({z | 0 < form 3 2 4 z} ∩ {z | 0 < form (-3) 2 4 z})) (inter_subset_inter
          (hle _ _ _) (inter_subset_inter (hle _ _ _) (hle _ _ _))) ?_ ⟨?_, ?_, ?_⟩)
      · exact (isOpen_lt continuous_const (continuous_form _ _ _)).inter
          ((isOpen_lt continuous_const (continuous_form _ _ _)).inter
            (isOpen_lt continuous_const (continuous_form _ _ _)))
      · refine lt_of_le_of_ne (show 0 ≤ form _ _ _ z from hz.1) fun h =>
          hne1 ((z.re + 1) / 2) ?_ ?_ ?_ ?_ <;> simp only [form] at h <;> linarith
      · refine lt_of_le_of_ne (show 0 ≤ form _ _ _ z from hz.2.1) fun h =>
          hne2 (z.re + 1) ?_ ?_ ?_ ?_ <;> simp only [form] at h <;> linarith
      · refine lt_of_le_of_ne (show 0 ≤ form _ _ _ z from hz.2.2) fun h =>
          hne3 (1 - z.re) ?_ ?_ ?_ ?_ <;> simp only [form] at h <;> linarith
    · have hlK : leftPoint ∈ K := hmem.2 (by rw [hl.1, hl.2]; norm_num)
      have hrK : rightPoint ∈ K := hmem.2 (by rw [hr.1, hr.2]; norm_num)
      have hoK : outerPoint ∈ K := hmem.2 (by rw [ho.1, ho.2]; norm_num)
      rintro (hz | hz | hz)
      · exact hseg (by norm_num) (fun w hw => hw.1) (by rw [form, hl.2]; norm_num)
          (by rw [form, hr.2]; norm_num) hlK hrK hz
      · exact hseg (by norm_num) (fun w hw => hw.2.1) (by rw [form, hl.1, hl.2]; norm_num)
          (by rw [form, ho.1, ho.2]; norm_num) hlK hoK hz
      · exact hseg (by norm_num) (fun w hw => hw.2.2) (by rw [form, hr.1, hr.2]; norm_num)
          (by rw [form, ho.1, ho.2]; norm_num) hrK hoK hz

/-- The centre `-5 i / 4` of the straight triangle lies on none of its edges. -/
theorem notMem_sUnion_standardSeams : (⟨0, -5 / 4⟩ : ℂ) ∉ ⋃₀ standardSeams := by
  simp only [standardSeams, sUnion_insert, sUnion_singleton, mem_union, mem_segment_iff,
    leftPoint, rightPoint, outerPoint]
  rintro (⟨t, -, -, h1, h2⟩ | ⟨t, -, -, h1, h2⟩ | ⟨t, -, -, h1, h2⟩) <;>
    norm_num at h1 h2 <;> linarith

/-- **The straight triangle bounds a disc** in the pair of pants. -/
theorem boundsDisk_standardSeams :
    BoundsDisk (Subtype.val ⁻¹' ⋃₀ standardSeams : Set (holedDisc 2 pantsHoles)) := by
  obtain ⟨K, hK, hcK, hcpt, hf⟩ := exists_convex
  have hne : (interior K).Nonempty := by
    have hsub : ∀ {p q : ℂ}, segment ℝ p q ∈ standardSeams → segment ℝ p q ⊆ K := fun h =>
      (subset_sUnion_of_mem h).trans (hf ▸ hcpt.isClosed.frontier_subset)
    have hl : segment ℝ leftPoint rightPoint ⊆ K := hsub (by simp [standardSeams])
    have ho : segment ℝ leftPoint outerPoint ⊆ K := hsub (by simp [standardSeams])
    have h0 : (⟨0, -5 / 4⟩ : ℂ) ∈ K := by
      refine hcK.segment_subset (hl (midpoint_mem_segment _ _)) (ho (right_mem_segment _ _ _))
        (mem_segment_iff.2 ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩)
      · simp [midpoint_eq_smul_add, leftPoint, rightPoint, outerPoint]
      · simp [midpoint_eq_smul_add, leftPoint, rightPoint, outerPoint]
        norm_num
    refine ⟨⟨0, -5 / 4⟩, by_contra fun h => notMem_sUnion_standardSeams ?_⟩
    rw [← hf, hcpt.isClosed.frontier_eq]
    exact ⟨h0, h⟩
  obtain ⟨h, -, h1, h2⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcK hne hcpt.isBounded
  rw [hcpt.isClosed.closure_eq] at h1
  have hmem : ∀ z : closedBall (0 : ℂ) 1, h.symm z ∈ K := fun z => by
    obtain ⟨w, hw, e⟩ : (z : ℂ) ∈ h '' K := h1.ge z.2
    rwa [← e, h.symm_apply_apply]
  refine ⟨fun z => ⟨h.symm z, hK (hmem z)⟩,
    (h.symm.isEmbedding.comp .subtypeVal).codRestrict _ _, ?_⟩
  ext w
  rw [mem_preimage, ← hf]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ : (z : ℂ) ∈ h '' frontier K := h2.ge (mem_sphere_zero_iff_norm.2 hz)
    show h.symm z ∈ _
    rwa [← e, h.symm_apply_apply]
  · intro hw
    have h3 : h w ∈ sphere (0 : ℂ) 1 := h2 ▸ mem_image_of_mem h hw
    exact ⟨⟨h w, sphere_subset_closedBall h3⟩, mem_sphere_zero_iff_norm.1 h3,
      Subtype.ext (h.symm_apply_apply _)⟩

end FurtherTheory.PantsTriangle

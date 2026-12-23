/-
Cones from the centre of the ball over curves on the sphere.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.SphereCurves
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Topology.RadialExtension

/-!
# Cones over curves on the sphere

The cone over a Jordan curve on the sphere, from the centre of the ball, is a tame disc, and the
cone over an arc is a half disc.  Cones over curves that have a common point meet in the cone over
the common points, so the curves alone tell how such discs meet.

## Main results

* `FurtherTheory.TameDisc.isTame_cone`: the cone over a Jordan curve is a tame disc.
* `FurtherTheory.TameDisc.exists_halfDisc`: the cone over an arc is a half disc.
-/

open Jordan Metric Set Topology

noncomputable section

namespace FurtherTheory.TameDisc

/-- The centre of the ball is in the cone over every curve. -/
theorem mem_cone_of_eq_zero {c : Set Sphere} (hc : c.Nonempty) {x : Ball} (hx : x.1 = 0) :
    x ∈ cone c :=
  let ⟨y, hy⟩ := hc
  ⟨0, left_mem_Icc.2 zero_le_one, y, hy, by rw [hx, zero_smul]⟩

/-- Points of the sphere that lie on one ray from the centre are equal. -/
theorem eq_of_smul_eq {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (h0 : t ≠ 0) {y y' : Sphere}
    (h : t • y.1 = t' • y'.1) : t = t' ∧ y = y' := by
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
    Real.norm_of_nonneg ht, Real.norm_of_nonneg ht'] at hn
  subst hn
  exact ⟨rfl, Subtype.ext (smul_right_injective _ h0 h)⟩

/-- The rim of a cone is the curve. -/
theorem rim_cone (c : Set Sphere) : rim (cone c) = c := by
  ext y
  refine ⟨fun ⟨t, ht, y', hy', h⟩ => ?_, fun hy => ⟨1, right_mem_Icc.2 zero_le_one, y, hy, ?_⟩⟩
  · rw [← one_smul ℝ (ofSphere y).1] at h
    rwa [(eq_of_smul_eq zero_le_one ht.1 one_ne_zero h).2]
  · rw [one_smul, coe_ofSphere]

/-- The cone over a union. -/
theorem cone_union (c c' : Set Sphere) : cone (c ∪ c') = cone c ∪ cone c' := by
  ext x
  constructor
  · rintro ⟨t, ht, y, hy | hy, h⟩
    exacts [Or.inl ⟨t, ht, y, hy, h⟩, Or.inr ⟨t, ht, y, hy, h⟩]
  · rintro (⟨t, ht, y, hy, h⟩ | ⟨t, ht, y, hy, h⟩)
    exacts [⟨t, ht, y, Or.inl hy, h⟩, ⟨t, ht, y, Or.inr hy, h⟩]

/-- The cone over an intersection. -/
theorem cone_inter {c c' : Set Sphere} (h : (c ∩ c').Nonempty) :
    cone (c ∩ c') = cone c ∩ cone c' := by
  ext x
  constructor
  · rintro ⟨t, ht, y, hy, e⟩
    exact ⟨⟨t, ht, y, hy.1, e⟩, ⟨t, ht, y, hy.2, e⟩⟩
  · rintro ⟨⟨t, ht, y, hy, e⟩, ⟨t', ht', y', hy', e'⟩⟩
    rcases eq_or_ne t 0 with rfl | h0
    · exact mem_cone_of_eq_zero h (by rw [e, zero_smul])
    · exact ⟨t, ht, y, ⟨hy, (eq_of_smul_eq ht.1 ht'.1 h0 (e.symm.trans e')).2 ▸ hy'⟩, e⟩

/-- The radial extension of a map of the sphere, along a ray. -/
theorem radialFun_smul (f : Sphere → Sphere) {t : ℝ} (ht : 0 ≤ t) (y : Sphere) :
    Homeomorph.radialFun f (t • y.1) = t • (f y).1 := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul, zero_smul, Homeomorph.radialFun_zero]
  · have hn : ‖t • y.1‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.le]
    have h0 : t • y.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact ht.ne')
    have hy : Homeomorph.unitDir (t • y.1) h0 = y := Subtype.ext (by
      show ‖t • y.1‖⁻¹ • t • y.1 = y.1
      rw [hn, inv_smul_smul₀ ht.ne'])
    rw [Homeomorph.radialFun, dif_neg h0, hn, hy]

/-- The cone over a Jordan curve on the sphere is a tame disc. -/
theorem isTame_cone {c : Set Sphere} (hc : IsJordanCurve c) : IsTame (cone c) := by
  obtain ⟨g, rfl⟩ := exists_homeomorph_image_equator_eq hc
  obtain ⟨γ, -, -, hγ⟩ := hc
  refine ⟨Homeomorph.radialExtensionClosedBall g, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne x.1 0 with h0 | h0
    · refine mem_cone_of_eq_zero (hγ ▸ range_nonempty γ) ?_
      rw [Homeomorph.coe_radialExtensionClosedBall, h0]
      exact Homeomorph.radialFun_zero g
    · refine ⟨‖x.1‖, ⟨norm_nonneg _, mem_closedBall_zero_iff.1 x.2⟩, _,
        mem_image_of_mem g (?_ : Homeomorph.unitDir x.1 h0 ∈ _), dif_neg h0⟩
      show ‖x.1‖⁻¹ * x.1 2 = 0
      rw [show x.1 2 = 0 from hx, mul_zero]
  · rintro x ⟨t, ht, _, ⟨y, hy, rfl⟩, h⟩
    refine ⟨⟨t • y.1, ?_⟩, ?_, Subtype.ext ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg ht.1]
      exact ht.2
    · show t * y.1 2 = 0
      rw [show y.1 2 = 0 from hy, mul_zero]
    · rw [h]
      exact radialFun_smul g ht.1 y

/-- The share of a point of the upper half plane on the half circle, from left to right. -/
def share (z : ℂ) : ℝ := (1 + z.re / ‖z‖) / 2

/-- Shares lie in the unit interval. -/
theorem share_mem (z : ℂ) : share z ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.1 (abs_div z.re ‖z‖ ▸ div_le_one_of_le₀ (by
    rw [abs_norm]; exact Complex.abs_re_le_norm z) (abs_nonneg _))
  exact ⟨by rw [share]; linarith, by rw [share]; linarith⟩

/-- The cone over an arc is a half disc. -/
theorem exists_halfDisc {k : Set Sphere} {a b : Sphere} (hk : IsArc k a b) :
    ∃ K : {z : ℂ // ‖z‖ ≤ 1 ∧ 0 ≤ z.im} → Ball, IsEmbedding K ∧ range K = cone k ∧
      (∀ z, K z ∈ cone {a, b} ↔ z.1.im = 0) ∧ ∀ z, ‖(K z).1‖ = 1 ↔ ‖z.1‖ = 1 := by
  obtain ⟨γ, hγ, hi, rfl, rfl, rfl⟩ := hk
  have hn : ∀ z : ℂ, ‖‖z‖ • (γ (share z)).1‖ = ‖z‖ := fun z => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, norm_norm]
  let K (z : {z : ℂ // ‖z‖ ≤ 1 ∧ 0 ≤ z.im}) : Ball :=
    ⟨‖z.1‖ • (γ (share z)).1, mem_closedBall_zero_iff.2 ((hn z).trans_le z.2.1)⟩
  have hc : Continuous fun z : ℂ => ‖z‖ • (γ (share z)).1 := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, norm_zero, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hn]
      exact tendsto_norm_zero
    · have h1 : ContinuousAt share z := ((continuousAt_const.add
        (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
          (norm_ne_zero_iff.2 hz))).div_const 2)
      exact continuous_norm.continuousAt.smul (continuous_subtype_val.continuousAt.comp
        ((hγ _ (share_mem z)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨h1, Filter.Eventually.of_forall share_mem⟩)))
  have him : ∀ z : ℂ, z.im ^ 2 = ‖z‖ ^ 2 - z.re ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hshare : ∀ {z : ℂ}, z ≠ 0 → z.re = (2 * share z - 1) * ‖z‖ := fun {z} hz => by
    have := norm_ne_zero_iff.2 hz
    rw [share]
    field_simp
    ring
  have hKi : Function.Injective K := fun z w h => by
    have h' : ‖z.1‖ • (γ (share z)).1 = ‖w.1‖ • (γ (share w)).1 := congrArg Subtype.val h
    rcases eq_or_ne z.1 0 with hz | hz
    · have := congrArg norm h'
      rw [hn, hn, hz, norm_zero, eq_comm, norm_eq_zero] at this
      exact Subtype.ext (hz.trans this.symm)
    · obtain ⟨h1, h2⟩ := eq_of_smul_eq (norm_nonneg _) (norm_nonneg _) (norm_ne_zero_iff.2 hz) h'
      have hw : w.1 ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ norm_ne_zero_iff.2 hz)
      have hre : z.1.re = w.1.re := by
        rw [hshare hz, hshare hw, hi (share_mem _) (share_mem _) h2, h1]
      refine Subtype.ext (Complex.ext hre ((sq_eq_sq₀ z.2.2 w.2.2).1 ?_))
      rw [him, him, h1, hre]
  have : CompactSpace {z : ℂ // ‖z‖ ≤ 1 ∧ 0 ≤ z.im} := by
    refine isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ?_ fun z hz => mem_closedBall_zero_iff.2 hz.1)
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  refine ⟨K, ((hc.comp continuous_subtype_val).subtype_mk _ |>.isClosedEmbedding hKi).isEmbedding,
    subset_antisymm ?_ ?_, fun z => ?_, fun z => by rw [hn]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨‖z.1‖, ⟨norm_nonneg _, z.2.1⟩, _, mem_image_of_mem γ (share_mem z), rfl⟩
  · rintro x ⟨t, ht, _, ⟨s, hs, rfl⟩, hx⟩
    let z : ℂ := ⟨t * (2 * s - 1), t * √(1 - (2 * s - 1) ^ 2)⟩
    have hz : ‖z‖ = t := by
      refine (sq_eq_sq₀ (norm_nonneg _) ht.1).1 ?_
      rw [Complex.sq_norm, Complex.normSq_mk]
      have := Real.sq_sqrt (show 0 ≤ 1 - (2 * s - 1) ^ 2 by nlinarith [hs.1, hs.2])
      linear_combination t ^ 2 * this
    refine ⟨⟨z, hz.trans_le ht.2, mul_nonneg ht.1 (Real.sqrt_nonneg _)⟩, Subtype.ext ?_⟩
    rw [hx]
    show ‖z‖ • (γ (share z)).1 = _
    rw [hz]
    rcases eq_or_ne t 0 with rfl | h0
    · rw [zero_smul, zero_smul]
    · have : share z = s := by
        rw [share, hz]
        simp only [z]
        field_simp
        ring
      rw [this]
  · rcases eq_or_ne z.1 0 with hz | hz
    · refine iff_of_true (mem_cone_of_eq_zero (insert_nonempty _ _) ?_) (hz ▸ Complex.zero_im)
      rw [← norm_eq_zero, hn, hz, norm_zero]
    · have hz' := norm_ne_zero_iff.2 hz
      have h1 : K z ∈ cone {γ 0, γ 1} ↔ γ (share z) ∈ ({γ 0, γ 1} : Set Sphere) := by
        refine ⟨fun ⟨t, ht, y, hy, h⟩ => ?_, fun h =>
          ⟨‖z.1‖, ⟨norm_nonneg _, z.2.1⟩, _, h, rfl⟩⟩
        exact (eq_of_smul_eq (norm_nonneg _) ht.1 hz' h).2 ▸ hy
      have h2 : γ (share z) ∈ ({γ 0, γ 1} : Set Sphere) ↔ share z = 0 ∨ share z = 1 :=
        or_congr (hi.eq_iff (share_mem z) (left_mem_Icc.2 zero_le_one))
          (hi.eq_iff (share_mem z) (right_mem_Icc.2 zero_le_one))
      rw [h1, h2, ← pow_eq_zero_iff two_ne_zero (a := z.1.im), him, hshare hz]
      have h3 : ‖z.1‖ ^ 2 - ((2 * share z - 1) * ‖z.1‖) ^ 2 =
          (2 * ‖z.1‖) ^ 2 * (share z * (1 - share z)) := by ring
      have h4 : (2 * ‖z.1‖) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hz')
      rw [h3, mul_eq_zero_iff_left h4, mul_eq_zero, sub_eq_zero, @eq_comm _ (1 : ℝ)]

end FurtherTheory.TameDisc

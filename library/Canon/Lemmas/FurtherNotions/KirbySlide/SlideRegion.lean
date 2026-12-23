/-
The plane region of a slide of a strip over a ring.
-/
import Canon.Lemmas.FloerAnalysis.BP.BandPants
import Canon.Lemmas.FurtherNotions.KirbySlide.Annular
import Canon.Lemmas.FurtherNotions.KirbySlide.PlanarSlide
import Canon.Lemmas.FurtherNotions.KirbySlide.PushedLink

/-!
# The region of a slide

The band of the strip of a site is read in annular coordinates and pushed over the ring with a
weight that grows with the height.  The result is an embedding of a plane region, an annulus without
a disc, which contains the old and the new position of the band and the ring.

## Main definitions

* `FurtherNotions.RelativeHandlebody.profile`: the height in the band as a function of the radius.
* `FurtherNotions.RelativeHandlebody.weight`: the weight of the push.
-/

open Set Function Filter Metric Topology Skein
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### The height as a function of the radius -/

/-- The height in the band at the radius `r`: close to `-1` for `r ≤ 3` and close to `1` for
`4 ≤ r`. -/
def profile (κ r : ℝ) : ℝ :=
  -1 + κ * r + (2 - 8 * κ) * Real.smoothTransition (r - 3)

variable {κ : ℝ}

/-- Up to the radius `3` the height grows from `-1` with slope `κ`. -/
theorem profile_of_le {r : ℝ} (hr : r ≤ 3) : profile κ r = -1 + κ * r := by
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- From the radius `4` on the height grows with slope `κ`, and it is `1` at the radius `8`. -/
theorem profile_of_ge {r : ℝ} (hr : 4 ≤ r) : profile κ r = 1 - κ * (8 - r) := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The height is a smooth function of the radius. -/
theorem contDiff_profile : ContDiff ℝ ∞ (profile κ) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- The derivative of the height is positive. -/
theorem deriv_profile_pos (h0 : 0 < κ) (h1 : κ ≤ 1 / 8) (r : ℝ) : 0 < deriv (profile κ) r := by
  have h2 : HasDerivAt (fun r => Real.smoothTransition (r - 3))
      (deriv (fun r => Real.smoothTransition (r - 3)) r) r :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_id.sub contDiff_const)).differentiable one_ne_zero r |>.hasDerivAt
  have h3 : HasDerivAt (profile κ)
      (κ * 1 + (2 - 8 * κ) * deriv (fun r => Real.smoothTransition (r - 3)) r) r :=
    (((hasDerivAt_id r).const_mul κ).const_add (-1)).add (h2.const_mul (2 - 8 * κ))
  have h4 : 0 ≤ deriv (fun r => Real.smoothTransition (r - 3)) r :=
    Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone (by linarith)
  rw [h3.deriv]
  have := mul_nonneg (by linarith : 0 ≤ 2 - 8 * κ) h4
  linarith

/-- The height is strictly increasing in the radius. -/
theorem strictMono_profile (h0 : 0 < κ) (h1 : κ ≤ 1 / 8) : StrictMono (profile κ) :=
  strictMono_of_deriv_pos (deriv_profile_pos h0 h1)

/-- The heights over an interval of radii fill the interval between the heights of its ends. -/
theorem image_profile (h0 : 0 < κ) (h1 : κ ≤ 1 / 8) {r s : ℝ} (hrs : r ≤ s) :
    profile κ '' Icc r s = Icc (profile κ r) (profile κ s) :=
  ((strictMono_profile h0 h1).monotone.image_Icc_subset).antisymm
    (intermediate_value_Icc hrs contDiff_profile.continuous.continuousOn)

/-- The radii between `0` and `8` have heights between `-1` and `1`. -/
theorem profile_mem (h0 : 0 < κ) (h1 : κ ≤ 1 / 8) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 8) :
    profile κ r ∈ Ioo (-1 : ℝ) 1 := by
  have h2 := strictMono_profile h0 h1 hr.1
  have h3 := strictMono_profile h0 h1 hr.2
  rw [profile_of_le (by norm_num)] at h2
  rw [profile_of_ge (r := 8) (by norm_num)] at h3
  constructor <;> linarith

/-- Every height between `-1` and `1` belongs to a radius between `0` and `8`. -/
theorem exists_profile_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) 8, profile κ r = t := by
  have h2 : profile κ 0 = -1 := by
    rw [profile_of_le (by norm_num)]
    ring
  have h3 : profile κ 8 = 1 := by
    rw [profile_of_ge (by norm_num)]
    ring
  exact intermediate_value_Ioo (by norm_num) contDiff_profile.continuous.continuousOn
    (by rwa [h2, h3])

/-! ### The weight of the push -/

/-- The weight of the push: `0` below the middle of the strip and `1` near its upper side. -/
def weight (y : ℝ) : ℝ :=
  Real.smoothTransition (4 * y + 16)

/-- The weight of the push is `0` up to the middle of the strip. -/
theorem weight_of_le {y : ℝ} (hy : y ≤ -4) : weight y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The weight of the push is `1` from three quarters of the strip on. -/
theorem weight_of_ge {y : ℝ} (hy : -15 / 4 ≤ y) : weight y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The weight of the push is nowhere negative. -/
theorem weight_nonneg (y : ℝ) : 0 ≤ weight y :=
  Real.smoothTransition.nonneg _

/-- The weight of the push is at most `1`. -/
theorem weight_le_one (y : ℝ) : weight y ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The weight of the push does not decrease with the height. -/
theorem monotone_weight : Monotone weight := fun a b hab =>
  Real.smoothTransition.monotone (by linarith)

/-- The weight of the push is a smooth function. -/
theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- A point near the ring is the lift of an inner point of the strip. -/
theorem exists_push_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) (5 / 2)) :
    ∃ v : ℂ, |v.re| < 5 ∧ |v.im + 4| < 1 / 2 ∧ push weight v = z := by
  rw [mem_ball_zero_iff] at hz
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  have hc : ContinuousOn (fun y => y + 8 * weight y) (Icc (-4) (-15 / 4)) :=
    (continuous_id.add (continuous_const.mul contDiff_weight.continuous)).continuousOn
  obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc (by norm_num) hc
    (show z.im ∈ Icc (-4 + 8 * weight (-4)) (-15 / 4 + 8 * weight (-15 / 4)) by
      rw [weight_of_le le_rfl, weight_of_ge le_rfl]
      constructor <;> linarith)
  refine ⟨⟨z.re, y⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
    abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, Complex.ext rfl ?_⟩
  show y + lift z.re * weight y = z.im
  rw [lift_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  exact hyz

/-- A point of the block that is lifted close to the ring is an inner point. -/
theorem abs_lt_of_push_mem {z : ℂ} (hz : z ∈ block) (h : push weight z ∈ closedBall (0 : ℂ) 2) :
    |z.re| < 5 ∧ |z.im + 4| < 1 / 2 := by
  rw [mem_closedBall_zero_iff] at h
  refine ⟨((Complex.abs_re_le_norm (push weight z)).trans h).trans_lt (by norm_num),
    lt_of_le_of_ne hz.2.out fun h1 => ?_⟩
  rcases (abs_eq (by norm_num)).1 h1 with h2 | h2
  · have := two_lt_norm_push hz (weight_of_ge (y := z.im) (by linarith))
    linarith
  · have h3 : push weight z = z := Complex.ext rfl (by
      show z.im + lift z.re * weight z.im = z.im
      rw [weight_of_le (by linarith), mul_zero, add_zero])
    rw [h3] at h
    linarith [seven_halves_le_norm hz.2]

/-! ### The region -/

/-- The points inside the block. -/
def innerBlock : Set ℂ :=
  {z | |z.re| < 5} ∩ {z | |z.im + 4| < 1 / 2}

/-- The inner points of the block form an open set. -/
theorem isOpen_innerBlock : IsOpen innerBlock :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.add continuous_const)) continuous_const)

/-- The inner points of the block lie in the block. -/
theorem innerBlock_subset : innerBlock ⊆ block := fun _ hz => ⟨hz.1.out.le, hz.2.out.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A site with a parametrisation of its bands: the ring is the band `j`, the strip lies in the band
`i`, and the upper side of the strip lies on the upper edge of this band. -/
structure IsSlideSite (e : ℂ → M) (U : Set ℂ) (R L : Set M) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (i j : Fin n) (κ : ℝ) : Prop extends IsSite I e U R L where
  isBandFamily : IsBandFamily I b
  eq_bandSet : L = bandSet b
  ne : i ≠ j
  image_ring : e '' ring 0 1 = band b j
  image_lane : e '' (closedBall 0 7 ∩ lane) ⊆ band b i
  pos : 0 < κ
  le : κ ≤ 1 / 8
  low : ∀ z ∈ block, -4 ≤ z.im → -1 + 3 * κ ≤ bandHeight b i (e z)
  high : ∀ z ∈ block, z.im ≤ -15 / 4 → bandHeight b i (e z) ≤ 1 - 3 * κ

namespace IsSlideSite

variable {I} {e : ℂ → M} {U : Set ℂ} {R L : Set M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i j : Fin n}
  {κ : ℝ} (h : IsSlideSite I e U R L b i j κ)

include h

/-- A site embeds the block injectively. -/
theorem injOn_block : InjOn e block :=
  h.injOn.mono (IsSite.block_subset_region.trans h.subset)

/-- The heights at the radii between `0` and `8` are less than `1` in absolute value. -/
theorem abs_profile_lt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 8) : |profile κ r| < 1 :=
  abs_lt.2 (profile_mem h.pos h.le hr)

/-- The annular map has its values in the band. -/
theorem annular_mem {w : ℂ} (hw : ‖w‖ ∈ Ioo (0 : ℝ) 8) : annular (b i) (profile κ) w ∈ band b i :=
  ⟨_, ⟨mem_univ _, abs_le.1 (h.abs_profile_lt hw).le⟩, rfl⟩

/-- Every band lies in the link. -/
theorem band_subset (k : Fin n) : band b k ⊆ L := by
  rw [h.eq_bandSet, bandSet_eq_iUnion]
  exact subset_iUnion _ k

/-- The height of a point of the annular map. -/
theorem bandHeight_annular {w : ℂ} (hw : ‖w‖ ∈ Ioo (0 : ℝ) 8) :
    bandHeight b i (annular (b i) (profile κ) w) = profile κ ‖w‖ :=
  h.isBandFamily.bandHeight_apply i (h.abs_profile_lt hw).le

/-- The annular coordinates of the band are injective. -/
theorem injOn_annular : InjOn (annular (b i) (profile κ)) {w | ‖w‖ ∈ Ioo (0 : ℝ) 8} :=
  RelativeHandlebody.injOn_annular h.isBandFamily i (fun _ hr => (h.abs_profile_lt hr).le)
    (strictMono_profile h.pos h.le).injective.injOn

/-- The inner points of the block are values of the annular map. -/
theorem exists_annular_eq [IsManifold I ∞ M] [T2Space M] {z : ℂ} (hz : z ∈ block)
    (hz' : |z.im + 4| < 1 / 2) :
    ∃ w : ℂ, ‖w‖ ∈ Ioo (0 : ℝ) 8 ∧ annular (b i) (profile κ) w = e z := by
  have h1 := h.abs_bandHeight_lt h.isBandFamily h.image_lane (block_subset hz) hz'
  obtain ⟨-, s, hs⟩ := exists_apply_bandHeight (h.image_lane
    (mem_image_of_mem e ⟨ball_subset_closedBall (block_subset hz), hz.2⟩))
  obtain ⟨r, hr, hrt⟩ := exists_profile_eq (κ := κ) (abs_lt.1 h1)
  have h2 : e z ∈ annular (b i) (profile κ) '' {w | ‖w‖ ∈ Ioo (0 : ℝ) 8} := by
    rw [image_annular (h.isBandFamily.2.1 i) fun r hr => hr.1]
    exact ⟨(s, bandHeight b i (e z)), ⟨mem_univ _, r, hr, hrt⟩, hs⟩
  obtain ⟨w, hw, hwz⟩ := h2
  exact ⟨w, hw, hwz⟩

/-- The annular coordinates of the band are smooth. -/
theorem contMDiffOn_annular :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (annular (b i) (profile κ)) {w | ‖w‖ ∈ Ioo (0 : ℝ) 8} :=
  (RelativeHandlebody.contMDiffOn_annular (h.isBandFamily.1 i) (h.isBandFamily.2.1 i)
    contDiff_profile).mono fun _ hw => norm_pos_iff.1 hw.1

/-- The annular coordinates of the band are an immersion. -/
theorem injective_mfderiv_annular {w : ℂ} (hw : ‖w‖ ∈ Ioo (0 : ℝ) 8) :
    Injective (mfderiv 𝓘(ℝ, ℂ) I (annular (b i) (profile κ)) w) :=
  RelativeHandlebody.injective_mfderiv_annular (h.isBandFamily.1 i) (h.isBandFamily.2.1 i)
    contDiff_profile (norm_pos_iff.1 hw.1) (deriv_profile_pos h.pos h.le _).ne'
    (h.isBandFamily.2.2.1 i _ _ (h.abs_profile_lt hw).le)

/-- Near a point of the annulus over the inner block, the annular map factors through the
embedding of the plane. -/
theorem exists_local_factor [IsManifold I ∞ M] [T2Space M] {w z : ℂ} (hw : ‖w‖ ∈ Ioo (0 : ℝ) 8)
    (hz : z ∈ innerBlock) (hzw : e z = annular (b i) (profile κ) w) :
    ∃ (O : Set ℂ) (θ : ℂ → ℂ), IsOpen O ∧ w ∈ O ∧ ContDiffOn ℝ ∞ θ O ∧
      (∀ v ∈ O, ‖v‖ ∈ Ioo (0 : ℝ) 8 ∧ θ v ∈ innerBlock ∧
        e (θ v) = annular (b i) (profile κ) v) ∧ Injective (fderiv ℝ θ w) := by
  have hzb := innerBlock_subset hz
  have hann : IsOpen {w : ℂ | ‖w‖ ∈ Ioo (0 : ℝ) 8} := isOpen_Ioo.preimage continuous_norm
  obtain ⟨r, O, hO, hzO, hr, hrz, hrO⟩ := h.exists_chart
    ⟨block_subset hzb, (IsSite.block_subset_region hzb).2⟩
  rw [hzw] at hzO hrz
  set θ : ℂ → ℂ := fun v => r (annular (b i) (profile κ) v) with hθdef
  have hW₁ := h.contMDiffOn_annular.continuousOn.isOpen_inter_preimage hann hO
  have hθ : ContDiffOn ℝ ∞ θ ({w | ‖w‖ ∈ Ioo (0 : ℝ) 8} ∩ annular (b i) (profile κ) ⁻¹' O) :=
    (hr.comp (h.contMDiffOn_annular.mono inter_subset_left) fun v hv => hv.2).contDiffOn
  have hW₂ := hθ.continuousOn.isOpen_inter_preimage hW₁ isOpen_innerBlock
  have hw₂ : w ∈ {w | ‖w‖ ∈ Ioo (0 : ℝ) 8} ∩ annular (b i) (profile κ) ⁻¹' O ∩
      θ ⁻¹' innerBlock := ⟨⟨hw, hzO⟩, by
    show r _ ∈ innerBlock
    rwa [hrz]⟩
  have hfac : ∀ v ∈ {w | ‖w‖ ∈ Ioo (0 : ℝ) 8} ∩ annular (b i) (profile κ) ⁻¹' O ∩
      θ ⁻¹' innerBlock, e (θ v) = annular (b i) (profile κ) v := fun v hv =>
    (hrO _ hv.1.2 (h.band_subset i (h.annular_mem hv.1.1))).2
  refine ⟨_, θ, hW₂, hw₂, hθ.mono inter_subset_left, fun v hv => ⟨hv.1.1, hv.2, hfac v hv⟩, ?_⟩
  have hzU : z ∈ U := h.subset (IsSite.block_subset_region hzb)
  refine injective_fderiv_of_comp uniqueDiffWithinAt_univ (mem_univ w)
    (f := e) (g := annular (b i) (profile κ)) ?_ ?_ ?_ ?_ (h.injective_mfderiv_annular hw)
  · rw [show θ w = z from hrz]
    exact (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hzU)).mdifferentiableAt (by simp)
  · exact (hθ.contDiffAt (hW₁.mem_nhds ⟨hw, hzO⟩)).differentiableAt (by simp)
  · exact (h.contMDiffOn_annular.contMDiffAt (hann.mem_nhds hw)).mdifferentiableAt (by simp)
  · rw [nhdsWithin_univ]
    filter_upwards [hW₂.mem_nhds hw₂] with v hv using hfac v hv

omit h in
/-- The points of the annulus that are pushed to the set `S`. -/
def liftedTo (e : ℂ → M) (g : ℝ × ℝ → M) (κ : ℝ) (S : Set ℂ) : Set ℂ :=
  {w | ‖w‖ ∈ Ioo (0 : ℝ) 8 ∧ ∃ z ∈ block, e z = annular g (profile κ) w ∧ push weight z ∈ S}

/-- **The disc of the ring.**  The part of the annulus that is pushed to the ring and its hole is a
disc. -/
theorem exists_disc [IsManifold I ∞ M] [T2Space M] :
    ∃ (γ : ℂ → ℂ) (O : Set ℂ), FloerAnalysis.BP.IsDisc γ O ∧ closedBall 0 2 ⊆ O ∧
      ∀ S ⊆ closedBall (0 : ℂ) 2, conj '' S = S → γ '' S = liftedTo e (b i) κ S := by
  set β := annular (b i) (profile κ) with hβ
  set P : Set ℂ := {w | ‖w‖ ∈ Ioo (0 : ℝ) 8 ∧ β w ∈ e '' innerBlock} with hP
  set g : ℂ → ℂ := fun w => push weight (invFunOn e block (β w)) with hg
  have hinv : ∀ z ∈ block, invFunOn e block (e z) = z := fun z hz =>
    h.injOn_block (invFunOn_mem (mem_image_of_mem e hz)) hz (invFunOn_eq (mem_image_of_mem e hz))
  have hloc : ∀ w ∈ P, ∃ (O : Set ℂ) (θ : ℂ → ℂ), IsOpen O ∧ w ∈ O ∧ O ⊆ P ∧ ContDiffOn ℝ ∞ θ O ∧
      EqOn g (push weight ∘ θ) O ∧ Injective (fderiv ℝ θ w) := by
    rintro w ⟨hw, z, hz, hzw⟩
    obtain ⟨O, θ, hO, hwO, hθ, hOθ, hinj⟩ := h.exists_local_factor hw hz hzw
    refine ⟨O, θ, hO, hwO, fun v hv => ⟨(hOθ v hv).1, θ v, (hOθ v hv).2.1, (hOθ v hv).2.2⟩, hθ,
      fun v hv => ?_, hinj⟩
    show push weight (invFunOn e block (β v)) = push weight (θ v)
    rw [← show e (θ v) = β v from (hOθ v hv).2.2, hinv _ (innerBlock_subset (hOθ v hv).2.1)]
  have hPo : IsOpen P := isOpen_iff_mem_nhds.2 fun w hw => by
    obtain ⟨O, θ, hO, hwO, hOP, -⟩ := hloc w hw
    exact mem_of_superset (hO.mem_nhds hwO) hOP
  have hps := contDiff_push contDiff_weight
  have hgs : ContDiffOn ℝ ∞ g P := fun w hw => by
    obtain ⟨O, θ, hO, hwO, -, hθ, hgθ, -⟩ := hloc w hw
    exact (((hps.comp_contDiffOn hθ).contDiffAt (hO.mem_nhds hwO)).congr_of_eventuallyEq
      (hgθ.eventuallyEq_of_mem (hO.mem_nhds hwO))).contDiffWithinAt
  have hgd : ∀ w ∈ P, Bijective (fderiv ℝ g w) := fun w hw => by
    obtain ⟨O, θ, hO, hwO, -, hθ, hgθ, hinj⟩ := hloc w hw
    have h1 : Injective (fderiv ℝ g w) := by
      rw [(hgθ.eventuallyEq_of_mem (hO.mem_nhds hwO)).fderiv_eq,
        fderiv_comp w (hps.differentiable (by simp) _)
          ((hθ.contDiffAt (hO.mem_nhds hwO)).differentiableAt (by simp)),
        ContinuousLinearMap.coe_comp]
      exact (injective_fderiv_push contDiff_weight monotone_weight _).comp hinj
    exact ⟨h1, (LinearMap.injective_iff_surjective (f := (fderiv ℝ g w : ℂ →ₗ[ℝ] ℂ))).1 h1⟩
  have hgi : InjOn g P := by
    rintro w ⟨hw, z, hz, hzw⟩ w' ⟨hw', z', hz', hzw'⟩ hww'
    have h1 := injective_push monotone_weight hww'
    rw [← hzw, ← hzw', hinv _ (innerBlock_subset hz), hinv _ (innerBlock_subset hz')] at h1
    exact h.injOn_annular hw hw' (hzw.symm.trans ((congrArg e h1).trans hzw'))
  obtain ⟨hopen, hγs⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hPo hgs hgi hgd
  set γ := invFunOn g P with hγ
  have hball : ball (0 : ℂ) (5 / 2) ⊆ g '' P := fun z hz => by
    obtain ⟨v, hv1, hv2, hvz⟩ := exists_push_eq hz
    have hv : v ∈ innerBlock := ⟨hv1, hv2⟩
    obtain ⟨w, hw, hwv⟩ := h.exists_annular_eq (innerBlock_subset hv) hv2
    refine ⟨w, ⟨hw, v, hv, hwv.symm⟩, ?_⟩
    show push weight (invFunOn e block (β w)) = z
    rw [show β w = e v from hwv, hinv v (innerBlock_subset hv), hvz]
  have hgγ : ∀ z ∈ g '' P, γ z ∈ P ∧ g (γ z) = z := fun z hz => ⟨invFunOn_mem hz, invFunOn_eq hz⟩
  have hsets : ∀ S ⊆ closedBall (0 : ℂ) 2, γ '' S = liftedTo e (b i) κ S := fun S hS => by
    have hS' : S ⊆ g '' P := (hS.trans (closedBall_subset_ball (by norm_num))).trans hball
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨⟨h1, v, hv, hvw⟩, h2⟩ := hgγ z (hS' hz)
      refine ⟨h1, v, innerBlock_subset hv, hvw, ?_⟩
      have h3 : push weight (invFunOn e block (β (γ z))) = z := h2
      rw [← hvw, hinv v (innerBlock_subset hv)] at h3
      rwa [h3]
    · rintro w ⟨hw, v, hv, hvw, hvS⟩
      have hv' : v ∈ innerBlock := abs_lt_of_push_mem hv (hS hvS)
      have hwP : w ∈ P := ⟨hw, v, hv', hvw⟩
      refine ⟨push weight v, hvS, hgi (hgγ _ (hS' hvS)).1 hwP ((hgγ _ (hS' hvS)).2.trans ?_)⟩
      show _ = push weight (invFunOn e block (β w))
      rw [← show e v = β w from hvw, hinv v hv]
  have h52 : closedBall (0 : ℂ) 2 ⊆ ball 0 (5 / 2) := closedBall_subset_ball (by norm_num)
  have hγd : ∀ z ∈ ball (0 : ℂ) (5 / 2), Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) γ z) := fun z hz => by
    have hz' := hball hz
    rw [mfderiv_eq_fderiv]
    refine injective_fderiv_of_comp (I := 𝓘(ℝ, ℂ)) uniqueDiffWithinAt_univ (mem_univ z) (f := g)
      (g := id) ?_ ?_ mdifferentiableAt_id ?_ ?_
    · exact ((hgs.contDiffAt (hPo.mem_nhds (hgγ z hz').1)).differentiableAt
        (by simp)).mdifferentiableAt
    · exact (hγs.contDiffAt (hopen.mem_nhds hz')).differentiableAt (by simp)
    · rw [nhdsWithin_univ]
      filter_upwards [hopen.mem_nhds hz'] with v hv using (hgγ v hv).2
    · rw [mfderiv_id]
      exact injective_id
  rcases FloerAnalysis.BP.isDisc_or_isDisc_conj isOpen_ball
    (convex_ball (0 : ℂ) (5 / 2)).isPreconnected (hγs.mono hball).contMDiffOn
    (fun z hz v hv hzv => by
      rw [← (hgγ z (hball hz)).2, ← (hgγ v (hball hv)).2, hzv]) hγd with hd | hd
  · exact ⟨γ, _, hd, h52, fun S hS _ => hsets S hS⟩
  · refine ⟨γ ∘ conj, _, hd, fun z hz => h52 ?_, fun S hS hc => ?_⟩
    · rw [mem_closedBall_zero_iff] at hz ⊢
      rwa [RCLike.norm_conj]
    · rw [image_comp, hc, hsets S hS]

end IsSlideSite

end FurtherNotions.RelativeHandlebody

end

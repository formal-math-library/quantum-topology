/-
A framed link in a plane region: a ring round a hole and a strip that passes by.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Retraction
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Basic
import Canon.Lemmas.Skein.BandTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sites of slides

A disc with a hole is embedded in a manifold so that a framed link meets it in a ring round the hole
and in a straight strip.  This file reads the strip in a parametrisation of the band to which it
belongs: the long sides of the strip lie on the edges of the band, and the inner points of the strip
are inner points of the band.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsSite`: the position of the link.

## Main results

* `FurtherNotions.RelativeHandlebody.IsSite.exists_chart`: near a point of the disc the link is the
  ring and the strip.
* `FurtherNotions.RelativeHandlebody.IsSite.exists_bands`: the ring is a band, the strip lies in another
  band.
* `FurtherNotions.RelativeHandlebody.IsSite.abs_bandHeight_lt`,
  `FurtherNotions.RelativeHandlebody.IsSite.abs_bandHeight_eq`: the heights of the points of the strip.
-/

open Set Function Filter Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The straight strip of width `1` below the ring. -/
def lane : Set ℂ :=
  {z | |z.im + 4| ≤ 1 / 2}

/-- The map `e` embeds the disc of radius `7` without the open disc of radius `1` in the manifold so
that the set `L` is there the ring round the hole and the straight strip below it; the rest of `L`
is the closed set `R`. -/
structure IsSite (e : ℂ → M) (U : Set ℂ) (R L : Set M) : Prop where
  isOpen : IsOpen U
  subset : closedBall 0 7 \ ball 0 1 ⊆ U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ e U
  injOn : InjOn e U
  injective_mfderiv : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) I e z)
  isClosed : IsClosed R
  disjoint : Disjoint R (e '' (U ∩ ball 0 7))
  eq : L = R ∪ e '' ((closedBall 0 7 \ ball 0 1) ∩ (ring 0 1 ∪ lane))

variable {I} {e : ℂ → M} {U : Set ℂ} {R L : Set M}

/-- The points of the strip are far from the ring. -/
theorem seven_halves_le_norm {z : ℂ} (hz : z ∈ lane) : 7 / 2 ≤ ‖z‖ := by
  have h1 := abs_le.1 hz.out
  have h2 := Complex.abs_im_le_norm z
  rw [abs_le] at h2
  linarith [h1.2]

/-- The ring and the strip are disjoint. -/
theorem disjoint_ring_lane : Disjoint (ring 0 1) lane := by
  refine disjoint_left.2 fun z h1 h2 => ?_
  have h3 := seven_halves_le_norm h2
  have h4 := h1.1
  rw [mem_closedBall_zero_iff] at h4
  linarith

/-- The ring lies in the disc. -/
theorem ring_subset : ring 0 1 ⊆ ball 0 7 \ ball 0 1 := fun z hz => by
  have h4 := hz.1
  rw [mem_closedBall_zero_iff] at h4
  exact ⟨by rw [mem_ball_zero_iff]; linarith, hz.2⟩

/-- The ring is connected. -/
theorem isConnected_ring : IsConnected (ring 0 1) := by
  have h : ring 0 1 = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Icc 1 2 ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      have h1 := hz.1
      have h2 := hz.2
      rw [mem_closedBall_zero_iff] at h1
      rw [mem_ball_zero_iff, not_lt] at h2
      exact ⟨(‖z‖, z.arg), ⟨⟨h2, by linarith⟩, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have h1 : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans hr.1)]
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, h1]
        linarith [hr.2]
      · rw [mem_ball_zero_iff, h1, not_lt]
        exact hr.1
  rw [h]
  exact ((isConnected_Icc one_le_two).prod isConnected_univ).image _ (by fun_prop)

/-- The plane region of a site is compact. -/
theorem isCompact_region : IsCompact (closedBall (0 : ℂ) 7 \ ball 0 1) :=
  (isCompact_closedBall 0 7).diff isOpen_ball

/-- The part of the strip in the disc. -/
theorem region_inter_lane : (closedBall (0 : ℂ) 7 \ ball 0 1) ∩ lane = closedBall 0 7 ∩ lane := by
  ext z
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h1 => ?_⟩, h.2⟩⟩
  have h3 := seven_halves_le_norm h.2
  rw [mem_ball_zero_iff] at h1
  linarith

/-- The straight strip is closed. -/
theorem isClosed_lane : IsClosed lane :=
  isClosed_le (continuous_abs.comp (Complex.continuous_im.add continuous_const)) continuous_const

/-- The straight strip is convex. -/
theorem convex_lane : Convex ℝ lane := by
  have h : lane = Complex.imCLM ⁻¹' Icc (-9 / 2) (-7 / 2) := by
    ext z
    simp only [lane, mem_ofPred_eq, abs_le, mem_preimage, Complex.imCLM_apply, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h]
  exact (convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap

/-- The part of the strip that is moved in a slide. -/
def block : Set ℂ :=
  {z | |z.re| ≤ 5} ∩ lane

/-- The moved part of the strip is closed. -/
theorem isClosed_block : IsClosed block :=
  (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter isClosed_lane

/-- A point with small coordinates is in the disc. -/
theorem mem_ball_of_abs_le {z : ℂ} (h1 : |z.re| ≤ 5) (h2 : |z.im| ≤ 9 / 2) :
    z ∈ ball (0 : ℂ) 7 := by
  rw [mem_ball_zero_iff]
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  nlinarith

/-- The moved part of the strip lies in the open disc of radius `7`. -/
theorem block_subset : block ⊆ ball 0 7 := fun z hz => mem_ball_of_abs_le hz.1 (by
  have := abs_le.1 hz.2.out
  rw [abs_le]
  constructor <;> linarith)

/-- The moved part of the strip is compact. -/
theorem isCompact_block : IsCompact block :=
  (isCompact_closedBall (0 : ℂ) 7).of_isClosed_subset isClosed_block
    (block_subset.trans ball_subset_closedBall)

/-- The moved part of the strip is convex. -/
theorem convex_block : Convex ℝ block := by
  have h : {z : ℂ | |z.re| ≤ 5} = Complex.reCLM ⁻¹' Icc (-5) 5 := by
    ext z
    simp [abs_le]
  refine Convex.inter ?_ convex_lane
  rw [h]
  exact (convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap

/-- Near a point of a band the band has a smooth parameter. -/
theorem exists_band_chart [IsManifold I ∞ M] [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i : Fin n) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    ∃ (ρ : M → ℝ × ℝ) (O : Set M), IsOpen O ∧ b i p ∈ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ ρ O ∧
      ρ (b i p) = p ∧ ∀ x ∈ O, x ∈ band b i → |(ρ x).2| ≤ 1 ∧ b i (ρ x) = x := by
  obtain ⟨ρ, O, hO, hpO, hρ, hρb⟩ := exists_contMDiffOn_leftInverse isOpen_univ
    (hb.1 i).contMDiffOn (mem_univ p) (hb.2.2.1 i p.1 p.2 hp)
  obtain ⟨V, hV, hVN⟩ := hb.exists_nhds_forall_exists i hp hρb
  refine ⟨ρ, O ∩ interior V, hO.inter isOpen_interior, ⟨hpO, mem_interior_iff_mem_nhds.2 hV⟩,
    hρ.mono inter_subset_left, hρb.self_of_nhds, fun x hx hxb => ?_⟩
  obtain ⟨q, hq, hq1, rfl⟩ := hVN x (interior_subset hx.2) hxb
  rw [show ρ (b i q) = q from hq]
  exact ⟨hq1, rfl⟩

namespace IsSite

variable (h : IsSite I e U R L)

include h

/-- Near a point of the open disc the link is the ring and the strip. -/
theorem exists_chart [IsManifold I ∞ M] [T2Space M] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 7 \ ball 0 1) :
    ∃ (r : M → ℂ) (O : Set M), IsOpen O ∧ e z ∈ O ∧ ContMDiffOn I 𝓘(ℝ, ℂ) ∞ r O ∧ r (e z) = z ∧
      ∀ x ∈ O, x ∈ L → r x ∈ (closedBall 0 7 \ ball 0 1) ∩ (ring 0 1 ∪ lane) ∧ e (r x) = x := by
  have hz' : z ∈ closedBall (0 : ℂ) 7 \ ball 0 1 := ⟨ball_subset_closedBall hz.1, hz.2⟩
  obtain ⟨r, O, hO, hzO, hr, hre⟩ := exists_retraction h.isOpen h.contMDiffOn isCompact_region
    h.subset (h.injOn.mono h.subset) hz' (h.injective_mfderiv z (h.subset hz'))
  refine ⟨r, O \ R, hO.sdiff h.isClosed, ⟨hzO, fun hR => disjoint_left.1 h.disjoint hR
    ⟨z, ⟨h.subset hz', hz.1⟩, rfl⟩⟩, hr.mono sdiff_subset, hre z hz' hzO, fun x hx hxL => ?_⟩
  rw [h.eq] at hxL
  obtain ⟨w, hw, rfl⟩ := hxL.resolve_left hx.2
  rw [hre w hw.1 hx.1]
  exact ⟨hw, rfl⟩

/-- A point of the open disc whose image is in the link is in the ring or in the strip. -/
theorem mem_of_apply_mem {z : ℂ} (hzU : z ∈ U) (hz : z ∈ ball (0 : ℂ) 7) (hzL : e z ∈ L) :
    z ∈ ring 0 1 ∪ lane := by
  rw [h.eq] at hzL
  obtain ⟨w, hw, hwz⟩ := hzL.resolve_left fun hR =>
    disjoint_left.1 h.disjoint hR ⟨z, ⟨hzU, hz⟩, rfl⟩
  rw [← h.injOn (h.subset hw.1) hzU hwz]
  exact hw.2

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- The ring is a band of the link, and the strip lies in another band. -/
theorem exists_bands [T2Space M] (hb : IsBandFamily I b) (hL : L = bandSet b) :
    ∃ i j : Fin n, i ≠ j ∧ e '' ring 0 1 = band b j ∧ e '' (closedBall 0 7 ∩ lane) ⊆ band b i := by
  have hcl := fun i => (hb.isCompact_band i).isClosed
  have hL' : L = ⋃ i, band b i := hL.trans (bandSet_eq_iUnion b)
  have hce : ContinuousOn e (closedBall 0 7 \ ball 0 1) := h.contMDiffOn.continuousOn.mono h.subset
  have hring : ring 0 1 ⊆ closedBall (0 : ℂ) 7 \ ball 0 1 := fun z hz =>
    ⟨ball_subset_closedBall (ring_subset hz).1, hz.2⟩
  have hlane : closedBall (0 : ℂ) 7 ∩ lane ⊆ closedBall 0 7 \ ball 0 1 := fun z hz =>
    (region_inter_lane.symm ▸ hz : z ∈ (closedBall (0 : ℂ) 7 \ ball 0 1) ∩ lane).1
  have hsub : e '' ((closedBall 0 7 \ ball 0 1) ∩ (ring 0 1 ∪ lane)) ⊆ ⋃ i, band b i := by
    rw [← hL', h.eq]
    exact subset_union_right
  have hring' : ring 0 1 ⊆ (closedBall (0 : ℂ) 7 \ ball 0 1) ∩ (ring 0 1 ∪ lane) :=
    fun z hz => ⟨hring hz, Or.inl hz⟩
  have hlane' : closedBall 0 7 ∩ lane ⊆ (closedBall (0 : ℂ) 7 \ ball 0 1) ∩ (ring 0 1 ∪ lane) :=
    fun z hz => ⟨hlane hz, Or.inr hz.2⟩
  obtain ⟨j, hj⟩ := FinitePieces.exists_subset hcl hb.pairwise_disjoint_band
    (isConnected_ring.image e (hce.mono hring)) ((image_mono hring').trans hsub)
  have hS : IsConnected (closedBall (0 : ℂ) 7 ∩ lane) := by
    refine ⟨⟨-4 * Complex.I, ?_, ?_⟩, ((convex_closedBall _ _).inter convex_lane).isPreconnected⟩
    · rw [mem_closedBall_zero_iff]
      norm_num
    · simp [lane]
  obtain ⟨i, hi⟩ := FinitePieces.exists_subset hcl hb.pairwise_disjoint_band
    (hS.image e (hce.mono hlane)) ((image_mono hlane').trans hsub)
  -- the ring is a whole band
  set X : Set M := R ∪ e '' (closedBall 0 7 ∩ lane) with hX
  have hXc : IsClosed X := h.isClosed.union
    (((isCompact_closedBall 0 7).inter_right isClosed_lane).image_of_continuousOn
      (hce.mono hlane)).isClosed
  have hKc : IsClosed (e '' ring 0 1) :=
    (((isCompact_closedBall (0 : ℂ) (1 + 1)).diff isOpen_ball).image_of_continuousOn
      (hce.mono hring)).isClosed
  have hKX : Disjoint (e '' ring 0 1) X := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ (hR | ⟨w, hw, hwz⟩)
    · exact disjoint_left.1 h.disjoint hR ⟨z, ⟨h.subset (hring hz), (ring_subset hz).1⟩, rfl⟩
    · have := h.injOn (h.subset (hlane hw)) (h.subset (hring hz)) hwz
      exact disjoint_left.1 disjoint_ring_lane hz (this ▸ hw.2)
  have hLX : L = e '' ring 0 1 ∪ X := by
    rw [h.eq, inter_union_distrib_left, region_inter_lane, inter_eq_right.2 hring, image_union, hX]
    ac_rfl
  have hjK : band b j ⊆ e '' ring 0 1 := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (hb.isConnected_band j).isPreconnected
      _ _ hKc hXc ?_ (by rw [hKX.inter_eq, inter_empty])).resolve_right fun hjX => ?_
    · rw [← hLX, hL']
      exact subset_iUnion _ j
    · obtain ⟨x, hx⟩ := isConnected_ring.nonempty
      exact disjoint_left.1 hKX (mem_image_of_mem e hx) (hjX (hj (mem_image_of_mem e hx)))
  refine ⟨i, j, fun hij => ?_, hj.antisymm hjK, hi⟩
  obtain ⟨x, hx⟩ := hS.nonempty
  exact disjoint_left.1 hKX (hjK (hij ▸ hi (mem_image_of_mem e hx)))
    (Or.inr (mem_image_of_mem e hx))

variable {i : Fin n} (hb : IsBandFamily I b) (hi : e '' (closedBall 0 7 ∩ lane) ⊆ band b i)

include hb hi

/-- The inner points of the strip are inner points of the band. -/
theorem abs_bandHeight_lt [IsManifold I ∞ M] [T2Space M] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 7)
    (hz' : |z.im + 4| < 1 / 2) : |bandHeight b i (e z)| < 1 := by
  have hzU : z ∈ U := h.subset (region_inter_lane.symm.subset ⟨ball_subset_closedBall hz, hz'.le⟩).1
  obtain ⟨hle, s, hs⟩ := exists_apply_bandHeight
    (hi (mem_image_of_mem e ⟨ball_subset_closedBall hz, hz'.le⟩))
  set t := bandHeight b i (e z)
  refine hle.lt_of_ne fun ht => ?_
  obtain ⟨ρ, O, hO, hpO, hρ, hρp, hρO⟩ := exists_band_chart hb i (p := (s, t)) hle
  rw [hs] at hpO hρp
  have hez : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ e z := h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hzU)
  have hθ : DifferentiableAt ℝ (fun w => ρ (e w)) z :=
    (((hρ.contMDiffAt (hO.mem_nhds hpO)).comp z hez).contDiffAt).differentiableAt (by simp)
  have hev : ∀ᶠ w in 𝓝 z, |(ρ (e w)).2| ≤ 1 ∧ b i (ρ (e w)) = e w := by
    have hopen : IsOpen {w : ℂ | |w.im + 4| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.add continuous_const)) continuous_const
    filter_upwards [hez.continuousAt.preimage_mem_nhds (hO.mem_nhds hpO), isOpen_ball.mem_nhds hz,
      hopen.mem_nhds hz'] with w hw hw7 hw'
    exact hρO _ hw (hi (mem_image_of_mem e ⟨ball_subset_closedBall hw7, hw'.le⟩))
  have hinj := injective_fderiv_of_comp uniqueDiffWithinAt_univ (mem_univ z)
    ((hb.1 i).mdifferentiableAt (by simp)) hθ (hez.mdifferentiableAt (by simp))
    ((hev.mono fun w hw => hw.2).filter_mono nhdsWithin_le_nhds) (h.injective_mfderiv z hzU)
  have ht2 : t * t = 1 := by rw [← abs_mul_abs_self, ht, one_mul]
  refine not_isLocalMax_comp (by simp [Complex.finrank_real_complex]) hθ hinj
    (l := t • ContinuousLinearMap.snd ℝ ℝ ℝ) (fun h0 => ?_) ?_
  · have := DFunLike.congr_fun h0 (0, t)
    simp [ht2] at this
  · filter_upwards [hev] with w hw
    show t * (ρ (e w)).2 ≤ t * (ρ (e z)).2
    rw [hρp, ht2]
    exact (le_abs_self _).trans (by rw [abs_mul, ht, one_mul]; exact hw.1)

/-- The height of the points of the strip in the band is continuous. -/
theorem continuousOn_bandHeight [IsManifold I ∞ M] [T2Space M] :
    ContinuousOn (fun z => bandHeight b i (e z)) (closedBall 0 7 ∩ lane) := by
  intro z hz
  obtain ⟨hle, s, hs⟩ := exists_apply_bandHeight (hi (mem_image_of_mem e hz))
  obtain ⟨ρ, O, hO, hpO, hρ, hρp, hρO⟩ :=
    exists_band_chart hb i (p := (s, bandHeight b i (e z))) hle
  rw [hs] at hpO hρp
  have hez : ContinuousAt e z := h.contMDiffOn.continuousOn.continuousAt
    (h.isOpen.mem_nhds (h.subset (region_inter_lane.symm.subset hz).1))
  have h1 : ContinuousAt (fun w => (ρ (e w)).2) z :=
    ((hρ.continuousOn.continuousAt (hO.mem_nhds hpO)).comp hez).snd
  refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [hρp])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hez.preimage_mem_nhds (hO.mem_nhds hpO)),
    self_mem_nhdsWithin] with w hw hw'
  obtain ⟨h2, h3⟩ := hρO _ hw (hi (mem_image_of_mem e hw'))
  rw [← hb.bandHeight_apply i h2, h3]

/-- The long sides of the strip lie on the edges of the band. -/
theorem abs_bandHeight_eq [IsManifold I ∞ M] [T2Space M] (hL : L = bandSet b) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 7) (hz' : |z.im + 4| = 1 / 2) : |bandHeight b i (e z)| = 1 := by
  have hz1 := region_inter_lane.symm.subset ⟨ball_subset_closedBall hz, hz'.le⟩
  have hzU : z ∈ U := h.subset hz1.1
  obtain ⟨hle, s, hs⟩ := exists_apply_bandHeight
    (hi (mem_image_of_mem e ⟨ball_subset_closedBall hz, hz'.le⟩))
  set t := bandHeight b i (e z)
  by_contra ht
  replace ht : |t| < 1 := hle.lt_of_ne ht
  obtain ⟨r, O, hO, hzO, hr, hrz, hrO⟩ := h.exists_chart ⟨hz, hz1.1.2⟩
  rw [← hs] at hzO hrz
  have hθ : ContDiffAt ℝ ∞ (fun q => r (b i q)) (s, t) :=
    ((hr.contMDiffAt (hO.mem_nhds hzO)).comp (s, t) (hb.1 i).contMDiffAt).contDiffAt
  have hev : ∀ᶠ q in 𝓝 (s, t), |(r (b i q)).im + 4| ≤ 1 / 2 ∧ e (r (b i q)) = b i q := by
    have hopen : IsOpen {q : ℝ × ℝ | |q.2| < 1} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hfar : ∀ᶠ q in 𝓝 (s, t), 2 < ‖r (b i q)‖ := by
      refine continuousAt_const.eventually_lt hθ.continuousAt.norm ?_
      rw [hrz]
      linarith [seven_halves_le_norm hz1.2]
    filter_upwards [(hb.continuous i).continuousAt.preimage_mem_nhds (hO.mem_nhds hzO),
      hopen.mem_nhds ht, hfar] with q hq hq1 hq2
    obtain ⟨h1, h2⟩ := hrO _ hq (hL ▸ ⟨i, q.1, q.2, hq1.le, rfl⟩)
    refine ⟨(h1.2.resolve_left fun h3 => ?_).out, h2⟩
    have h4 := h3.1
    rw [mem_closedBall_zero_iff] at h4
    linarith
  have hinj := injective_fderiv_of_comp uniqueDiffWithinAt_univ (mem_univ (s, t))
    (by rw [hrz]; exact (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hzU)).mdifferentiableAt
          (by simp)) (hθ.differentiableAt (by simp)) ((hb.1 i).mdifferentiableAt (by simp))
    ((hev.mono fun w hw => hw.2).filter_mono nhdsWithin_le_nhds) (hb.2.2.1 i s t hle)
  have hz2 : (z.im + 4) * (z.im + 4) = 1 / 4 := by
    rw [← abs_mul_abs_self, hz']
    norm_num
  refine not_isLocalMax_comp (by simp [Complex.finrank_real_complex])
    (hθ.differentiableAt (by simp)) hinj (l := (z.im + 4) • Complex.imCLM) (fun h0 => ?_) ?_
  · have := DFunLike.congr_fun h0 ((z.im + 4 : ℝ) * Complex.I)
    simp at this
    nlinarith
  · filter_upwards [hev] with w hw
    show (z.im + 4) * (r (b i w)).im ≤ (z.im + 4) * (r (b i (s, t))).im
    rw [hrz]
    have h1 : (z.im + 4) * ((r (b i w)).im + 4) ≤ 1 / 4 := (le_abs_self _).trans (by
      rw [abs_mul, hz']
      linarith [hw.1])
    linarith

/-- A long side of the strip lies on one edge of the band. -/
theorem exists_edge [IsManifold I ∞ M] [T2Space M] (hL : L = bandSet b) {c : ℝ}
    (hc : |c + 4| = 1 / 2) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ z ∈ block, z.im = c → bandHeight b i (e z) = σ := by
  have hS : IsPreconnected (block ∩ Complex.imCLM ⁻¹' {c}) :=
    (convex_block.inter ((convex_singleton c).linear_preimage
      Complex.imCLM.toLinearMap)).isPreconnected
  have hmaps : MapsTo (fun z => bandHeight b i (e z)) (block ∩ Complex.imCLM ⁻¹' {c}) {1, -1} :=
    fun z hz => by
      have h1 : z.im = c := hz.2
      exact (abs_eq zero_le_one).1 (h.abs_bandHeight_eq hb hi hL (block_subset hz.1) (h1 ▸ hc))
  have h0 : (⟨0, c⟩ : ℂ) ∈ block ∩ Complex.imCLM ⁻¹' {c} := ⟨⟨by simp, hc.le⟩, rfl⟩
  refine ⟨bandHeight b i (e ⟨0, c⟩), ?_, fun z hz hzc => ?_⟩
  · exact h.abs_bandHeight_eq hb hi hL (block_subset h0.1) hc
  · exact hS.constant_of_mapsTo (toFinite {1, -1}).isDiscrete
      ((h.continuousOn_bandHeight hb hi).mono fun w hw =>
        ⟨ball_subset_closedBall (block_subset hw.1), hw.1.2⟩) hmaps ⟨hz, hzc⟩ h0

/-- The points of a compact part of the strip are at a positive distance from an edge which they do
not meet. -/
theorem exists_distance [IsManifold I ∞ M] [T2Space M] {K : Set ℂ} (hK : IsCompact K)
    (hKb : K ⊆ block) {σ : ℝ} (hσ : ∀ z ∈ K, σ * bandHeight b i (e z) < 1) :
    ∃ κ > 0, ∀ z ∈ K, σ * bandHeight b i (e z) ≤ 1 - κ := by
  obtain ⟨a, ha, haK⟩ := hK.exists_forall_le' (continuousOn_const.mul
    ((h.continuousOn_bandHeight hb hi).mono fun w hw =>
      ⟨ball_subset_closedBall (block_subset (hKb hw)), (hKb hw).2⟩)).neg
      fun z hz => neg_lt_neg (hσ z hz)
  refine ⟨1 + a, by linarith, fun z hz => ?_⟩
  have h1 : a ≤ -(σ * bandHeight b i (e z)) := haK z hz
  linarith

end IsSite

end FurtherNotions.RelativeHandlebody

end

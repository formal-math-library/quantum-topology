/-
The zeros of the profile of a saddle surface.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FurtherNotions.HaydenSundberg.WindowMaps

/-!
# The edges of the cut of a saddle

Over the rectangle of the points `(q, t)` let the surface `p² = γ (q, t)` be compact and inside
locally a disc, with levels that run through until the time `τ` and are cut afterwards.  By
invariance of domain the profile `γ` is positive on an open set, and each of its zeros at the time
`τ` is a limit of points where it is negative.  As small discs of the surface are connected, the two
edges of the cut converge when the time decreases to `τ`.

## Main definitions

* `FurtherNotions.HaydenSundberg.saddlePiece`, `FurtherNotions.HaydenSundberg.saddleBase`;
* `FurtherNotions.HaydenSundberg.HasInnerDiscs`;
* `FurtherNotions.HaydenSundberg.IsSaddleSurface`.

## Main results

* `FurtherNotions.HaydenSundberg.IsSaddleSurface.exists_edges`.
-/

noncomputable section

open Set Filter Function Topology
open Knot (IsThroughProfile IsCutProfile)

namespace FurtherNotions.HaydenSundberg

/-- The surface `p² = γ (q, t)` over the rectangle of the points `(q, t)`. -/
def saddlePiece (γ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | z.2 ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ z.1 ^ 2 = γ z.2}

/-- The points of the rectangle under the surface. -/
def saddleBase (γ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {y | y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ 0 ≤ γ y}

/-- The surface is locally a disc, over the inside of the rectangle. -/
def HasInnerDiscs (γ : ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ saddlePiece γ, z.2 ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 →
    ∃ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen V ∧ ContinuousOn φ V ∧ InjOn φ V ∧
      (∀ V' ⊆ V, IsOpen V' → ∃ U, IsOpen U ∧ φ '' V' = saddlePiece γ ∩ U) ∧ z ∈ φ '' V

/-- The surface `p² = γ (q, t)` is a saddle at the time `τ`: it is compact and inside locally a
disc, its levels run through before the time `τ` and are cut afterwards. -/
structure IsSaddleSurface (γ : ℝ × ℝ → ℝ) (τ : ℝ) : Prop where
  /-- The saddle is at an inner time. -/
  mem : τ ∈ Ioo (0 : ℝ) 1
  /-- The surface is compact. -/
  isCompact : IsCompact (saddlePiece γ)
  /-- The surface is locally a disc. -/
  hasInnerDiscs : HasInnerDiscs γ
  /-- The levels run through at first. -/
  through : ∀ t ∈ Ico 0 τ, IsThroughProfile fun q => γ (q, t)
  /-- The levels are cut later. -/
  cut : ∀ t ∈ Ioc τ 1, IsCutProfile fun q => γ (q, t)
  /-- At the time of the saddle there is no zero on the sides. -/
  side : 0 < γ (-1, τ) ∧ 0 < γ (1, τ)

variable {γ : ℝ × ℝ → ℝ} {τ : ℝ}

/-- The points under the surface are those where the profile is not negative. -/
theorem snd_image_saddlePiece : Prod.snd '' saddlePiece γ = saddleBase γ := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨hz, h ▸ sq_nonneg _⟩
  · rintro ⟨hy, h⟩
    exact ⟨(√(γ y), y), ⟨hy, Real.sq_sqrt h⟩, rfl⟩

/-- If the surface is compact, then so is the set of points under it. -/
theorem isCompact_saddleBase (h : IsCompact (saddlePiece γ)) : IsCompact (saddleBase γ) :=
  snd_image_saddlePiece ▸ h.image continuous_snd

/-- If the surface is compact, then the profile is continuous on the points under it. -/
theorem continuousOn_saddleBase (h : IsCompact (saddlePiece γ)) : ContinuousOn γ (saddleBase γ) :=
  snd_image_saddlePiece ▸ continuousOn_image_of_isCompact h continuous_snd
    (continuous_fst.pow 2) fun _ hz => hz.2.symm

namespace IsSaddleSurface

variable (h : IsSaddleSurface γ τ)
include h

/-- The points under the surface form a compact set. -/
theorem isCompact_base : IsCompact (saddleBase γ) := isCompact_saddleBase h.isCompact

/-- The profile is continuous on it. -/
theorem continuousOn_base : ContinuousOn γ (saddleBase γ) := continuousOn_saddleBase h.isCompact

/-- Until the time of the saddle the surface lies over the whole width. -/
theorem mem_base {q t : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc 0 τ) :
    (q, t) ∈ saddleBase γ := by
  have h1 : Ico 0 τ ⊆ {s | (q, s) ∈ saddleBase γ} := fun s hs =>
    ⟨⟨hq, hs.1, hs.2.le.trans h.mem.2.le⟩, (h.through s hs q hq).le⟩
  have := (h.isCompact_base.isClosed.preimage (Continuous.prodMk_right q)).closure_subset_iff.2 h1
  rw [closure_Ico h.mem.1.ne] at this
  exact this ht

/-- Where the function is positive, it is so nearby. -/
theorem eventually_pos {y : ℝ × ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (h0 : 0 < γ y) :
    ∀ᶠ y' in 𝓝 y, 0 < γ y' := by
  have hz : (√(γ y), y) ∈ saddlePiece γ :=
    ⟨prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hy, Real.sq_sqrt h0.le⟩
  obtain ⟨V, φ, hV, hφ, hinj, hU, v, hv, hvz⟩ := h.hasInnerDiscs _ hz hy
  have hmem : ∀ v ∈ V, φ v ∈ saddlePiece γ := fun v hv => by
    obtain ⟨U, -, hU⟩ := hU V subset_rfl hV
    exact (hU.subset (mem_image_of_mem φ hv)).1
  have hW : IsOpen (V ∩ φ ⁻¹' {z | 0 < z.1}) :=
    hφ.isOpen_inter_preimage hV (isOpen_lt continuous_const continuous_fst)
  refine mem_of_superset ((Brouwer.isOpen_image_of_injOn_of_finrank_eq (f := fun v => (φ v).2) rfl
    hW (continuous_snd.comp_continuousOn (hφ.mono inter_subset_left)) ?_).mem_nhds
    ⟨v, ⟨hv, ?_⟩, ?_⟩) ?_
  · intro a ha b hb hab
    refine hinj ha.1 hb.1 (Prod.ext ?_ hab)
    have h1 : (φ a).1 ^ 2 = (φ b).1 ^ 2 := by
      rw [(hmem a ha.1).2, (hmem b hb.1).2]
      exact congrArg γ hab
    exact (pow_left_inj₀ ha.2.le hb.2.le two_ne_zero).1 h1
  · show 0 < (φ v).1
    rw [hvz]
    exact Real.sqrt_pos.2 h0
  · simp only [hvz]
  · rintro _ ⟨a, ha, rfl⟩
    show 0 < γ (φ a).2
    rw [← (hmem a ha.1).2]
    exact pow_pos ha.2 2

/-- A zero at the time of the saddle is a limit of points where the function is negative. -/
theorem frequently_neg {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) (h0 : γ (q, τ) = 0) :
    ∃ᶠ y in 𝓝 (q, τ), γ y < 0 := by
  intro hn
  have hy : (q, τ) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := ⟨hq, h.mem⟩
  have hB : saddleBase γ ∈ 𝓝 (q, τ) := by
    filter_upwards [hn, (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hy] with y h1 h2
    exact ⟨prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self h2, not_lt.1 h1⟩
  have hs : ∀ ε : ℝ, ε ^ 2 = 1 → ContinuousOn (fun y => (ε * √(γ y), y)) (saddleBase γ) ∧
      ∀ y ∈ saddleBase γ, (ε * √(γ y), y) ∈ saddlePiece γ := fun ε hε =>
    ⟨(continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn h.continuousOn_base)).prodMk
      continuousOn_id, fun y hy => ⟨hy.1, by
        show (ε * √(γ y)) ^ 2 = _
        rw [mul_pow, hε, one_mul, Real.sq_sqrt hy.2]⟩⟩
  obtain ⟨hc, hm⟩ := hs 1 (one_pow 2)
  have hz : (1 * √(γ (q, τ)), (q, τ)) ∈ saddlePiece γ := hm _ (mem_of_mem_nhds hB)
  obtain ⟨V, φ, hV, hφ, hinj, hU, hzV⟩ := h.hasInnerDiscs _ hz hy
  obtain ⟨U, hUo, hVU⟩ := hU V subset_rfl hV
  -- one sheet, read in the disc
  let W := interior (saddleBase γ) ∩ (fun y => (1 * √(γ y), y)) ⁻¹' U
  have hW : IsOpen W := (hc.mono interior_subset).isOpen_inter_preimage isOpen_interior hUo
  let g : ℝ × ℝ → ℝ × ℝ := fun y => invFunOn φ V (1 * √(γ y), y)
  have hg : ∀ y ∈ W, g y ∈ V ∧ φ (g y) = (1 * √(γ y), y) := fun y hy =>
    have : (1 * √(γ y), y) ∈ φ '' V := hVU ▸ ⟨hm y (interior_subset hy.1), hy.2⟩
    ⟨invFunOn_mem this, invFunOn_eq this⟩
  have hgc : ContinuousOn g W := (continuousOn_open_iff hW).2 fun O hO => by
    obtain ⟨U', hU', hVU'⟩ := hU (V ∩ O) inter_subset_left (hV.inter hO)
    have : W ∩ g ⁻¹' O = W ∩ (fun y => (1 * √(γ y), y)) ⁻¹' U' := by
      ext y
      refine and_congr_right fun hy => ⟨fun hyO => ?_, fun hyU => ?_⟩
      · have : φ (g y) ∈ saddlePiece γ ∩ U' :=
          hVU' ▸ mem_image_of_mem φ ⟨(hg y hy).1, hyO⟩
        rw [(hg y hy).2] at this
        exact this.2
      · obtain ⟨v, hv, hvy⟩ : (1 * √(γ y), y) ∈ φ '' (V ∩ O) :=
          hVU' ▸ ⟨hm y (interior_subset hy.1), hyU⟩
        obtain rfl := hinj (hg y hy).1 hv.1 ((hg y hy).2.trans hvy.symm)
        exact hv.2
    rw [this]
    exact (hc.mono (inter_subset_left.trans interior_subset)).isOpen_inter_preimage hW hU'
  have hgi : InjOn g W := fun a ha b hb hab => by
    have := (hg a ha).2.symm.trans ((congrArg φ hab).trans (hg b hb).2)
    exact congrArg Prod.snd this
  obtain ⟨U', hU', hVU'⟩ := hU (g '' W) (image_subset_iff.2 fun y hy => (hg y hy).1)
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW hgc hgi)
  -- it holds every point nearby, also those of the other sheet
  have hyW : (q, τ) ∈ W := ⟨mem_interior_iff_mem_nhds.2 hB, (hVU.subset hzV).2⟩
  have hzU : (-1 * √(γ (q, τ)), (q, τ)) ∈ U' := by
    have : φ (g (q, τ)) ∈ saddlePiece γ ∩ U' :=
      hVU' ▸ mem_image_of_mem φ (mem_image_of_mem g hyW)
    rw [(hg _ hyW).2] at this
    simpa [h0] using this.2
  obtain ⟨hc', hm'⟩ := hs (-1) (by norm_num)
  have hev : ∀ᶠ y in 𝓝 (q, τ), γ y = 0 := by
    filter_upwards [hB, (hc'.continuousAt hB).preimage_mem_nhds (hU'.mem_nhds hzU)] with y h1 h2
    obtain ⟨_, ⟨y', hy', rfl⟩, he⟩ : (-1 * √(γ y), y) ∈ φ '' (g '' W) := hVU' ▸ ⟨hm' y h1, h2⟩
    rw [(hg y' hy').2] at he
    obtain rfl : y' = y := congrArg Prod.snd he
    have : 1 * √(γ y') = -1 * √(γ y') := congrArg Prod.fst he
    exact (Real.sqrt_eq_zero h1.2).1 (by linarith)
  have hl : Tendsto (fun t => (q, t)) (𝓝[<] τ) (𝓝 (q, τ)) :=
    (Continuous.prodMk_right q).continuousWithinAt
  obtain ⟨t, ht, ht'⟩ := ((hl.eventually hev).and (Ioo_mem_nhdsLT h.mem.1)).exists
  exact (h.through t ⟨ht'.1.le, ht'.2⟩ q (Ioo_subset_Icc_self hq)).ne' ht

/-- The zeros form a closed set. -/
theorem isClosed_zeros : IsClosed (saddleBase γ ∩ γ ⁻¹' {0}) :=
  h.continuousOn_base.preimage_isClosed_of_isClosed h.isCompact_base.isClosed isClosed_singleton

/-- A zero that depends continuously on the time does not oscillate at the time of the saddle: a
small disc of the surface is connected, but would be cut by a level which misses one side. -/
theorem false_of_oscillation {u : ℝ → ℝ} {P P' : ℝ → Set (ℝ × ℝ)}
    (hu : ContinuousOn u (Ioc τ 1))
    (h0 : ∀ t ∈ Ioc τ 1, u t ∈ Ioo (-1 : ℝ) 1 ∧ γ (u t, t) = 0)
    (hP : ∀ s ∈ Ioo τ 1, IsClosed (P s) ∧ IsClosed (P' s) ∧ Disjoint (P s) (P' s) ∧
      (∀ y ∈ saddleBase γ, s ≤ y.2 → y ∈ P s ∪ P' s) ∧ ∀ t ∈ Icc s 1, (u t, t) ∈ P s)
    {a b : ℝ} (hab : a < b) (ha : ∃ᶠ t in 𝓝[>] τ, u t < a) (hb : ∃ᶠ t in 𝓝[>] τ, b < u t)
    (hside : ∃ᶠ s in 𝓝[>] τ, ∀ y ∈ P s, y.1 ∈ Ioo a b → s < y.2) : False := by
  obtain ⟨q, hq⟩ : ∃ q, q ∈ Ioo a b := exists_between hab
  have hfreq : ∀ ε > τ, ∃ t ∈ Ioo τ (min ε 1), u t = q := fun ε hε => by
    have hε' : Ioo τ (min ε 1) ∈ 𝓝[>] τ := Ioo_mem_nhdsGT (lt_min hε h.mem.2)
    obtain ⟨t₁, h1, ht₁⟩ := (ha.and_eventually hε').exists
    obtain ⟨t₂, h2, ht₂⟩ := (hb.and_eventually hε').exists
    have hsub : uIcc t₁ t₂ ⊆ Ioo τ (min ε 1) := ordConnected_Ioo.uIcc_subset ht₁ ht₂
    obtain ⟨t, ht, htq⟩ := intermediate_value_uIcc (hu.mono fun t ht =>
      ⟨(hsub ht).1, (hsub ht).2.le.trans (min_le_right _ _)⟩)
      (mem_uIcc_of_le (h1.trans hq.1).le (hq.2.trans h2).le)
    exact ⟨t, hsub ht, htq⟩
  have hzero : ∀ ε > τ, ∃ t ∈ Ioo τ ε, t < 1 ∧ u t = q ∧ (q, t) ∈ saddleBase γ ∩ γ ⁻¹' {0} :=
    fun ε hε => by
      obtain ⟨t, ht, rfl⟩ := hfreq ε hε
      have ht1 := ht.2.trans_le (min_le_right _ _)
      obtain ⟨h1, h2⟩ := h0 t ⟨ht.1, ht1.le⟩
      exact ⟨t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, ht1, rfl,
        ⟨⟨Ioo_subset_Icc_self h1, h.mem.1.le.trans ht.1.le, ht1.le⟩, h2.ge⟩, h2⟩
  have hq1 : q ∈ Ioo (-1 : ℝ) 1 := by
    obtain ⟨t, ht, ht1, rfl, -⟩ := hzero 1 h.mem.2
    exact (h0 t ⟨ht.1, ht1.le⟩).1
  have hqτ : (q, τ) ∈ saddleBase γ ∩ γ ⁻¹' {0} := by
    refine (h.isClosed_zeros.preimage (Continuous.prodMk_right q)).closure_subset
      (mem_closure_iff_nhds.2 fun N hN => ?_)
    obtain ⟨ε, hε, hN'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (mem_nhdsWithin_of_mem_nhds hN)
    obtain ⟨t, ht, -, -, hz⟩ := hzero ε hε
    exact ⟨t, hN' ht, hz⟩
  -- a small connected piece of the surface
  obtain ⟨V, φ, hV, hφ, -, hU, v, hv, hvz⟩ := h.hasInnerDiscs (0, (q, τ))
    ⟨hqτ.1.1, by simpa using hqτ.2.symm⟩ ⟨hq1, h.mem⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 (hφ.isOpen_inter_preimage hV
    ((isOpen_Ioo (a := a) (b := b)).preimage (continuous_fst.comp continuous_snd))) v
      ⟨hv, by simpa [hvz] using hq⟩
  obtain ⟨U, hUo, hUr⟩ := hU (Metric.ball v r) (fun w hw => (hrV hw).1) Metric.isOpen_ball
  have hUτ : (0, (q, τ)) ∈ U := (hUr.subset ⟨v, Metric.mem_ball_self hr, hvz⟩).2
  have hC : IsPreconnected ((fun w => (φ w).2) '' Metric.ball v r) :=
    (convex_ball v r).isPreconnected.image _
      (continuous_snd.comp_continuousOn (hφ.mono fun w hw => (hrV hw).1))
  have hCD : ∀ y ∈ (fun w => (φ w).2) '' Metric.ball v r, y ∈ saddleBase γ ∧ y.1 ∈ Ioo a b := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨snd_image_saddlePiece ▸ mem_image_of_mem _ (hUr.subset (mem_image_of_mem φ hw)).1,
      (hrV hw).2⟩
  obtain ⟨ε, hε, hεU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (mem_nhdsWithin_of_mem_nhds
    (((Continuous.prodMk_right (0 : ℝ)).comp (Continuous.prodMk_right q)).continuousAt
      (x := τ) |>.preimage_mem_nhds (hUo.mem_nhds hUτ)))
  obtain ⟨t, ht, ht1, htq, hz⟩ := hzero ε hε
  obtain ⟨s, hs, hsτ⟩ := (hside.and_eventually (Ioo_mem_nhdsGT ht.1)).exists
  obtain ⟨hP1, hP2, hdis, hcov, hmem⟩ := hP s ⟨hsτ.1, hsτ.2.trans ht1⟩
  obtain ⟨y, hy, hyP, hy' | hy'⟩ := isPreconnected_closed_iff.1 hC (P s) ({y | y.2 ≤ s} ∪ P' s) hP1
    ((isClosed_le continuous_snd continuous_const).union hP2)
    (fun y hy => by
      rcases le_total y.2 s with hys | hys
      · exact .inr (.inl hys)
      · exact (hcov y (hCD y hy).1 hys).imp_right .inr)
    ⟨(q, t), by
      obtain ⟨w, hw, hwz⟩ := hUr.superset ⟨⟨hz.1.1, by simpa using hz.2.symm⟩, hεU ht⟩
      exact ⟨w, hw, congrArg Prod.snd hwz⟩, htq ▸ hmem t ⟨hsτ.2.le, ht1.le⟩⟩
    ⟨(q, τ), ⟨v, Metric.mem_ball_self hr, congrArg Prod.snd hvz⟩, .inl hsτ.1.le⟩
  · exact (hs y hyP (hCD y hy).2).not_ge hy'
  · exact disjoint_left.1 hdis hyP hy'

/-- **The two edges of the cut** after the time of the saddle depend continuously on the time, and
at the time of the saddle the zeros are the points between their limits. -/
theorem exists_edges : ∃ u v : ℝ → ℝ, ContinuousOn u (Icc τ 1) ∧ ContinuousOn v (Icc τ 1) ∧
    (∀ t ∈ Icc τ 1, -1 < u t ∧ u t ≤ v t ∧ v t < 1) ∧
    (∀ t ∈ Ioc τ 1, u t < v t ∧ ∀ q ∈ Icc (-1 : ℝ) 1,
      (γ (q, t) < 0 ↔ u t < q ∧ q < v t) ∧ (γ (q, t) = 0 ↔ q = u t ∨ q = v t)) ∧
    ∀ q ∈ Icc (-1 : ℝ) 1, γ (q, τ) = 0 ↔ u τ ≤ q ∧ q ≤ v τ := by
  have hcut : ∀ t ∈ Ioc τ 1, ∃ q₁ q₂, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧ ∀ q ∈ Icc (-1 : ℝ) 1,
      (γ (q, t) < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ (q, t) = 0 ↔ q = q₁ ∨ q = q₂) := h.cut
  choose! u v hu huv hv hγ using hcut
  have huI : ∀ t ∈ Ioc τ 1, u t ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨hu t ht, (huv t ht).trans (hv t ht)⟩
  have hvI : ∀ t ∈ Ioc τ 1, v t ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨(hu t ht).trans (huv t ht), hv t ht⟩
  have ht0 : ∀ t ∈ Ioc τ 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨h.mem.1.le.trans ht.1.le, ht.2⟩
  have hu0 : ∀ t ∈ Ioc τ 1, (u t, t) ∈ saddleBase γ ∩ γ ⁻¹' {0} := fun t ht =>
    have h0 := (hγ t ht _ (Ioo_subset_Icc_self (huI t ht))).2.2 (.inl rfl)
    ⟨⟨⟨Ioo_subset_Icc_self (huI t ht), ht0 t ht⟩, h0.ge⟩, h0⟩
  have hv0 : ∀ t ∈ Ioc τ 1, (v t, t) ∈ saddleBase γ ∩ γ ⁻¹' {0} := fun t ht =>
    have h0 := (hγ t ht _ (Ioo_subset_Icc_self (hvI t ht))).2.2 (.inr rfl)
    ⟨⟨⟨Ioo_subset_Icc_self (hvI t ht), ht0 t ht⟩, h0.ge⟩, h0⟩
  -- the edges are continuous
  have hN : ∀ s ∈ Ioc τ 1, ∀ q, u s < q → q < v s → ∀ᶠ t in 𝓝[Ioc τ 1] s, u t < q ∧ q < v t := by
    intro s hs q h1 h2
    have hq : q ∈ Icc (-1 : ℝ) 1 := ⟨(hu s hs).le.trans h1.le, h2.le.trans (hv s hs).le⟩
    have hn : (q, s) ∉ saddleBase γ := fun hn => hn.2.not_gt ((hγ s hs q hq).1.2 ⟨h1, h2⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((h.isCompact_base.isClosed.isOpen_compl.preimage (Continuous.prodMk_right q)).mem_nhds hn)]
      with t ht htn
    exact (hγ t ht q hq).1.1 (not_le.1 fun h0 => htn ⟨⟨hq, ht0 t ht⟩, h0⟩)
  have hC : ∀ s ∈ Ioc τ 1, ∀ K : Set ℝ, IsClosed K → u s ∉ K → v s ∉ K →
      ∀ᶠ t in 𝓝[Ioc τ 1] s, u t ∉ K ∧ v t ∉ K := by
    intro s hs K hK h1 h2
    have hcl : IsClosed (Prod.snd '' (saddleBase γ ∩ γ ⁻¹' {0} ∩ Prod.fst ⁻¹' K)) :=
      ((h.isCompact_base.of_isClosed_subset h.isClosed_zeros inter_subset_left).inter_right
        (hK.preimage continuous_fst)).image continuous_snd |>.isClosed
    have hn : s ∉ Prod.snd '' (saddleBase γ ∩ γ ⁻¹' {0} ∩ Prod.fst ⁻¹' K) := by
      rintro ⟨⟨q, s⟩, ⟨⟨hq, h0⟩, hqK⟩, rfl⟩
      rcases (hγ s hs q hq.1.1).2.1 h0 with rfl | rfl
      · exact h1 hqK
      · exact h2 hqK
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hcl.isOpen_compl.mem_nhds hn)] with t ht htn
    exact ⟨fun hK => htn ⟨_, ⟨hu0 t ht, hK⟩, rfl⟩, fun hK => htn ⟨_, ⟨hv0 t ht, hK⟩, rfl⟩⟩
  have huc : ContinuousOn u (Ioc τ 1) := fun s hs => tendsto_order.2 ⟨fun x hx =>
      (hC s hs (Iic x) isClosed_Iic hx.not_ge (hx.trans (huv s hs)).not_ge).mono fun t ht =>
        not_le.1 ht.1, fun x hx => by
      obtain ⟨q, h1, h2⟩ := exists_between (lt_min hx (huv s hs))
      exact (hN s hs q h1 (h2.trans_le (min_le_right _ _))).mono fun t ht =>
        ht.1.trans (h2.trans_le (min_le_left _ _))⟩
  have hvc : ContinuousOn v (Ioc τ 1) := fun s hs => tendsto_order.2 ⟨fun x hx => by
      obtain ⟨q, h1, h2⟩ := exists_between (max_lt hx (huv s hs))
      exact (hN s hs q ((le_max_right _ _).trans_lt h1) h2).mono fun t ht =>
        ((le_max_left _ _).trans_lt h1).trans ht.2, fun x hx =>
      (hC s hs (Ici x) isClosed_Ici ((huv s hs).trans hx).not_ge hx.not_ge).mono fun t ht =>
        not_le.1 ht.2⟩
  -- they converge
  have hτ : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioo τ 1 := Ioo_mem_nhdsGT h.mem.2
  let A : ℝ → Set (ℝ × ℝ) := fun s => {y | y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc s 1 ∧ y.1 ≤ u y.2}
  let B : ℝ → Set (ℝ × ℝ) := fun s => {y | y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc s 1 ∧ v y.2 ≤ y.1}
  have hsub : ∀ s ∈ Ioo τ 1, MapsTo Prod.snd (Icc (-1 : ℝ) 1 ×ˢ Icc s 1) (Ioc τ 1) :=
    fun s hs y hy => ⟨hs.1.trans_le hy.2.1, hy.2.2⟩
  have hA : ∀ s ∈ Ioo τ 1, IsClosed (A s) := fun s hs =>
    (isClosed_Icc.prod isClosed_Icc).isClosed_le continuousOn_fst
      (huc.comp continuousOn_snd (hsub s hs))
  have hB : ∀ s ∈ Ioo τ 1, IsClosed (B s) := fun s hs =>
    (isClosed_Icc.prod isClosed_Icc).isClosed_le (hvc.comp continuousOn_snd (hsub s hs))
      continuousOn_fst
  have hAB : ∀ s ∈ Ioo τ 1, Disjoint (A s) (B s) := fun s hs => disjoint_left.2 fun y hy hy' =>
    (hy.2.trans_lt (huv _ (hsub s hs hy.1))).not_ge hy'.2
  have hcov : ∀ s ∈ Ioo τ 1, ∀ y ∈ saddleBase γ, s ≤ y.2 → y ∈ A s ∪ B s := fun s hs y hy hys => by
    have hy' : y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc s 1 := ⟨hy.1.1, hys, hy.1.2.2⟩
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hy.2.not_gt ((hγ _ (hsub s hs hy') _ hy.1.1).1.2
      ⟨not_le.1 fun h' => hn.1 ⟨hy', h'⟩, not_le.1 fun h' => hn.2 ⟨hy', h'⟩⟩)
  have hsτ : ∀ s ∈ Ioo τ 1, ∀ t ∈ Icc s 1, t ∈ Ioc τ 1 := fun s hs t ht =>
    ⟨hs.1.trans_le ht.1, ht.2⟩
  have hbdd : ∀ w : ℝ → ℝ, (∀ t ∈ Ioc τ 1, w t ∈ Ioo (-1 : ℝ) 1) →
      IsBoundedUnder (· ≤ ·) (𝓝[>] τ) w ∧ IsBoundedUnder (· ≥ ·) (𝓝[>] τ) w := fun w hw =>
    ⟨isBoundedUnder_of_eventually_le (a := 1) (hτ.mono fun t ht => (hw t ⟨ht.1, ht.2.le⟩).2.le),
      isBoundedUnder_of_eventually_ge (a := -1) (hτ.mono fun t ht => (hw t ⟨ht.1, ht.2.le⟩).1.le)⟩
  obtain ⟨a, ha⟩ : ∃ a, Tendsto u (𝓝[>] τ) (𝓝 a) :=
    tendsto_of_no_upcrossings dense_univ (fun a _ b _ hab hf =>
      h.false_of_oscillation huc (fun t ht => ⟨huI t ht, (hu0 t ht).2⟩)
        (fun s hs => ⟨hA s hs, hB s hs, hAB s hs, hcov s hs, fun t ht =>
          ⟨⟨Ioo_subset_Icc_self (huI t (hsτ s hs t ht)), ht⟩, le_rfl⟩⟩) hab hf.1 hf.2
        (hf.1.mono fun s hs y hy hab => hy.1.2.1.lt_of_ne fun he =>
          (hab.1.trans_le hy.2).not_gt (he ▸ hs))) (hbdd u huI).1 (hbdd u huI).2
  obtain ⟨b, hb⟩ : ∃ b, Tendsto v (𝓝[>] τ) (𝓝 b) :=
    tendsto_of_no_upcrossings dense_univ (fun a _ b _ hab hf =>
      h.false_of_oscillation hvc (fun t ht => ⟨hvI t ht, (hv0 t ht).2⟩)
        (fun s hs => ⟨hB s hs, hA s hs, (hAB s hs).symm, fun y hy hys => (hcov s hs y hy hys).symm,
          fun t ht => ⟨⟨Ioo_subset_Icc_self (hvI t (hsτ s hs t ht)), ht⟩, le_rfl⟩⟩) hab hf.1 hf.2
        (hf.2.mono fun s hs y hy hab => hy.1.2.1.lt_of_ne fun he =>
          (hy.2.trans_lt hab.2).not_gt (he ▸ hs))) (hbdd v hvI).1 (hbdd v hvI).2
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] τ) (𝓝 τ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : ∀ (w : ℝ → ℝ) (c : ℝ), (∀ t ∈ Ioc τ 1, (w t, t) ∈ saddleBase γ ∩ γ ⁻¹' {0}) →
      Tendsto w (𝓝[>] τ) (𝓝 c) → c ∈ Ioo (-1 : ℝ) 1 ∧ γ (c, τ) = 0 := fun w c hw hc => by
    obtain ⟨h1, h2⟩ := h.isClosed_zeros.mem_of_tendsto (hc.prodMk_nhds hid)
      (hτ.mono fun t ht => hw t ⟨ht.1, ht.2.le⟩)
    refine ⟨⟨h1.1.1.1.lt_of_ne' fun he => ?_, h1.1.1.2.lt_of_ne fun he => ?_⟩, h2⟩
    · exact (he ▸ h.side.1).ne' h2
    · exact (he ▸ h.side.2).ne' h2
  obtain ⟨haI, ha0⟩ := hlim u a hu0 ha
  obtain ⟨hbI, hb0⟩ := hlim v b hv0 hb
  have hab : a ≤ b := le_of_tendsto_of_tendsto ha hb (hτ.mono fun t ht =>
    (huv t ⟨ht.1, ht.2.le⟩).le)
  have hzero : ∀ q ∈ Icc (-1 : ℝ) 1, γ (q, τ) = 0 ↔ a ≤ q ∧ q ≤ b := by
    intro q hq
    have hD := h.mem_base hq ⟨h.mem.1.le, le_rfl⟩
    refine ⟨fun h0 => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have hqI : q ∈ Ioo (-1 : ℝ) 1 := ⟨hq.1.lt_of_ne fun he => (he ▸ h.side.1).ne' h0,
        hq.2.lt_of_ne fun he => (he ▸ h.side.2).ne' h0⟩
      by_contra hn
      have hev : ∀ᶠ y : ℝ × ℝ in 𝓝 (q, τ), τ < y.2 → ¬(u y.2 < y.1 ∧ y.1 < v y.2) := by
        rcases not_and_or.1 hn with hn | hn
        · obtain ⟨c, h1, h2⟩ := exists_between (not_le.1 hn)
          filter_upwards [continuous_snd.continuousAt.eventually (eventually_nhdsWithin_iff.1
            (ha.eventually (lt_mem_nhds h2))), continuous_fst.continuousAt.eventually
            (gt_mem_nhds h1)] with y hy hy' hyτ hyc
          exact (hyc.1.trans hy').not_gt (hy hyτ)
        · obtain ⟨c, h1, h2⟩ := exists_between (not_le.1 hn)
          filter_upwards [continuous_snd.continuousAt.eventually (eventually_nhdsWithin_iff.1
            (hb.eventually (gt_mem_nhds h1))), continuous_fst.continuousAt.eventually
            (lt_mem_nhds h2)] with y hy hy' hyτ hyc
          exact (hy'.trans hyc.2).not_gt (hy hyτ)
      refine h.frequently_neg hqI h0 ?_
      filter_upwards [hev, (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show (q, τ) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨hqI, h.mem⟩)] with y h1 h2 hneg
      rcases le_or_gt y.2 τ with h' | h'
      · exact (h.mem_base (Ioo_subset_Icc_self h2.1) ⟨h2.2.1.le, h'⟩).2.not_gt hneg
      · exact h1 h' ((hγ y.2 ⟨h', h2.2.2.le⟩ y.1 (Ioo_subset_Icc_self h2.1)).1.1 hneg)
    · rcases h1.eq_or_lt with rfl | h1
      · exact ha0
      rcases h2.eq_or_lt with rfl | h2
      · exact hb0
      refine (hD.2.eq_or_lt.resolve_right fun hpos => ?_).symm
      have hev := (tendsto_const_nhds.prodMk_nhds hid).eventually
        (h.eventually_pos (y := (q, τ)) ⟨⟨haI.1.trans h1, h2.trans hbI.2⟩, h.mem⟩ hpos)
      obtain ⟨t, ⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩ := (((ha.eventually (gt_mem_nhds h1)).and
        (hb.eventually (lt_mem_nhds h2))).and hev |>.and hτ).exists
      exact ht3.not_gt ((hγ t ⟨ht4.1, ht4.2.le⟩ q hq).1.2 ⟨ht1, ht2⟩)
  have hupd : ∀ (w : ℝ → ℝ) (c : ℝ), ContinuousOn w (Ioc τ 1) → Tendsto w (𝓝[>] τ) (𝓝 c) →
      ContinuousOn (update w τ c) (Icc τ 1) := fun w c hw hc =>
    continuousOn_update_iff.2 ⟨by rwa [Icc_sdiff_left], fun _ => by
      rw [Icc_sdiff_left]
      exact hc.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩
  have hne : ∀ (w : ℝ → ℝ) (c t : ℝ), t ∈ Ioc τ 1 → update w τ c t = w t := fun w c t ht =>
    update_of_ne ht.1.ne' _ _
  refine ⟨update u τ a, update v τ b, hupd u a huc ha, hupd v b hvc hb, fun t ht => ?_,
    fun t ht => ?_, fun q hq => ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h'
    · simpa using ⟨haI.1, hab, hbI.2⟩
    · rw [hne _ _ _ ⟨h', ht.2⟩, hne _ _ _ ⟨h', ht.2⟩]
      exact ⟨hu t ⟨h', ht.2⟩, (huv t ⟨h', ht.2⟩).le, hv t ⟨h', ht.2⟩⟩
  · rw [hne _ _ _ ht, hne _ _ _ ht]
    exact ⟨huv t ht, hγ t ht⟩
  · rw [update_self, update_self]
    exact hzero q hq

end IsSaddleSurface

end FurtherNotions.HaydenSundberg

end

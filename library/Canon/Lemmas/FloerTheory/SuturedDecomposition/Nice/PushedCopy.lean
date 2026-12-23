/-
The copy of a surface in its double, pushed down to the corners.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.FirstStageData

/-!
# The pushed copy

In the double of a surface along straightened collars the first copy is pushed, in each band, down
to a dip of the depth.  It is an open embedding that agrees with the copy on the edges, and the
closed image of the region adds to the image of the region only points of the dips over the angles
inside.

## Main definitions and results

* `FarFloer.Sutured.pushedCopy`: the pushed copy.
* `FarFloer.Sutured.isOpenEmbedding_pushedCopy`, `FarFloer.Sutured.pushedCopy_of_mem_edge`.
* `FarFloer.Sutured.closure_image_region_subset`, `FarFloer.Sutured.interior_closure_image_region`.
-/

noncomputable section

open Set Filter Function Topology Surface
open scoped Manifold ContDiff ComplexConjugate

namespace FarFloer.Sutured

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {C : _root_.Sutured.SurfaceCut S} {ι : Type} [Finite ι] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] {G : StraightEnds C ι} (d : DoubledCollars G.collars Y)
  (dip : ι → ℝ → ℝ → ℝ)

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem SamePoint.eq_band {i : ι} {z w : ℂ} (hz : z ∈ bandStrip) (hw : w ∈ bandStrip)
    (h : SamePoint z w) : d.band i z = d.band i w :=
  (d.band_eq_iff i i z hz w hw).2 ⟨rfl, h⟩

theorem mem_bandStrip {w : ℂ} (h1 : -1 < w.re) (h2 : w.re < 1) : w ∈ bandStrip :=
  abs_lt.2 ⟨h1, h2⟩

theorem abs_re_of_mem_bandStrip {w : ℂ} (hw : w ∈ bandStrip) : -1 < w.re ∧ w.re < 1 :=
  abs_lt.1 hw

theorem add_collarTurn_samePoint (w : ℂ) : SamePoint (w + collarTurn) w :=
  ⟨by simp, by simp⟩

theorem exists_reduced (θ : ℝ) :
    ∃ θ' ∈ Icc 0 (2 * Real.pi), Circle.exp θ' = Circle.exp θ ∧ ∃ k : ℤ, θ' = θ + k * (2 * Real.pi) := by
  refine ⟨toIcoMod Real.two_pi_pos 0 θ,
    ⟨(toIcoMod_mem_Ico Real.two_pi_pos 0 θ).1, by
      linarith [(toIcoMod_mem_Ico Real.two_pi_pos 0 θ).2]⟩, ?_, ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩⟩
  · refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast; ring
  · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast; ring

open Classical in
/-- What the pushed copy is on a collar, made periodic off the collar. -/
def pushedBand (i : ι) (z : ℂ) : Y :=
  if z ∈ collarStrip then d.band i (collarPush (dip i) z) else d.band i 0

/-- The pushed copy of the surface. -/
def pushedCopy : S → Y := G.collars.glue (pushedBand d dip) d.j

/-- The points of the dips over the angles inside. -/
def dipPoints : Set Y :=
  ⋃ i, d.band i '' {w | w.im ∈ closure (G.inside i) ∧ w.re = dip i 0 w.im / 8}

variable {dip} (hdip : ∀ i, IsDip (dip i))
include hdip

omit [Finite ι] in
theorem collarPush_mem_bandStrip {i : ι} {z : ℂ} (hz : z ∈ collarStrip) :
    collarPush (dip i) z ∈ bandStrip :=
  abs_lt.2 ⟨by linarith [(hdip i).neg_lt_collarPush_re hz.1.le],
    ((hdip i).collarPush_mem_iff hz.1.le).2 hz.2⟩

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem pushedBand_periodic (i : ι) (z : ℂ) :
    pushedBand d dip i (z + collarTurn) = pushedBand d dip i z := by
  classical
  have h : z + collarTurn ∈ collarStrip ↔ z ∈ collarStrip := by simp [collarStrip]
  unfold pushedBand
  by_cases hz : z ∈ collarStrip
  · rw [if_pos hz, if_pos (h.2 hz), (hdip i).collarPush_periodic]
    have hw := collarPush_mem_bandStrip hdip (i := i) hz
    exact (add_collarTurn_samePoint _).eq_band d
      (show |(collarPush (dip i) z + collarTurn).re| < 1 by simpa [bandStrip] using hw) hw
  · rw [if_neg hz, if_neg (mt h.1 hz)]

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem pushedCopy_map (i : ι) {z : ℂ} (hz : z ∈ collarStrip) :
    pushedCopy d dip (G.collars.map i z) = d.band i (collarPush (dip i) z) := by
  rw [pushedCopy, G.collars.glue_map (pushedBand_periodic d hdip) _ i hz, pushedBand, if_pos hz]

omit hdip [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem pushedCopy_of_notMem {p : S} (hp : p ∉ G.collars.below 1) :
    pushedCopy d dip p = d.j p :=
  EndCollars.glue_of_notMem _ hp

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem pushedBand_eq (i : ι) {z : ℂ} (hz : z ∈ collarStrip) (hr : 1 / 2 ≤ z.re) :
    pushedBand d dip i z = d.j (G.collars.map i z) := by
  rw [pushedBand, if_pos hz, (hdip i).collarPush_eq (by linarith), d.band_eq i z hz]

omit [RiemannSurface Y] in
theorem contMDiff_pushedCopy : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pushedCopy d dip) := by
  refine G.collars.contMDiff_glue (pushedBand_periodic d hdip) (fun i z hz => ?_) d.contMDiff_j
    (show (1 / 2 : ℝ) < 1 by norm_num) fun i z hz hr => pushedBand_eq d hdip i hz hr
  have hev : pushedBand d dip i =ᶠ[𝓝 z] d.band i ∘ collarPush (dip i) := by
    filter_upwards [isOpen_collarStrip.mem_nhds hz] with w hw
    exact if_pos hw
  refine (ContMDiffAt.congr_of_eventuallyEq ?_ hev).contMDiffWithinAt
  exact ((d.contMDiffOn_band i).contMDiffAt (isOpen_bandStrip.mem_nhds
    (collarPush_mem_bandStrip hdip hz))).comp z ((hdip i).contDiffAt_collarPush hz.1).contMDiffAt

omit [RiemannSurface Y] in
theorem det_pushedCopy_pos (p : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pushedCopy d dip) p : ℂ →L[ℝ] ℂ).det := by
  by_cases hp : p ∈ G.collars.upTo (1 / 2)
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
    have hzs : z ∈ collarStrip := ⟨hz.1, by linarith [hz.2]⟩
    have hev : pushedCopy d dip ∘ G.collars.map i =ᶠ[𝓝 z] d.band i ∘ collarPush (dip i) := by
      filter_upwards [isOpen_collarStrip.mem_nhds hzs] with w hw
      exact pushedCopy_map d hdip i hw
    have hc := ((G.collars.contMDiffOn i).contMDiffAt
      (isOpen_collarStrip.mem_nhds hzs)).mdifferentiableAt (by simp)
    have hP := ((hdip i).contDiffAt_collarPush hzs.1).contMDiffAt.mdifferentiableAt (by simp)
    have hb := ((d.contMDiffOn_band i).contMDiffAt (isOpen_bandStrip.mem_nhds
      (collarPush_mem_bandStrip hdip (i := i) hzs))).mdifferentiableAt (by simp)
    have h1 := FloerAnalysis.det_mfderiv_comp
      ((contMDiff_pushedCopy d hdip _).mdifferentiableAt (by simp)) hc
    have h2 := FloerAnalysis.det_mfderiv_comp hb hP
    rw [hev.mfderiv_eq] at h1
    rw [h1, mfderiv_eq_fderiv] at h2
    have h3 : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) (collarPush (dip i) z) : ℂ →L[ℝ] ℂ).det *
        (fderiv ℝ (collarPush (dip i)) z).det :=
      mul_pos (d.det_band_pos i _ (collarPush_mem_bandStrip hdip hzs))
        ((hdip i).det_collarPush_pos hzs.1)
    exact pos_of_mul_pos_left (h3.trans_eq h2.symm) (G.collars.det_pos i z hzs).le
  · have hev : pushedCopy d dip =ᶠ[𝓝 p] d.j := by
      filter_upwards [(G.collars.isClosed_upTo (by norm_num)).isOpen_compl.mem_nhds hp] with q hq
      exact G.collars.glue_of_notMem_upTo (pushedBand_periodic d hdip)
        (fun i z hz hr => pushedBand_eq d hdip i hz hr) hq
    rw [hev.mfderiv_eq]
    exact d.det_j_pos p

omit hdip [Finite ι] [RiemannSurface S] [RiemannSurface Y] in
/-- A point of a band is in the first copy when its depth is positive. -/
theorem band_mem_range_iff (i : ι) {w : ℂ} (hw : w ∈ bandStrip) :
    d.band i w ∈ range d.j ↔ 0 < w.re := by
  refine ⟨fun ⟨p, hp⟩ => ?_, fun h => ⟨_, (d.band_eq i w ⟨h, (abs_re_of_mem_bandStrip hw).2⟩).symm⟩⟩
  by_contra! h
  rcases h.lt_or_eq with hlt | heq
  · have hw' : -conj w ∈ collarStrip := by
      simp [collarStrip]; exact ⟨hlt, by linarith [(abs_re_of_mem_bandStrip hw).1]⟩
    have h1 : d.τ (d.j p) = d.j (G.collars.map i (-conj w)) := by
      rw [hp, d.τ_band i w hw, d.band_eq i _ hw']
    exact d.notMem_range p (by rw [h1]; exact mem_range_self _)
  · have h1 : d.τ (d.j p) = d.j p := by
      rw [hp, d.τ_band i w hw]
      exact SamePoint.eq_band d (show |(-conj w).re| < 1 by simpa [bandStrip] using hw) hw
        ⟨by simp [heq], by simp⟩
    exact d.notMem_range p (by rw [h1]; exact mem_range_self _)

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem injective_pushedCopy : Injective (pushedCopy d dip) := by
  have hcross : ∀ p q, p ∈ G.collars.below 1 → q ∉ G.collars.below 1 →
      pushedCopy d dip p ≠ pushedCopy d dip q := by
    intro p q hp hq h
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
    have hw := collarPush_mem_bandStrip hdip (i := i) hz
    rw [pushedCopy_map d hdip i hz, pushedCopy_of_notMem d hq] at h
    have hpos := (band_mem_range_iff d i hw).1 (h ▸ mem_range_self _)
    have hws : collarPush (dip i) z ∈ collarStrip := ⟨hpos, (abs_re_of_mem_bandStrip hw).2⟩
    rw [d.band_eq i _ hws] at h
    exact hq (d.isOpenEmbedding.injective h ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ hws⟩)
  intro p q h
  by_cases hp : p ∈ G.collars.below 1 <;> by_cases hq : q ∈ G.collars.below 1
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨i', z', hz', rfl⟩ := mem_iUnion.1 hq
    rw [pushedCopy_map d hdip i hz, pushedCopy_map d hdip i' hz'] at h
    obtain ⟨rfl, hre, him⟩ := (d.band_eq_iff i i' _ (collarPush_mem_bandStrip hdip hz) _
      (collarPush_mem_bandStrip hdip hz')).1 h
    simp only [collarPush_im] at him
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 him
    refine (G.collars.eq_iff i i z hz z' hz').2 ⟨rfl, ?_, him⟩
    refine ((hdip i).strictMonoOn_push z'.im).injOn hz.1.le hz'.1.le ?_
    simp only [collarPush_re] at hre
    rwa [hk, show dip i (collarStage z.re) (z'.im + k * (2 * Real.pi)) =
      dip i (collarStage z.re) z'.im from ((hdip i).periodic _).int_mul k _] at hre
  · exact absurd h (hcross p q hp hq)
  · exact absurd h.symm (hcross q p hq hp)
  · rw [pushedCopy_of_notMem d hp, pushedCopy_of_notMem d hq] at h
    exact d.isOpenEmbedding.injective h

theorem isOpenEmbedding_pushedCopy [Nonempty S] : IsOpenEmbedding (pushedCopy d dip) := by
  obtain ⟨e, hes, hec, -⟩ := FloerAnalysis.exists_openPartialHomeomorph_of_det_pos isOpen_univ
    (contMDiff_pushedCopy d hdip).contMDiffOn (injective_pushedCopy d hdip).injOn
    fun x _ => det_pushedCopy_pos d hdip x
  exact hec ▸ e.isOpenEmbedding hes

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem band_mem_range_pushedCopy_iff (i : ι) {w : ℂ} (hw : w ∈ bandStrip) :
    d.band i w ∈ range (pushedCopy d dip) ↔ dip i 0 w.im / 8 < w.re := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases hpb : p ∈ G.collars.below 1
    · obtain ⟨i', z, hz, rfl⟩ := mem_iUnion.1 hpb
      rw [pushedCopy_map d hdip i' hz] at hp
      obtain ⟨rfl, hre, him⟩ := (d.band_eq_iff i' i _ (collarPush_mem_bandStrip hdip hz) w hw).1 hp
      simp only [collarPush_im] at him
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 him
      have h := ((hdip i').image_collarPush.subset ⟨z, hz, rfl⟩).1
      rw [collarPush_im, hk, show dip i' 0 (w.im + k * (2 * Real.pi)) = dip i' 0 w.im from
        ((hdip i').periodic 0).int_mul k _] at h
      exact h.trans_eq hre
    · rw [pushedCopy_of_notMem d hpb] at hp
      have hpos := (band_mem_range_iff d i hw).1 (hp ▸ mem_range_self _)
      have := (hdip i).mono 0 1 w.im le_rfl zero_le_one
      rw [(hdip i).apply_one] at this
      linarith
  · intro h
    obtain ⟨z, hz, rfl⟩ : w ∈ collarPush (dip i) '' collarStrip := by
      rw [(hdip i).image_collarPush]
      exact ⟨h, (abs_re_of_mem_bandStrip hw).2⟩
    exact ⟨_, pushedCopy_map d hdip i hz⟩

variable (hline : ∀ i c, ∀ a ∈ G.line c i, dip i 0 a = 0)
include hline

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
/-- **On the edges the pushed copy is the copy.** -/
theorem pushedCopy_of_mem_edge {c : Bool} {p : S} (hp : p ∈ edgeOf C c) :
    pushedCopy d dip p = d.j p := by
  by_cases hpb : p ∈ G.collars.below 1
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hpb
    obtain ⟨a, ha, hza⟩ := (G.mem_edge c i z hz).1 hp
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hza
    have hs : collarStage z.re ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have h0 : dip i 0 z.im = 0 := by
      rw [hk, show dip i 0 (a + k * (2 * Real.pi)) = dip i 0 a from
        ((hdip i).periodic 0).int_mul k _, hline i c a ha]
    have h1 : dip i (collarStage z.re) z.im = 0 := le_antisymm
      (((hdip i).mono _ 1 z.im hs.1 hs.2).trans_eq ((hdip i).apply_one _))
      (h0.symm.trans_le ((hdip i).mono 0 _ z.im le_rfl hs.1))
    rw [pushedCopy_map d hdip i hz, ← d.band_eq i z hz]
    exact congrArg (d.band i) (Complex.ext (by simp [h1]) (by simp))
  · exact pushedCopy_of_notMem d hpb

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
/-- **The completed edges in the pushed copy are the edges.** -/
theorem image_edge (c : Bool) : pushedCopy d dip '' edgeOf C c =
    range (pushedCopy d dip) ∩ d.completed (G.line c) (edgeOf C c) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_range_self _, Or.inl (Or.inl ⟨p, hp, (pushedCopy_of_mem_edge d hdip hline hp).symm⟩)⟩
  · rintro y ⟨hy, (⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨i, a, ha, rfl⟩⟩
    · exact ⟨p, hp, pushedCopy_of_mem_edge d hdip hline hp⟩
    · obtain ⟨q, hq⟩ := hy
      by_cases hqb : q ∈ G.collars.below 1
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hqb
        rw [pushedCopy_map d hdip i hz] at hq
        set w := collarPush (dip i) z
        have hw := collarPush_mem_bandStrip hdip (i := i) hz
        have hgt : dip i 0 w.im / 8 < w.re :=
          ((hdip i).image_collarPush.subset ⟨z, hz, rfl⟩).1
        have hτ : d.j p = d.band i (-conj w) := by rw [← d.τ_band i w hw, hq, d.involutive]
        have hw' : -conj w ∈ bandStrip := by
          show |(-conj w).re| < 1
          rw [Complex.neg_re, Complex.conj_re, abs_neg]
          exact hw
        have hpos := (band_mem_range_iff d i hw').1 (hτ ▸ mem_range_self _)
        have hws : -conj w ∈ collarStrip := ⟨hpos, (abs_re_of_mem_bandStrip hw').2⟩
        rw [d.band_eq i _ hws] at hτ
        obtain ⟨a, ha, he⟩ := (G.mem_edge c i _ hws).1 (d.isOpenEmbedding.injective hτ ▸ hp)
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
        have him : w.im = a + k * (2 * Real.pi) := by simpa using hk
        rw [him, show dip i 0 (a + k * (2 * Real.pi)) = dip i 0 a from
          ((hdip i).periodic 0).int_mul k _, hline i c a ha] at hgt
        simp at hpos
        linarith
      · rw [pushedCopy_of_notMem d hqb] at hq
        exact absurd ⟨q, hq⟩ (d.notMem_range p)
    · have h := (band_mem_range_pushedCopy_iff d hdip i
        (show |((a : ℂ) * Complex.I).re| < 1 by simp)).1 hy
      simp [hline i c a ha] at h

omit hline

/-- A closed set that holds the image of the region, given by depths in the bands. -/
def regionHull : Set Y :=
  pushedCopy d dip '' (C.region \ G.collars.below (1 / 4)) ∪
    ⋃ i, d.band i '' {w | w.im ∈ closure (G.inside i) ∧ w.im ∈ Icc 0 (2 * Real.pi) ∧
      dip i 0 w.im / 8 ≤ w.re ∧ w.re ≤ 1 / 2}

omit hdip [Finite ι] [RiemannSurface S] in
theorem mem_closure_inside_add (i : ι) (θ : ℝ) (k : ℤ) :
    θ + k * (2 * Real.pi) ∈ closure (G.inside i) ↔ θ ∈ closure (G.inside i) := by
  have h : ∀ x, x + k * (2 * Real.pi) ∈ G.inside i ↔ x ∈ G.inside i := fun x =>
    iff_of_eq ((show Periodic (fun t => t ∈ G.inside i) (2 * Real.pi) from fun t =>
      propext (G.periodic_inside i t)).int_mul k x)
  have hpre : (fun x => x + k * (2 * Real.pi)) ⁻¹' G.inside i = G.inside i := Set.ext h
  conv_rhs =>
    rw [← hpre, show (fun x : ℝ => x + k * (2 * Real.pi)) =
      ⇑(Homeomorph.addRight ((k : ℝ) * (2 * Real.pi))) from rfl, ← Homeomorph.preimage_closure]
  rfl

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem image_region_subset_regionHull :
    pushedCopy d dip '' C.region ⊆ regionHull d (dip := dip) := by
  rintro _ ⟨p, hp, rfl⟩
  by_cases hpb : p ∈ G.collars.below (1 / 4)
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hpb
    have hzs : z ∈ collarStrip := ⟨hz.1, by linarith [hz.2]⟩
    obtain ⟨θ, hθ, he, k, hk⟩ := exists_reduced z.im
    set w : ℂ := ((collarPush (dip i) z).re : ℂ) + (θ : ℂ) * Complex.I
    have hwre : w.re = (collarPush (dip i) z).re := by simp [w]
    have hwim : w.im = θ := by simp [w]
    have hv := collarPush_mem_bandStrip hdip (i := i) hzs
    refine Or.inr (mem_iUnion.2 ⟨i, w, ⟨?_, hwim ▸ hθ, ?_, ?_⟩, ?_⟩)
    · rw [hwim, hk, mem_closure_inside_add]
      exact (G.mem_region i z hzs).1 hp
    · rw [hwim, hwre, hk, show dip i 0 (z.im + k * (2 * Real.pi)) = dip i 0 z.im from
        ((hdip i).periodic 0).int_mul k _]
      have := ((hdip i).image_collarPush.subset ⟨z, hzs, rfl⟩).1
      rw [collarPush_im] at this
      exact this.le
    · rw [hwre, collarPush_re]
      have := (hdip i).mono (collarStage z.re) 1 z.im (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
      rw [(hdip i).apply_one] at this
      linarith [hz.2]
    · rw [pushedCopy_map d hdip i hzs]
      exact SamePoint.eq_band d (show |w.re| < 1 from hwre.symm ▸ hv) hv
        ⟨hwre, by rw [hwim, he, collarPush_im]⟩
  · exact Or.inl ⟨p, ⟨hp, hpb⟩, rfl⟩

theorem isClosed_regionHull : IsClosed (regionHull d (dip := dip)) := by
  refine (((G.collars.isCompact_compl (1 / 4) ⟨by norm_num, by norm_num⟩).inter_left
    C.isClosed_region).image (contMDiff_pushedCopy d hdip).continuous).isClosed.union
      (isClosed_iUnion_of_finite fun i => ?_)
  refine (IsCompact.image_of_continuousOn ?_ ((d.contMDiffOn_band i).continuousOn.mono ?_)).isClosed
  · refine ((isCompact_Icc (a := (-(1 / 8) : ℝ)) (b := 1 / 2)).reProdIm
      (isCompact_Icc (a := 0) (b := 2 * Real.pi))).of_isClosed_subset ?_ fun w hw => ⟨⟨?_, hw.2.2.2⟩, hw.2.1⟩
    · exact (isClosed_closure.preimage Complex.continuous_im).inter
        ((isClosed_Icc.preimage Complex.continuous_im).inter
          ((isClosed_le (((hdip i).continuous.comp
            (continuous_const.prodMk Complex.continuous_im)).div_const 8) Complex.continuous_re).inter
              (isClosed_le Complex.continuous_re continuous_const)))
    · have := (hdip i).neg_one_lt w.im
      linarith [hw.2.2.1]
  · intro w hw
    have := (hdip i).neg_one_lt w.im
    exact mem_bandStrip (by linarith [hw.2.2.1]) (by linarith [hw.2.2.2])

omit [RiemannSurface S] [Finite ι] [RiemannSurface Y] in
theorem regionHull_subset :
    regionHull d (dip := dip) ⊆ pushedCopy d dip '' C.region ∪ dipPoints d dip := by
  rintro y (⟨p, hp, rfl⟩ | hy)
  · exact Or.inl ⟨p, hp.1, rfl⟩
  · obtain ⟨i, w, ⟨hw1, -, hw3, hw4⟩, rfl⟩ := mem_iUnion.1 hy
    rcases hw3.lt_or_eq with hlt | heq
    · obtain ⟨z, hz, rfl⟩ : w ∈ collarPush (dip i) '' collarStrip := by
        rw [(hdip i).image_collarPush]
        exact ⟨hlt, by linarith⟩
      refine Or.inl ⟨_, (G.mem_region i z hz).2 ?_, pushedCopy_map d hdip i hz⟩
      simpa using hw1
    · exact Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw1, heq.symm⟩, rfl⟩)

/-- **The closed image of the region** adds only points of the dips. -/
theorem closure_image_region_subset : closure (pushedCopy d dip '' C.region) ⊆
    pushedCopy d dip '' C.region ∪ dipPoints d dip :=
  (closure_minimal (image_region_subset_regionHull d hdip) (isClosed_regionHull d hdip)).trans
    (regionHull_subset d hdip)

/-- **Its interior is the image of the interior.** -/
theorem interior_closure_image_region [Nonempty S] :
    interior (closure (pushedCopy d dip '' C.region)) = pushedCopy d dip '' interior C.region := by
  have he := isOpenEmbedding_pushedCopy d hdip
  refine Subset.antisymm ?_ (interior_maximal ((image_mono interior_subset).trans subset_closure)
    (he.isOpenMap _ isOpen_interior))
  intro y hy
  rcases closure_image_region_subset d hdip (interior_subset hy) with ⟨p, -, rfl⟩ | hdp
  · refine mem_image_of_mem _ ?_
    refine interior_maximal ?_ (isOpen_interior.preimage he.continuous) hy
    intro q hq
    have hq' := interior_subset hq
    have h : q ∈ pushedCopy d dip ⁻¹' closure (pushedCopy d dip '' C.region) := hq'
    rwa [← he.isEmbedding.isInducing.closure_eq_preimage_closure_image,
      C.isClosed_region.closure_eq] at h
  · exfalso
    obtain ⟨i, w, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hdp
    have h0 := (hdip i).neg_one_lt w.im
    have h1 := (hdip i).mono 0 1 w.im le_rfl zero_le_one
    rw [(hdip i).apply_one] at h1
    have hwb : w ∈ bandStrip := mem_bandStrip (by linarith) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (isOpen_bandStrip.mem_nhds hwb)
      (((d.contMDiffOn_band i).continuousOn.continuousAt
        (isOpen_bandStrip.mem_nhds hwb)).preimage_mem_nhds (isOpen_interior.mem_nhds hy)))
    set w' : ℂ := w - ((δ / 2 : ℝ) : ℂ)
    obtain ⟨hwb', hy'⟩ := hball (show w' ∈ Metric.ball w δ by
      rw [Metric.mem_ball, dist_eq_norm, show w' - w = -((δ / 2 : ℝ) : ℂ) by simp [w'], norm_neg,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
    have hlt : w'.re < dip i 0 w'.im / 8 := by
      simp [w', hw]; linarith
    rcases closure_image_region_subset d hdip (interior_subset hy') with ⟨p, -, hp⟩ | hdp'
    · have := (band_mem_range_pushedCopy_iff d hdip i hwb').1 ⟨p, hp⟩
      linarith
    · obtain ⟨i', v, ⟨-, hv⟩, he'⟩ := mem_iUnion.1 hdp'
      have h0' := (hdip i').neg_one_lt v.im
      have h1' := (hdip i').mono 0 1 v.im le_rfl zero_le_one
      rw [(hdip i').apply_one] at h1'
      obtain ⟨rfl, hre, him⟩ := (d.band_eq_iff i' i v (mem_bandStrip (by linarith) (by linarith)) w' hwb').1
        he'
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 him
      rw [hk, show dip i' 0 (w'.im + k * (2 * Real.pi)) = dip i' 0 w'.im from
        ((hdip i').periodic 0).int_mul k _, hre] at hv
      linarith

end FarFloer.Sutured

end

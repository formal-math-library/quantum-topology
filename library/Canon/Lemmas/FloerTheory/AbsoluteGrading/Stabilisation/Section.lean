/-
A quartic section of a surface sewn to a torus, for any curves off the disc.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelSection

/-!
# A quartic section on a surface with a handle

A section of the fourth power of the tangent bundle of a surface gives one of the surface sewn to
the torus at a coordinate disc: outside the disc it is the old section, on the torus outside the
disc at the puncture it is the constant `1 / 256`, and in the neck there are eight more zeros of
sign `-1`.  No curve enters: the curves of any number of families off the disc only ask that the
section has no zero on them, so that the signed sum of a function constant on the disc drops by
eight times its value there.

`FloerAnalysis.Stab.exists_modelSection` is the case of the two families of a diagram.

## Main definitions

* `FloerTheory.AbsoluteGrading.sewnSection c τ`: a section of the old surface, read on the sewn one.

## Main results

* `FloerTheory.AbsoluteGrading.exists_neckSection`: the old surface with the neck prepared.
* `FloerTheory.AbsoluteGrading.exists_handleSection`: the section.
-/

noncomputable section

open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Stab
open scoped Manifold ContDiff Topology

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  (c : BoundaryCoordinates S 1)

/-- The sewn surface off the closed half disc, as a part of the old piece. -/
def oldPart : Set (ModelSurface c) := oldMap c '' ((c.coord 0).symm '' closedBall 0 (1 / 2))ᶜ

/-- The sewn surface off the old piece without the open unit disc. -/
def newPart : Set (ModelSurface c) := (oldMap c '' ((c.coord 0).symm '' ball 0 1)ᶜ)ᶜ

open Classical in
/-- A section of the old surface on the old part, the constant `1 / 256` of the torus elsewhere. -/
def sewnSection (τ : S → ℂ) (p : ModelSurface c) : ℂ :=
  if p ∈ oldPart c then quarticComponent τ (oldMap c ≫ₕ chartAt ℂ p) ((oldMap c).symm p)
  else quarticComponent (fun _ => (1 / 256 : ℂ)) (newMap c ≫ₕ chartAt ℂ p) ((newMap c).symm p)

variable {c} (hc : (c.coord 0).target = ball 0 4)

/-- A point off a disc about the puncture of radius at least `1/4` is in the old piece. -/
theorem mem_oldMap_source_of_notMem {x : S} {T : Set ℂ} (hT : closedBall 0 (1 / 4) ⊆ T)
    (hx : x ∉ (c.coord 0).symm '' T) : x ∈ (oldMap c).source := by
  rw [oldMap_source]
  exact fun h => hx (image_mono hT h)

/-- The old part lies in the old piece. -/
theorem mem_oldMap_source_of_notMem_half {x : S}
    (hx : x ∉ (c.coord 0).symm '' closedBall 0 (1 / 2)) : x ∈ (oldMap c).source :=
  mem_oldMap_source_of_notMem (closedBall_subset_closedBall (by norm_num)) hx

/-- What is not in the old part is in the new one. -/
theorem mem_newPart_of_notMem {p : ModelSurface c} (hp : p ∉ oldPart c) : p ∈ newPart c := by
  rintro ⟨x, hx, rfl⟩
  exact hp ⟨x, fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h), rfl⟩

variable {τ : S → ℂ}

/-- On the old part the sewn section is the old one. -/
theorem sewnSection_oldMap {x : S} (hx : x ∉ (c.coord 0).symm '' closedBall 0 (1 / 2)) :
    sewnSection c τ (oldMap c x) = τ x := by
  have hxs := mem_oldMap_source_of_notMem_half hx
  rw [sewnSection, if_pos (show oldMap c x ∈ oldPart c from mem_image_of_mem _ hx),
    (oldMap c).left_inv hxs]
  exact carried_eq_apply hxs (chartAt_oldMap c hxs)

include hc

omit [RiemannSurface S] in
/-- Discs of radius less than four are in the coordinate. -/
theorem closedBall_subset_coord {r : ℝ} (hr : r < 4) :
    closedBall (0 : ℂ) r ⊆ (c.coord 0).target := hc ▸ closedBall_subset_ball hr

omit [RiemannSurface S] in
/-- The closed half disc in the coordinate. -/
theorem mem_half_iff (x : S) : x ∈ (c.coord 0).symm '' closedBall 0 (1 / 2) ↔
    x ∈ (c.coord 0).source ∧ ‖c.coord 0 x‖ ≤ 1 / 2 := by
  refine ⟨?_, fun h => ⟨c.coord 0 x, mem_closedBall_zero_iff.2 h.2, (c.coord 0).left_inv h.1⟩⟩
  rintro ⟨w, hw, rfl⟩
  have hwt := closedBall_subset_coord hc (r := 1 / 2) (by norm_num) hw
  exact ⟨(c.coord 0).map_target hwt,
    by rw [(c.coord 0).right_inv hwt]; exact mem_closedBall_zero_iff.1 hw⟩

/-- The old part is open. -/
theorem isOpen_oldPart : IsOpen (oldPart c) :=
  (oldMap c).isOpen_image_of_subset_source
    (((isCompact_closedBall _ _).image_of_continuousOn ((c.coord 0).continuousOn_symm.mono
      (closedBall_subset_coord hc (by norm_num)))).isClosed.isOpen_compl)
    fun _ hx => mem_oldMap_source_of_notMem_half hx

/-- The new part is open. -/
theorem isOpen_newPart [CompactSpace S] : IsOpen (newPart c) := by
  have hball : IsOpen ((c.coord 0).symm '' ball (0 : ℂ) 1) :=
    (c.coord 0).symm.isOpen_image_of_subset_source isOpen_ball (by
      rw [OpenPartialHomeomorph.symm_source, hc]; exact ball_subset_ball (by norm_num))
  exact (hball.isClosed_compl.isCompact.image_of_continuousOn ((oldMap c).continuousOn.mono
    fun _ hx => mem_oldMap_source_of_notMem (closedBall_subset_ball (by norm_num)) hx)
    ).isClosed.isOpen_compl

/-- An old point of the new part is in the unit disc. -/
theorem norm_lt_one_of_mem_newPart {x : S} (h : oldMap c x ∈ newPart c) :
    x ∈ (c.coord 0).source ∧ ‖c.coord 0 x‖ < 1 := by
  by_contra hne
  refine h ⟨x, fun ⟨w, hw, hwx⟩ => hne ?_, rfl⟩
  have hwt : w ∈ (c.coord 0).target := hc ▸ ball_subset_ball (by norm_num) hw
  subst hwx
  exact ⟨(c.coord 0).map_target hwt,
    by rw [(c.coord 0).right_inv hwt]; exact mem_ball_zero_iff.1 hw⟩

/-- The new part lies in the piece of the torus. -/
theorem newPart_subset_target : newPart c ⊆ (newMap c).target := fun p hp => by
  rcases mem_oldMap_target_or c p with h | h
  · have hx := (oldMap c).map_target h
    rw [← (oldMap c).right_inv h] at hp ⊢
    exact oldMap_mem_newMap_target c hx (norm_lt_one_of_mem_newPart hc hp).1
  · exact h

/-- On the torus outside the disc at the puncture it is `1 / 256`. -/
theorem sewnSection_newMap {y : AngleTorus} (hy : y ∉ (torusCoordinates.coord 0).source) :
    sewnSection c τ (newMap c y) = 1 / 256 := by
  have hys : y ∈ (newMap c).source := by
    rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates hy
  have hnot : newMap c y ∉ oldPart c := by
    rintro ⟨x, hx, hxy⟩
    exact hy (coord_of_oldMap_eq_newMap c (mem_oldMap_source_of_notMem_half hx) hys hxy).2.2.1
  rw [sewnSection, if_neg hnot, (newMap c).left_inv hys]
  exact carried_eq_apply hys (chartAt_newMap c hc hy)

variable (hτ8 : ∀ x ∈ (c.coord 0).source, ‖c.coord 0 x‖ ≤ 1 →
  quarticComponent τ (c.coord 0) x = c.coord 0 x ^ 8)
include hτ8

/-- Where the pieces overlap in the unit disc, `z ^ 8` and the constant of the torus agree. -/
theorem sewnSection_of_mem_newPart {p : ModelSurface c} (hp : p ∈ newPart c) :
    sewnSection c τ p =
      quarticComponent (fun _ => (1 / 256 : ℂ)) (newMap c ≫ₕ chartAt ℂ p) ((newMap c).symm p) := by
  by_cases hpo : p ∈ oldPart c
  swap
  · exact if_neg hpo
  obtain ⟨x, hx, rfl⟩ := hpo
  have hxs := mem_oldMap_source_of_notMem_half hx
  obtain ⟨hxe, hx1⟩ := norm_lt_one_of_mem_newPart hc hp
  have hpn := newPart_subset_target hc hp
  set e := c.coord 0
  set y := (newMap c).symm (oldMap c x)
  have hys : y ∈ (newMap c).source := (newMap c).map_target hpn
  obtain ⟨-, -, hye, hyv⟩ :=
    coord_of_oldMap_eq_newMap c hxs hys ((newMap c).right_inv hpn).symm
  -- the two coordinates at the point
  set zc := (oldMap c).symm ≫ₕ e with hzc
  set wc := (newMap c).symm ≫ₕ torusCoordinates.coord 0 with hwc
  have hzm : zc ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) :=
    trans_chart_mem_maximalAtlas (contMDiffOn_oldMap c).2 (contMDiffOn_oldMap c).1 (c.coord_mem 0)
  have hwm : wc ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) :=
    trans_chart_mem_maximalAtlas (contMDiffOn_newMap c).2 (contMDiffOn_newMap c).1
      (torusCoordinates.coord_mem 0)
  have hpz : oldMap c x ∈ zc.source := ⟨(oldMap c).map_source hxs, by
    show (oldMap c).symm (oldMap c x) ∈ e.source; rwa [(oldMap c).left_inv hxs]⟩
  have hpw : oldMap c x ∈ wc.source := ⟨hpn, hye⟩
  set τn : ModelSurface c → ℂ := fun p =>
    quarticComponent (fun _ => (1 / 256 : ℂ)) (newMap c ≫ₕ chartAt ℂ p) ((newMap c).symm p)
  have hold : quarticComponent (sewnSection c τ) zc (oldMap c x) = e x ^ 8 := by
    rw [quarticComponent_carried (contMDiffOn_oldMap c).1 (contMDiffOn_oldMap c).2 hzm
      ((oldMap c).map_source hxs) hpz (if_pos (mem_image_of_mem _ hx)),
      (oldMap c).left_inv hxs, quarticComponent_congr (χ' := e) τ ?_, hτ8 x hxe hx1.le]
    filter_upwards [(oldMap c).open_source.mem_nhds hxs] with z hz
    simp [hzc, (oldMap c).left_inv hz]
  have hnew : quarticComponent τn wc (oldMap c x) = 1 := by
    rw [quarticComponent_carried (contMDiffOn_newMap c).1 (contMDiffOn_newMap c).2 hwm hpn hpw
      rfl, quarticComponent_congr (χ' := torusCoordinates.coord 0) _ ?_,
      quarticComponent_torusCoord hye]
    filter_upwards [(newMap c).open_source.mem_nhds hys] with z hz
    simp [hwc, (newMap c).left_inv hz]
  have hinv : (zc ∘ wc.symm) =ᶠ[𝓝 (wc (oldMap c x))] fun w => w⁻¹ := by
    filter_upwards [(wc.symm ≫ₕ zc).open_source.mem_nhds
      (ChartChange.apply_mem_source hpw hpz)] with w hw
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨hq1, -⟩ := wc.map_target hw1
    obtain ⟨hr1, -⟩ : wc.symm w ∈ zc.source := hw2
    obtain ⟨-, -, -, h4⟩ := coord_of_oldMap_eq_newMap c ((oldMap c).map_target hr1)
      ((newMap c).map_target hq1)
      (((oldMap c).right_inv hr1).trans ((newMap c).right_inv hq1).symm)
    have hval : torusCoordinates.coord 0 ((newMap c).symm (wc.symm w)) = w := wc.right_inv hw1
    show e ((oldMap c).symm (wc.symm w)) = w⁻¹
    rw [← inv_inv (e ((oldMap c).symm (wc.symm w))), ← h4, hval]
  have hboth : quarticComponent τn zc (oldMap c x) = e x ^ 8 := by
    rw [quarticComponent_change hwm hzm τn hpw hpz, hnew, mul_one, chartSlope_self, hinv.deriv_eq,
      show wc (oldMap c x) = (e x)⁻¹ from hyv, deriv_inv]
    field_simp
  have h := hold.trans hboth.symm
  simp only [quarticComponent] at h
  exact mul_left_cancel₀ (pow_ne_zero 4 (ChartChange.deriv_ne_zero
    (IsManifold.chart_mem_maximalAtlas _) hzm (mem_chart_source ℂ _) hpz)) h

/-- The sewn section has continuous components. -/
theorem continuousOn_sewnSection [CompactSpace S]
    (hτ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent τ φ) φ.source)
    {φ : OpenPartialHomeomorph (ModelSurface c) ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c)) :
    ContinuousOn (quarticComponent (sewnSection c τ) φ) φ.source := by
  intro p hp
  by_cases hpo : p ∈ oldPart c
  · have h := continuousOn_quarticComponent_carried (contMDiffOn_oldMap c).1
      (contMDiffOn_oldMap c).2 hφ hτ (τ := sewnSection c τ) (O := oldPart c)
      (by rintro _ ⟨x, hx, rfl⟩; exact (oldMap c).map_source (mem_oldMap_source_of_notMem_half hx))
      fun q hq => if_pos hq
    exact (h.continuousAt
      (((isOpen_oldPart hc).inter φ.open_source).mem_nhds ⟨hpo, hp⟩)).continuousWithinAt
  · have hconst : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus,
        ContinuousOn (quarticComponent (fun _ => (1 / 256 : ℂ)) χ) χ.source := by
      intro χ hχ y hy
      have hev : quarticComponent (fun _ => (1 / 256 : ℂ)) χ =ᶠ[𝓝 y] fun z =>
          deriv (χ ∘ (chartAt ℂ y).symm) (chartAt ℂ y z) ^ 4 * (1 / 256) := by
        filter_upwards [((chartAt ℂ y).open_source.inter χ.open_source).mem_nhds
          ⟨mem_chart_source ℂ y, hy⟩] with z hz
        rw [quarticComponent_change (IsManifold.chart_mem_maximalAtlas y) hχ _ hz.1 hz.2,
          chartSlope_self, quarticComponent_torus_const _ hz.1]
      refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
      exact (((ChartChange.continuousOn_deriv (IsManifold.chart_mem_maximalAtlas y) hχ
        ).continuousAt (((chartAt ℂ y).open_source.inter χ.open_source).mem_nhds
          ⟨mem_chart_source ℂ y, hy⟩)).pow 4).mul continuousAt_const
    have h := continuousOn_quarticComponent_carried (contMDiffOn_newMap c).1
      (contMDiffOn_newMap c).2 hφ hconst (τ := sewnSection c τ) (O := newPart c)
      (newPart_subset_target hc) fun q hq => sewnSection_of_mem_newPart hc hτ8 hq
    exact (h.continuousAt (((isOpen_newPart hc).inter φ.open_source).mem_nhds
      ⟨mem_newPart_of_notMem hpo, hp⟩)).continuousWithinAt

omit hτ8

/-- The sewn section vanishes at the zeros on the old part only. -/
theorem sewnSection_eq_zero_iff (p : ModelSurface c) : sewnSection c τ p = 0 ↔
    ∃ x ∉ (c.coord 0).symm '' closedBall 0 (1 / 2), τ x = 0 ∧ oldMap c x = p := by
  by_cases hpo : p ∈ oldPart c
  · obtain ⟨x, hx, rfl⟩ := hpo
    rw [sewnSection_oldMap hx]
    refine ⟨fun h => ⟨x, hx, h, rfl⟩, fun ⟨x', hx', h, he⟩ => ?_⟩
    rwa [← (oldMap c).injOn (mem_oldMap_source_of_notMem_half hx')
      (mem_oldMap_source_of_notMem_half hx) he]
  · refine iff_of_false ?_ fun ⟨x, hx, _, he⟩ => hpo (he ▸ mem_image_of_mem _ hx)
    have hpn := newPart_subset_target hc (mem_newPart_of_notMem hpo)
    rw [sewnSection, if_neg hpo, quarticComponent_eq_zero_iff
      (χ := newMap c ≫ₕ chartAt ℂ p)
      (trans_chart_mem_maximalAtlas (contMDiffOn_newMap c).1 (contMDiffOn_newMap c).2
        (IsManifold.chart_mem_maximalAtlas p)) _ ⟨(newMap c).map_target hpn, by
          show newMap c ((newMap c).symm p) ∈ (chartAt ℂ p).source
          rw [(newMap c).right_inv hpn]; exact mem_chart_source ℂ p⟩]
    norm_num

/-- The derivative at an old point is that of the old section. -/
theorem hasFDerivAt_sewnSection {x : S} (hx : x ∉ (c.coord 0).symm '' closedBall 0 (1 / 2))
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt
      (fun z => quarticComponent τ (chartAt ℂ x) ((chartAt ℂ x).symm z)) L (chartAt ℂ x x)) :
    HasFDerivAt (fun z => quarticComponent (sewnSection c τ) (chartAt ℂ (oldMap c x))
      ((chartAt ℂ (oldMap c x)).symm z)) L (chartAt ℂ (oldMap c x) (oldMap c x)) := by
  have hxs := mem_oldMap_source_of_notMem_half hx
  rw [show chartAt ℂ (oldMap c x) (oldMap c x) = chartAt ℂ x x by
    rw [chartAt_oldMap c hxs]; simp [(oldMap c).left_inv hxs]]
  refine hL.congr_of_eventuallyEq ?_
  have hopen : IsOpen ((c.coord 0).symm '' closedBall 0 (1 / 2))ᶜ :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((c.coord 0).continuousOn_symm.mono
      (closedBall_subset_coord hc (by norm_num)))).isClosed.isOpen_compl
  have hnhd : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      (chartAt ℂ x).symm z ∈ ((c.coord 0).symm '' closedBall 0 (1 / 2))ᶜ ∩
        (chartAt ℂ x).source :=
    ((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source
      (mem_chart_source ℂ x))).preimage_mem_nhds ((hopen.inter (chartAt ℂ x).open_source).mem_nhds
        (by rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
            exact ⟨hx, mem_chart_source ℂ x⟩))
  filter_upwards [hnhd] with z hz
  have hzs := mem_oldMap_source_of_notMem_half hz.1
  rw [chartAt_oldMap c hxs]
  show quarticComponent (sewnSection c τ) ((oldMap c).symm ≫ₕ chartAt ℂ x)
    (oldMap c ((chartAt ℂ x).symm z)) = _
  rw [quarticComponent_carried (contMDiffOn_oldMap c).1 (contMDiffOn_oldMap c).2
    (trans_chart_mem_maximalAtlas (contMDiffOn_oldMap c).2 (contMDiffOn_oldMap c).1
      (IsManifold.chart_mem_maximalAtlas x)) ((oldMap c).map_source hzs)
    ⟨(oldMap c).map_source hzs, by simp [(oldMap c).left_inv hzs, hz.2]⟩
    (if_pos (mem_image_of_mem _ hz.1)), (oldMap c).left_inv hzs]
  refine quarticComponent_congr τ ?_
  filter_upwards [(oldMap c).open_source.mem_nhds hzs] with v hv
  simp [(oldMap c).left_inv hv]

/-- **The neck prepared.**  A section is changed in the disc to `z ^ 8` on the unit disc, with
simple zeros off the half disc, whose signed sum against a function constant on the disc drops by
eight times that constant. -/
theorem exists_neckSection {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det) :
    ∃ (τ : S → ℂ) (Zt : Finset S) (sgnt : S → ℤ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent τ φ) φ.source) ∧
      (∀ x ∈ (c.coord 0).source, ‖c.coord 0 x‖ ≤ 1 →
        quarticComponent τ (c.coord 0) x = c.coord 0 x ^ 8) ∧
      (∀ x ∉ (c.coord 0).source, τ x = σ x) ∧
      (∀ x, x ∈ Zt ↔ x ∉ (c.coord 0).symm '' closedBall 0 (1 / 2) ∧ τ x = 0) ∧
      (∀ q ∈ Zt, (sgnt q = 1 ∨ sgnt q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => quarticComponent τ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sgnt q * L.det) ∧
      ∀ (f : S → ℤ) (k : ℤ), (∀ x ∈ (c.coord 0).source, f x = k) →
        ∑ q ∈ Zt, sgnt q * f q = (∑ q ∈ Z, sgn q * f q) - 8 * k := by
  classical
  set e := c.coord 0
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := c.coord_mem 0
  obtain ⟨σ₁, Z₁, sgn₁, hσ₁, hzero₁, hsgn₁, hout, hfar, hsum₁⟩ :=
    exists_section_off_disc he hc hσ hzero hsgn
  set g : ℂ → ℂ := fun z => quarticComponent σ₁ e (e.symm z) with hg
  have hgc : ContinuousOn g (ball 0 4) :=
    (hσ₁ e he).comp (e.continuousOn_symm.mono (by rw [hc])) fun z hz =>
      e.map_target (by rw [hc]; exact hz)
  have hg0 : ∀ z ∈ ball (0 : ℂ) (16 / 5), g z ≠ 0 := fun z hz h => by
    have hzt : z ∈ e.target := by rw [hc]; exact ball_subset_ball (by norm_num) hz
    have := hfar _ ((hzero₁ _).1 ((quarticComponent_eq_zero_iff he σ₁ (e.map_target hzt)).1 h))
      (e.map_target hzt)
    rw [e.right_inv hzt] at this
    exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 this.le)
  have hagree : ∀ x ∈ e.source, 3 < ‖e x‖ → neckBlend g (e x) = quarticComponent σ₁ e x :=
    fun x hx h => by
      rw [neckBlend_of_nine_le _ (by rw [Complex.normSq_eq_norm_sq]; nlinarith), hg]
      simp [e.left_inv hx]
  set τ := discReplace e (neckBlend g) σ₁ with hτ
  have hout₂ : ∀ x, (x ∈ e.source → 3 < ‖e x‖) → τ =ᶠ[𝓝 x] σ₁ := fun x hx =>
    eventually_discReplace_eq he hc (by norm_num) hagree hx
  -- the zeros in the neck
  set Zn : Finset S := neckZeros.image e.symm with hZn
  have hmem : ∀ {v : ℂ}, v ∈ neckZeros → v ∈ e.target := fun {v} hv => by
    rw [hc, mem_ball_zero_iff]
    nlinarith [Complex.normSq_eq_norm_sq v, norm_nonneg v, (normSq_of_mem_neckZeros hv).1]
  have hZnmem : ∀ x ∈ Zn, x ∈ e.source ∧ Complex.normSq (e x) = 3 / 2 ∧ e x ∈ neckZeros := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨e.map_target (hmem hz), by
      rw [e.right_inv (hmem hz)]; exact (normSq_of_mem_neckZeros hz).1,
      by rw [e.right_inv (hmem hz)]; exact hz⟩
  have hdisj : Disjoint Z₁ Zn := Finset.disjoint_left.2 fun x h1 h2 => by
    obtain ⟨hxe, hn, -⟩ := hZnmem x h2
    have := hfar x h1 hxe
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg (e x)]
  have hzeros : ∀ x ∉ e.symm '' closedBall 0 (1 / 2), τ x = 0 ↔ x ∈ Z₁ ∪ Zn := by
    intro x hxK
    rw [Finset.mem_union]
    by_cases hr : x ∈ e.source → 3 < ‖e x‖
    · rw [(hout₂ x hr).self_of_nhds, hzero₁]
      refine (or_iff_left fun h => ?_).symm
      obtain ⟨hxe, hn, -⟩ := hZnmem x h
      rw [Complex.normSq_eq_norm_sq] at hn
      nlinarith [hr hxe, norm_nonneg (e x)]
    · obtain ⟨hxe, hr⟩ : x ∈ e.source ∧ ‖e x‖ ≤ 3 := by simpa using hr
      have hne : e x ≠ 0 := fun h => hxK ((mem_half_iff hc x).2 ⟨hxe, by simp [e, h]⟩)
      rw [hτ, discReplace_eq_zero_iff he hxe,
        neckBlend_eq_zero_iff hg0 (mem_ball_zero_iff.2 (by linarith)) hne]
      refine ⟨fun h => Or.inr (Finset.mem_image.2 ⟨_, h, e.left_inv hxe⟩), ?_⟩
      rintro (h | h)
      · linarith [hfar x h hxe]
      · exact (hZnmem x h).2.2
  have hoff : ∀ x ∈ Z₁ ∪ Zn, x ∉ e.symm '' closedBall 0 (1 / 2) := by
    intro x hx hxK
    obtain ⟨hxe, hx2⟩ := (mem_half_iff hc x).1 hxK
    rcases Finset.mem_union.1 hx with h | h
    · linarith [hfar x h hxe]
    · have := (hZnmem x h).2.1
      rw [Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg (e x)]
  refine ⟨τ, Z₁ ∪ Zn, fun x => if x ∈ Z₁ then sgn₁ x else -1, fun φ hφ =>
    continuousOn_discReplace he hc (by norm_num) hagree (continuousOn_neckBlend hgc) hσ₁ hφ,
    fun x hxe hx1 => ?_, fun x hx => (discReplace_of_notMem _ _ hx).trans (hout x hx),
    fun x => ⟨fun h => ⟨hoff x h, (hzeros x (hoff x h)).2 h⟩, fun h => (hzeros x h.1).1 h.2⟩,
    fun q hq => ?_, fun f k hf => ?_⟩
  · have hn : Complex.normSq (e x) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (e x)]
    rw [hτ, quarticComponent_discReplace_self he hxe,
      neckBlend_of_le_six (hg0 0 (mem_ball_self (by norm_num))) (by linarith), neckFactor_of_le hn]
  · by_cases h1 : q ∈ Z₁
    · obtain ⟨hs, L, hL, hdet⟩ := hsgn₁ q h1
      beta_reduce
      rw [if_pos h1]
      refine ⟨hs, L, hL.congr_of_eventuallyEq ?_, hdet⟩
      have hev := quarticComponent_eventuallyEq (χ := chartAt ℂ q)
        (hout₂ q fun h => by linarith [hfar q h1 h])
      exact ((chartAt ℂ q).continuousAt_symm ((chartAt ℂ q).map_source (mem_chart_source ℂ q)))
        |>.eventually (by rwa [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)])
    · obtain ⟨hqe, -, hw⟩ := hZnmem q ((Finset.mem_union.1 hq).resolve_left h1)
      obtain ⟨L₀, hL₀, hd₀⟩ :=
        exists_hasFDerivAt_neckBlend (hg0 0 (mem_ball_self (by norm_num))) hw
      have hL₂ : HasFDerivAt (fun z => quarticComponent τ e (e.symm z)) L₀ (e q) := by
        refine hL₀.congr_of_eventuallyEq ?_
        filter_upwards [e.open_target.mem_nhds (e.map_source hqe)] with z hz
        rw [hτ, quarticComponent_discReplace_self he (e.map_target hz), e.right_inv hz]
      obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_change he
        (IsManifold.chart_mem_maximalAtlas q) hqe (mem_chart_source ℂ q)
        ((quarticComponent_eq_zero_iff he τ hqe).2 ((hzeros q (hoff q hq)).2 hq))
        (s := (-1 : ℝ)) hL₂ (by linarith)
      beta_reduce
      rw [if_neg h1]
      exact ⟨Or.inr rfl, L, hL, by push_cast; linarith⟩
  · have hcard : Zn.card = 8 := by
      rw [hZn, Finset.card_image_of_injOn fun z hz z' hz' h => e.symm.injOn (hmem hz) (hmem hz') h,
        card_neckZeros]
    rw [Finset.sum_union hdisj,
      Finset.sum_congr rfl fun x hx => congrArg (· * f x) (if_pos hx),
      Finset.sum_congr rfl fun x hx =>
        (congrArg (· * f x) (if_neg (Finset.disjoint_right.1 hdisj hx))).trans
          (congrArg ((-1 : ℤ) * ·) (hf x (hZnmem x hx).1)),
      Finset.sum_const, hcard, hsum₁ f k hf]
    simp
    ring

/-- **A quartic section of the surface with a handle.**  From a section of the old surface
without zeros on a set `A` off the disc: the old section off the disc, `1 / 256` on the torus, and
the signed sum of a function constant on the disc, carried off `A`, less eight times its value on
the disc. -/
theorem exists_handleSection [CompactSpace S] {A : Set S} (hA : Disjoint (c.coord 0).source A)
    {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hσA : ∀ p ∈ A, σ p ≠ 0) :
    ∃ (σ' : ModelSurface c → ℂ) (Z' : Finset (ModelSurface c)) (sgn' : ModelSurface c → ℤ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c),
        ContinuousOn (quarticComponent σ' φ) φ.source) ∧
      (∀ p, σ' p = 0 ↔ p ∈ Z') ∧
      (∀ q ∈ Z', (sgn' q = 1 ∨ sgn' q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => quarticComponent σ' (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sgn' q * L.det) ∧
      (∀ p ∉ (c.coord 0).source, σ' (oldMap c p) = σ p) ∧
      (∀ y ∉ (torusCoordinates.coord 0).source, σ' (newMap c y) = 1 / 256) ∧
      ∀ (f : S → ℤ) (g : ModelSurface c → ℤ),
        (∀ x ∈ (c.coord 0).source, f x = f (c.point 0)) →
        (∀ x ∈ (oldMap c).source, x ∉ A → g (oldMap c x) = f x) →
        ∑ q ∈ Z', sgn' q * g q = (∑ q ∈ Z, sgn q * f q) - 8 * f (c.point 0) := by
  classical
  obtain ⟨τ, Zt, sgnt, hτc, hτ8, hτσ, hZt, hsimple, hsum⟩ := exists_neckSection hc hσ hzero hsgn
  have hsrc : ∀ x ∈ Zt, x ∈ (oldMap c).source := fun x hx =>
    mem_oldMap_source_of_notMem_half ((hZt x).1 hx).1
  have hZA : ∀ x ∈ Zt, x ∉ A := fun x hx hxA =>
    hσA x hxA ((hτσ x (disjoint_right.1 hA hxA)).symm.trans ((hZt x).1 hx).2)
  refine ⟨sewnSection c τ, Zt.image (oldMap c), fun p => sgnt ((oldMap c).symm p),
    fun φ hφ => continuousOn_sewnSection hc hτ8 hτc hφ, fun p => ?_, fun q hq => ?_,
    fun p hp => ?_, fun y hy => sewnSection_newMap hc hy, fun f g hf hg => ?_⟩
  · rw [sewnSection_eq_zero_iff hc, Finset.mem_image]
    exact ⟨fun ⟨x, hx, h0, he⟩ => ⟨x, (hZt x).2 ⟨hx, h0⟩, he⟩,
      fun ⟨x, hx, he⟩ => ⟨x, ((hZt x).1 hx).1, ((hZt x).1 hx).2, he⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hs, L, hL, hdet⟩ := hsimple x hx
    beta_reduce
    rw [(oldMap c).left_inv (hsrc x hx)]
    exact ⟨hs, L, hasFDerivAt_sewnSection hc ((hZt x).1 hx).1 hL, hdet⟩
  · rw [sewnSection_oldMap fun h => hp ((mem_half_iff hc p).1 h).1, hτσ p hp]
  · rw [Finset.sum_image fun x hx y hy h => (oldMap c).injOn (hsrc x hx) (hsrc y hy) h,
      ← hsum f _ hf]
    refine Finset.sum_congr rfl fun x hx => ?_
    beta_reduce
    rw [(oldMap c).left_inv (hsrc x hx), hg x (hsrc x hx) (hZA x hx)]

end FloerTheory.AbsoluteGrading

end

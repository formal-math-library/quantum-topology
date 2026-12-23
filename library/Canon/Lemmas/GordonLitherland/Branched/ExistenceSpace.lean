/-
The space of the double cover of the ball branched along a pushed-in surface.
-/
import Canon.Lemmas.GordonLitherland.Branched.ExistenceCharts
import Canon.Lemmas.GordonLitherland.Branched.ExistenceRoot
import Canon.Lemmas.Knot.GordonLitherland.TwistedDefining

/-!
# The space of the branched double cover

Near the cut the two sheets over a point of depth `r` in the direction `x` are the two square roots
of `(r - f x) + i g x`, with `g` the twisted equation of the surface and `i` the unit normal; away
from the cut they are moved to the constants `± (1, 0)`.  So the cover is a subset of
`ℝ⁴ × (ℝ × ℝ³)` that is symmetric in the second factor.

## Main definitions

* `Knot.GordonLitherland.CoverData F f`: the twisted field and the cut-off.
* `Knot.GordonLitherland.CoverData.sheet`, `Knot.GordonLitherland.CoverData.coverSet`.

## Main results

* `Knot.GordonLitherland.CoverData.mk_mem_iff`: the local equations near the cut.
* `Knot.GordonLitherland.CoverData.exists_section`: the sheets off the pushed surface.
* `Knot.GordonLitherland.CoverData.isCompact_coverSet`,
  `Knot.GordonLitherland.CoverData.exists_mem`,
  `Knot.GordonLitherland.CoverData.eq_or_eq_neg`, `Knot.GordonLitherland.CoverData.eq_zero_iff`.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Metric

noncomputable section

namespace Knot.GordonLitherland

variable {F C : Set E3} {f : E3 → ℝ}

/-- A chart of space and a unit field in which the field `h` is the first coordinate of the chart
along the unit field, and in which the depth is positive or the second coordinate. -/
structure IsLocalForm (f : E3 → ℝ) (h : E3 → E3) (ψ : OpenPartialHomeomorph E3 E3)
    (ν : E3 → E3) : Prop where
  /-- The chart is a chart of space. -/
  mem_atlas : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3
  /-- The field of directions is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ ν ψ.source
  /-- It is a unit field. -/
  norm_eq : ∀ x ∈ ψ.source, ‖ν x‖ = 1
  /-- The form of the field. -/
  apply_eq : ∀ x ∈ ψ.source, h x = ψ x 0 • ν x
  /-- The depth is the second coordinate or is positive. -/
  depth : (∀ x ∈ ψ.source, ψ x 1 = f x) ∨ ∀ x ∈ ψ.source, 0 < f x

/-- The data from which the branched double cover along the surface pushed to the depth `f` is
built: a twisted defining field and a cut-off function. -/
structure CoverData (F : Set E3) (f : E3 → ℝ) where
  /-- The twisted defining field. -/
  field : E3 → E3
  /-- The open set on which it is defined. -/
  dom : Set E3
  /-- The cut-off function. -/
  cutoff : E4 → ℝ
  /-- An open set around the cut on which the cut-off is one. -/
  core : Set E4
  isOpen_dom : IsOpen dom
  contDiff_depth : ContDiff ℝ ∞ f
  contDiffOn_field : ContDiffOn ℝ ∞ field dom
  mem_iff : ∀ x ∈ dom, x ∈ F ↔ field x = 0 ∧ 0 ≤ f x
  exists_localForm : ∀ x ∈ F, ∃ ψ ν, x ∈ ψ.source ∧ ψ.source ⊆ dom ∧ IsLocalForm f field ψ ν
  contDiff_cutoff : ContDiff ℝ ∞ cutoff
  hasCompactSupport_cutoff : HasCompactSupport cutoff
  tsupport_cutoff : tsupport cutoff ⊆ radialDom ∩ radialPoint ⁻¹' dom
  cutoff_mem : ∀ y, cutoff y ∈ Icc (0 : ℝ) 1
  isOpen_core : IsOpen core
  cutSet_subset_core : cutSet F f ⊆ core
  cutoff_eq_one : ∀ y ∈ core, cutoff y = 1

/-- A compact subset of an open set of four-space has a cut-off: a smooth function with compact
support in the open set that is one near the compact set. -/
theorem exists_cutoff {K O : Set E4} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (χ : E4 → ℝ) (W : Set E4), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ IsOpen W ∧ K ⊆ W ∧ ∀ y ∈ W, χ y = 1 := by
  have hb : ∀ y ∈ K, ∃ χ : E4 → ℝ, tsupport χ ⊆ O ∧ HasCompactSupport χ ∧
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ χ y = 1 := fun y hy =>
    exists_contDiff_tsupport_subset (hO.mem_nhds (hKO hy))
  choose! χ hχO hχc hχsm hχr hχ1 using hb
  obtain ⟨s, hsK, hcov⟩ := hK.elim_nhds_subcover (fun y => {z | 1 / 2 < χ y z}) fun y hy =>
    (isOpen_lt continuous_const (hχsm y hy).continuous).mem_nhds
      (show (1 : ℝ) / 2 < χ y y by rw [hχ1 y hy]; norm_num)
  set g : E4 → ℝ := fun z => ∑ y ∈ s, χ y z
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun y hy => hχsm y (hsK y hy)
  have h0 : ∀ z, g z ≠ 0 → ∃ y ∈ s, χ y z ≠ 0 := fun z hz => Finset.exists_ne_zero_of_sum_ne_zero hz
  have hsub : tsupport (fun z => Real.smoothTransition (2 * g z)) ⊆ ⋃ y ∈ s, tsupport (χ y) := by
    refine closure_minimal (fun z hz => ?_)
      (isClosed_biUnion_finset fun y _ => isClosed_tsupport _)
    obtain ⟨y, hy, hyz⟩ := h0 z fun e => hz (by simp [e])
    exact mem_biUnion hy (subset_tsupport _ hyz)
  refine ⟨fun z => Real.smoothTransition (2 * g z), {z | 1 / 2 < g z},
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hg),
    (s.isCompact_biUnion fun y hy => hχc y (hsK y hy)).of_isClosed_subset (isClosed_tsupport _)
      hsub,
    fun z hz => ?_, fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    isOpen_lt continuous_const hg.continuous, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (hsub hz)
    exact hχO y (hsK y hy) hyz
  · obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (hcov hz)
    exact lt_of_lt_of_le hyz (Finset.single_le_sum
      (f := fun i => χ i z) (fun i hi => (hχr i (hsK i hi) (mem_range_self z)).1) hy)
  · refine Real.smoothTransition.one_of_one_le ?_
    linarith [show (1 : ℝ) / 2 < g z from hz]

/-- There are data for the branched double cover along every push-in. -/
theorem exists_coverData (hd : IsDepth F C f) (hC : IsClosed C) (hFc : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hf : ContDiff ℝ ∞ f)
    (hdf : ∀ (c : EdgeParam F C) p, p ∈ C → p ∈ c.chart.source → 0 < fderiv ℝ f p
      (fderiv ℝ c.chart.symm (c.chart p) (EuclideanSpace.single 1 1))) :
    Nonempty (CoverData F f) := by
  obtain ⟨h, U, hU, hFU, hhsm, hmem, hloc⟩ := exists_twistedDefining hC hFc hd.subset hint hedge
    hf hd.eq_zero (fun x hx => (hd.mem_Ioo x hx).1) hdf
  have hO : IsOpen (radialDom ∩ radialPoint ⁻¹' U) :=
    contDiffOn_radialPoint.continuousOn.isOpen_inter_preimage isOpen_radialDom hU
  obtain ⟨χ, W, h1, h2, h3, h4, h5, h6, h7⟩ := exists_cutoff (hd.isCompact_cutSet hFc) hO
    fun y hy => by
      obtain ⟨x, hx, h1, -, he⟩ := hd.mem_cutSet_iff.1 hy
      have hρ := hd.pos_of_le hx h1
      rw [he]
      exact ⟨smul_stereoInv_mem_radialDom hρ x,
        show radialPoint _ ∈ U by rw [radialPoint_smul hρ]; exact hFU hx⟩
  refine ⟨⟨h, U, χ, W, hU, hf, hhsm, hmem, fun x hx => ?_, h1, h2, h3, h4, h5, h6, h7⟩⟩
  obtain ⟨ψ, hψ, ν, hxψ, hsub, hν, hν', hC1, hC2⟩ := hloc x hx
  refine ⟨ψ, ν, hxψ, hsub, hψ, hν, fun z hz => (hν' z hz).1, fun z hz => (hν' z hz).2, ?_⟩
  by_cases hxC : x ∈ C
  · exact Or.inl (hC1 hxC)
  · exact Or.inr (hC2 hxC)

namespace CoverData

variable (D : CoverData F f)

/-- The height `r - f x` of the point of depth `r` in the direction `x` above the surface. -/
def height (_D : CoverData F f) (y : E4) : ℝ := 1 - ‖y‖ - f (radialPoint y)

/-- The twisted equation of the surface in the direction of a point. -/
def equation (y : E4) : E3 := D.field (radialPoint y)

/-- The sheet over the cut ball. -/
def sheet (y : E4) : ℝ × E3 :=
  (D.cutoff y * rootFst (D.height y) (D.equation y) + (1 - D.cutoff y),
    D.cutoff y • rootSnd (D.height y) (D.equation y))

/-- The space of the double cover. -/
def coverSet : Set (E4 × (ℝ × E3)) :=
  {m | m.1 ∈ closedBall 0 1 ∧
    (m.1 ∈ cutSet F f → m.2.1 = 0 ∧ m.2.2 ∈ range (fderiv ℝ D.field (radialPoint m.1)) ∧
      ‖m.2.2‖ ^ 2 = -D.height m.1) ∧
    (m.1 ∉ cutSet F f → m.2 = D.sheet m.1 ∨ m.2 = -D.sheet m.1)}

/-- The height is smooth on the domain of the radial coordinates. -/
theorem contDiffOn_height : ContDiffOn ℝ ∞ D.height radialDom := fun y hy =>
  (contDiffWithinAt_const.sub (contDiffAt_norm ℝ
    (ne_zero_of_mem_radialDom hy)).contDiffWithinAt).sub
    (D.contDiff_depth.contDiffAt.comp_contDiffWithinAt y (contDiffOn_radialPoint y hy))

/-- The equation is smooth in the directions of the domain of the field. -/
theorem contDiffAt_equation {y : E4} (hy : y ∈ radialDom) (hx : radialPoint y ∈ D.dom) :
    ContDiffAt ℝ ∞ D.equation y :=
  (D.contDiffOn_field.contDiffAt (D.isOpen_dom.mem_nhds hx)).comp y
    (contDiffOn_radialPoint.contDiffAt (isOpen_radialDom.mem_nhds hy))

/-- The core is in the domain of the coordinates. -/
theorem core_subset : D.core ⊆ radialDom ∩ radialPoint ⁻¹' D.dom := fun y hy =>
  D.tsupport_cutoff (subset_tsupport _ (by simp [D.cutoff_eq_one y hy]))

/-- On the core the sheet is the root. -/
theorem sheet_eq {y : E4} (hy : y ∈ D.core) :
    D.sheet y = (rootFst (D.height y) (D.equation y), rootSnd (D.height y) (D.equation y)) := by
  simp [sheet, D.cutoff_eq_one y hy]

variable (hd : IsDepth F C f)
include hd

/-- On the cut the equation vanishes and the height is not positive. -/
theorem of_mem_cutSet {y : E4} (hy : y ∈ cutSet F f) :
    y ∈ radialDom ∧ radialPoint y ∈ F ∧ D.equation y = 0 ∧ D.height y ≤ 0 := by
  obtain ⟨x, hx, h1, -, he⟩ := hd.mem_cutSet_iff.1 hy
  have hxe : radialPoint y = x := by rw [he, radialPoint_smul (hd.pos_of_le hx h1)]
  have hdom := D.core_subset (D.cutSet_subset_core hy)
  exact ⟨hdom.1, hxe ▸ hx, ((D.mem_iff _ hdom.2).1 (hxe ▸ hx)).1, by
    rw [height, hxe]
    linarith⟩

/-- A point of the ball where the root is imaginary is on the cut. -/
theorem mem_cutSet_of_rootFst_eq_zero {y : E4} (hy : y ∈ closedBall (0 : E4) 1)
    (hdom : y ∈ radialDom ∩ radialPoint ⁻¹' D.dom)
    (h0 : rootFst (D.height y) (D.equation y) = 0) : y ∈ cutSet F f := by
  obtain ⟨he, hp⟩ : D.equation y = 0 ∧ D.height y ≤ 0 := by
    have := mt rootFst_pos_iff.2 (by rw [h0]; exact lt_irrefl _)
    rw [not_or, not_not, not_lt] at this
    exact this
  have hy1 : ‖y‖ ≤ 1 := by simpa using hy
  have hf0 : 0 ≤ f (radialPoint y) := by
    rw [height] at hp
    linarith
  refine hd.mem_cutSet_iff.2 ⟨radialPoint y, (D.mem_iff _ hdom.2).2 ⟨he, hf0⟩, ?_, hy1,
    (smul_stereoInv_radialPoint hdom.1).symm⟩
  rw [height] at hp
  linarith

omit hd in
/-- The range of the derivative of the field at a point of the surface is the normal line. -/
theorem mem_range_fderiv_iff {ψ : OpenPartialHomeomorph E3 E3} {ν : E3 → E3}
    (hl : IsLocalForm f D.field ψ ν) {x : E3} (hx : x ∈ ψ.source) (hx0 : ψ x 0 = 0) {v : E3} :
    v ∈ range (fderiv ℝ D.field x) ↔ ∃ t : ℝ, v = t • ν x := by
  have hψd := differentiableAt_chart hl.mem_atlas hx
  have h1 : HasFDerivAt (fun z => ψ z 0)
      ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ ψ x)) x :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp x hψd.hasFDerivAt
  have h2 := h1.smul ((hl.contDiffOn.differentiableOn (by simp)).differentiableAt
    (ψ.open_source.mem_nhds hx)).hasFDerivAt
  have h3 : fderiv ℝ D.field x = _ :=
    (h2.congr_of_eventuallyEq (eventually_of_mem (ψ.open_source.mem_nhds hx)
      fun z hz => hl.apply_eq z hz)).fderiv
  rw [h3, hx0, zero_smul, zero_add]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t • fderiv ℝ ψ.symm (ψ x) (EuclideanSpace.single 0 1), ?_⟩
    simp [fderiv_chart_comp_symm hl.mem_atlas hx]

/-- The local equations of the cover near the cut. -/
theorem mk_mem_iff {ψ : OpenPartialHomeomorph E3 E3} {ν : E3 → E3}
    (hl : IsLocalForm f D.field ψ ν) (hsub : ψ.source ⊆ D.dom) {y : E4}
    (hy : y ∈ closedBall (0 : E4) 1) (hyc : y ∈ D.core) (hx : radialPoint y ∈ ψ.source)
    (a : ℝ) (v : E3) :
    (y, (a, v)) ∈ D.coverSet ↔ v = ⟪ν (radialPoint y), v⟫_ℝ • ν (radialPoint y) ∧
      a ^ 2 - ⟪ν (radialPoint y), v⟫_ℝ ^ 2 = D.height y ∧
      2 * a * ⟪ν (radialPoint y), v⟫_ℝ = ψ (radialPoint y) 0 := by
  set x := radialPoint y with hxdef
  set c := ⟪ν x, v⟫_ℝ with hcdef
  have hν : ‖ν x‖ = 1 := hl.norm_eq x hx
  have hνν : ⟪ν x, ν x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have heq : D.equation y = ψ x 0 • ν x := hl.apply_eq x hx
  have hdom : y ∈ radialDom ∩ radialPoint ⁻¹' D.dom := ⟨(D.core_subset hyc).1, hsub hx⟩
  have hpar : ∀ t : ℝ, v = t • ν x → c = t := fun t ht => by
    rw [hcdef, ht, real_inner_smul_right, hνν, mul_one]
  by_cases hcut : y ∈ cutSet F f
  · obtain ⟨-, hxF, he, hp⟩ := D.of_mem_cutSet hd hcut
    have hg : ψ x 0 = 0 := by
      have hne : ν x ≠ 0 := fun e => by simp [e] at hν
      simpa [heq, hne] using he
    constructor
    · rintro ⟨-, h, -⟩
      obtain ⟨ha, hr, hn⟩ := h hcut
      obtain ⟨t, ht⟩ := (D.mem_range_fderiv_iff hl hx hg).1 hr
      obtain rfl := hpar t ht
      dsimp only at ha hn ht
      rw [ht, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs] at hn
      subst ha
      exact ⟨ht, by rw [hn]; ring, by rw [hg]; ring⟩
    · rintro ⟨hv, h1, h2⟩
      rw [hg] at h2
      have ha : a = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · linarith
        · rw [h] at h1
          nlinarith
      refine ⟨hy, fun _ => ⟨ha, (D.mem_range_fderiv_iff hl hx hg).2 ⟨c, hv⟩, ?_⟩,
        fun h => absurd hcut h⟩
      dsimp only
      rw [hv, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
      subst ha
      linarith
  · have ha₀ : 0 < rootFst (D.height y) (D.equation y) :=
      rootFst_nonneg.lt_of_ne fun e => hcut (D.mem_cutSet_of_rootFst_eq_zero hd hy hdom e.symm)
    obtain ⟨e1, e2⟩ := rootFst_eqs ha₀
    have key : a = rootFst (D.height y) (D.equation y) ∧ v = rootSnd (D.height y) (D.equation y) ∨
        a = -rootFst (D.height y) (D.equation y) ∧ v = -rootSnd (D.height y) (D.equation y) ↔
        v = c • ν x ∧ a ^ 2 - c ^ 2 = D.height y ∧ 2 * a * c = ψ x 0 := by
      constructor
      · intro h
        have hsq : a ^ 2 - ‖v‖ ^ 2 = D.height y ∧ (2 * a) • v = D.equation y := by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨e1, e2⟩
          · exact ⟨by rw [norm_neg, neg_sq, e1], by rw [mul_neg, neg_smul_neg, e2]⟩
        have hane : a ≠ 0 := by
          rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact ha₀.ne'
          · exact neg_ne_zero.2 ha₀.ne'
        obtain ⟨hn, hv⟩ := hsq
        rw [heq] at hv
        have hv' : v = ((2 * a)⁻¹ * ψ x 0) • ν x := by
          rw [mul_smul, ← hv, smul_smul, inv_mul_cancel₀ (by simpa using hane), one_smul]
        have hc := hpar _ hv'
        refine ⟨by rw [hc]; exact hv', ?_, ?_⟩
        · rw [hv', norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs, ← hc] at hn
          exact hn
        · rw [hc, ← mul_assoc, mul_inv_cancel₀ (by simpa using hane), one_mul]
      · rintro ⟨hv, h1, h2⟩
        have hane : a ≠ 0 := by
          rintro rfl
          refine ha₀.ne' ?_
          have hg : D.equation y = 0 := by rw [heq, ← h2]; simp
          have hp : D.height y ≤ 0 := by nlinarith [sq_nonneg c]
          exact le_antisymm (not_lt.1 fun h => by
            rcases rootFst_pos_iff.1 h with h | h
            · exact h hg
            · linarith) rootFst_nonneg
        refine eq_root_or_neg_of_eqs hane ?_ ?_
        · rw [hv, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
          exact h1
        · rw [heq, hv, smul_smul, h2]
    rw [← key]
    constructor
    · rintro ⟨-, -, h⟩
      rcases h hcut with h | h <;> rw [D.sheet_eq hyc] at h
      · exact Or.inl (Prod.mk.inj h)
      · exact Or.inr (Prod.mk.inj h)
    · intro h
      refine ⟨hy, fun hc => absurd hc hcut, fun _ => ?_⟩
      rw [D.sheet_eq hyc]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The sheet does not vanish over the cut ball. -/
theorem sheet_fst_pos {y : E4} (hy : y ∈ cutBall F f) : 0 < (D.sheet y).1 := by
  by_cases h : D.cutoff y = 0
  · simp [sheet, h]
  have ha : 0 < rootFst (D.height y) (D.equation y) := rootFst_nonneg.lt_of_ne fun e =>
    hy.2 (D.mem_cutSet_of_rootFst_eq_zero hd hy.1 (D.tsupport_cutoff (subset_tsupport _ h)) e.symm)
  obtain ⟨h0, h1⟩ := D.cutoff_mem y
  have : 0 < D.cutoff y := h0.lt_of_ne' h
  show 0 < D.cutoff y * _ + (1 - D.cutoff y)
  nlinarith

/-- **The sheets off the pushed surface.**  Near a point of the ball off the pushed surface the
fibres of the cover are the values of a smooth section and their negatives. -/
theorem exists_section (hFc : IsCompact F) {y₀ : E4} (hy₀ : y₀ ∈ closedBall (0 : E4) 1)
    (hb : y₀ ∉ branchSet F f) :
    ∃ (O : Set E4) (s : E4 → ℝ × E3), IsOpen O ∧ y₀ ∈ O ∧ ContDiffOn ℝ ∞ s O ∧
      (∀ y ∈ O ∩ closedBall 0 1, s y ≠ 0) ∧
      ∀ y ∈ O ∩ closedBall 0 1, ∀ w, (y, w) ∈ D.coverSet ↔ w = s y ∨ w = -s y := by
  by_cases hcut : y₀ ∈ cutSet F f
  · obtain ⟨hrad, hxF, -, hp⟩ := D.of_mem_cutSet hd hcut
    obtain ⟨ψ, ν, hxψ, hsub, hl⟩ := D.exists_localForm _ hxF
    have hp' : D.height y₀ < 0 := hp.lt_of_ne fun e => hb ⟨radialPoint y₀, hxF, by
      rw [height, sub_eq_zero] at e
      show (1 - f (radialPoint y₀)) • _ = y₀
      rw [← e, sub_sub_cancel, smul_stereoInv_radialPoint hrad]⟩
    set O : Set E4 := (D.core ∩ radialPoint ⁻¹' ψ.source) ∩ D.height ⁻¹' Iio 0
    have hO1 : IsOpen (D.core ∩ radialPoint ⁻¹' ψ.source) :=
      (contDiffOn_radialPoint.continuousOn.mono fun y hy =>
        (D.core_subset hy).1).isOpen_inter_preimage D.isOpen_core ψ.open_source
    have hOo : IsOpen O := (D.contDiffOn_height.continuousOn.mono fun y hy =>
      (D.core_subset hy.1).1).isOpen_inter_preimage hO1 isOpen_Iio
    set g : E4 → ℝ := fun y => ψ (radialPoint y) 0
    have hc : ∀ y ∈ O, 0 < rootFst (-D.height y) (g y) := fun y hy =>
      rootFst_pos_iff.2 (Or.inr (neg_pos.2 (show D.height y < 0 from hy.2)))
    refine ⟨O, fun y => (rootSnd (-D.height y) (g y),
      rootFst (-D.height y) (g y) • ν (radialPoint y)), hOo,
      ⟨⟨D.cutSet_subset_core hcut, hxψ⟩, hp'⟩, fun y hy => ?_, fun y hy h0 => ?_,
      fun y hy w => ?_⟩
    · have hr : y ∈ radialDom := (D.core_subset hy.1.1).1
      have hrp : ContDiffAt ℝ ∞ radialPoint y :=
        contDiffOn_radialPoint.contDiffAt (isOpen_radialDom.mem_nhds hr)
      have hP : ContDiffAt ℝ ∞ (fun z => -D.height z) y :=
        (D.contDiffOn_height.contDiffAt (isOpen_radialDom.mem_nhds hr)).neg
      have hg : ContDiffAt ℝ ∞ g y := by
        have h := contMDiffOn_of_mem_maximalAtlas hl.mem_atlas
        rw [contMDiffOn_iff_contDiffOn] at h
        exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y
          ((h.contDiffAt (ψ.open_source.mem_nhds hy.1.2)).comp y hrp)
      exact ((contDiffAt_rootSnd hP hg (hc y hy)).prodMk ((contDiffAt_rootFst hP hg (hc y hy)).smul
        ((hl.contDiffOn.contDiffAt (ψ.open_source.mem_nhds hy.1.2)).comp y hrp))).contDiffWithinAt
    · have := congrArg Prod.snd h0
      simp only [Prod.snd_zero, smul_eq_zero] at this
      rcases this with h | h
      · exact (hc y hy.1).ne' h
      · simpa [h] using hl.norm_eq _ hy.1.1.2
    · obtain ⟨a, v⟩ := w
      rw [D.mk_mem_iff hd hl hsub hy.2 hy.1.1.1 hy.1.1.2]
      set x := radialPoint y
      set c := ⟪ν x, v⟫_ℝ with hcdef
      have hp := hy.1.2
      constructor
      · rintro ⟨hv, h1, h2⟩
        have hc0 : c ≠ 0 := fun e => by
          rw [e] at h1
          nlinarith [show D.height y < 0 from hp, sq_nonneg a]
        rcases eq_root_or_neg_of_eqs (p := -D.height y) (h := g y) (v := a) hc0
          (by rw [Real.norm_eq_abs, sq_abs]; linarith) (by rw [smul_eq_mul]; linarith) with
          ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl (Prod.ext e2 (by rw [hv, e1]))
        · exact Or.inr (Prod.ext e2 (by rw [hv, e1, neg_smul]; rfl))
      · intro hw
        obtain ⟨e1, e2⟩ := rootFst_eqs (hc y hy.1)
        rw [Real.norm_eq_abs, sq_abs] at e1
        rw [smul_eq_mul] at e2
        have hνν : ⟪ν x, ν x⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, hl.norm_eq x hy.1.1.2, one_pow]
        set σ := rootSnd (-D.height y) (g y)
        set τ := rootFst (-D.height y) (g y)
        obtain ⟨δ, hδ, rfl, rfl⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ a = δ * σ ∧
            v = (δ * τ) • ν x := by
          rcases hw with hw | hw
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
            exact ⟨1, Or.inl rfl, (one_mul _).symm, by rw [one_mul]⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
            exact ⟨-1, Or.inr rfl, by simp [σ], by simp [τ, x]⟩
        have hcτ : c = δ * τ := by rw [hcdef, real_inner_smul_right, hνν, mul_one]
        rw [hcτ]
        rcases hδ with rfl | rfl <;> exact ⟨rfl, by linarith, by linarith⟩
  · -- off the cut the section is the sheet
    set R : Set E4 := radialDom ∩ radialPoint ⁻¹' D.dom
    have hR : IsOpen R :=
      contDiffOn_radialPoint.continuousOn.isOpen_inter_preimage isOpen_radialDom D.isOpen_dom
    set O : Set E4 := (cutSet F f)ᶜ ∩ ((tsupport D.cutoff)ᶜ ∪
      (R ∩ (fun y => rootFst (D.height y) (D.equation y)) ⁻¹' Ioi 0))
    have hcont : ContinuousOn (fun y => rootFst (D.height y) (D.equation y)) R := fun y hy => by
      have hp := (D.contDiffOn_height.continuousOn.continuousAt (isOpen_radialDom.mem_nhds hy.1))
      have he := (D.contDiffAt_equation hy.1 hy.2).continuousAt
      exact ((((hp.pow 2).add (he.norm.pow 2)).sqrt.add hp).div_const 2).sqrt.continuousWithinAt
    have hcutc : IsClosed (cutSet F f) := (hd.isCompact_cutSet hFc).isClosed
    refine ⟨O, D.sheet, hcutc.isOpen_compl.inter ((isClosed_tsupport _).isOpen_compl.union
      (hcont.isOpen_inter_preimage hR isOpen_Ioi)), ⟨hcut, ?_⟩, fun y hy => ?_, fun y hy h0 => ?_,
      fun y hy w => ⟨fun h => h.2.2 hy.1.1, fun h => ⟨hy.2, fun hc => absurd hc hy.1.1,
        fun _ => h⟩⟩⟩
    · by_cases h : y₀ ∈ tsupport D.cutoff
      · exact Or.inr ⟨D.tsupport_cutoff h, rootFst_nonneg.lt_of_ne fun e => hcut
          (D.mem_cutSet_of_rootFst_eq_zero hd hy₀ (D.tsupport_cutoff h) e.symm)⟩
      · exact Or.inl h
    · refine ContDiffAt.contDiffWithinAt ?_
      rcases hy.2 with h | ⟨h, ha⟩
      · refine (contDiffAt_const (c := ((1 : ℝ), (0 : E3)))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with z hz
        simp [sheet, hz]
      · have hP := D.contDiffOn_height.contDiffAt (isOpen_radialDom.mem_nhds h.1)
        have hE := D.contDiffAt_equation h.1 h.2
        exact ((D.contDiff_cutoff.contDiffAt.mul (contDiffAt_rootFst hP hE ha)).add
          (contDiffAt_const.sub D.contDiff_cutoff.contDiffAt)).prodMk
          (D.contDiff_cutoff.contDiffAt.smul (contDiffAt_rootSnd hP hE ha))
    · exact (D.sheet_fst_pos hd ⟨hy.2, hy.1.1⟩).ne' (congrArg Prod.fst h0)

omit hd in
/-- The cover is symmetric. -/
theorem neg_mem {y : E4} {w : ℝ × E3} (h : (y, w) ∈ D.coverSet) : (y, -w) ∈ D.coverSet := by
  obtain ⟨hy, h1, h2⟩ := h
  refine ⟨hy, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨ha, ⟨u, hu⟩, hn⟩ := h1 hc
    exact ⟨neg_eq_zero.2 ha, ⟨-u, by rw [map_neg, hu]; rfl⟩, by
      show ‖-w.2‖ ^ 2 = _
      rw [norm_neg]
      exact hn⟩
  · rcases h2 hc with h | h
    · exact Or.inr (show -w = _ by rw [show w = D.sheet y from h])
    · exact Or.inl (show -w = _ by rw [show w = -D.sheet y from h, neg_neg])

/-- Over a point of the cut the fibre lies on the normal line, at the square root of the height. -/
theorem exists_normal_of_mem_cutSet {y : E4} (hy : y ∈ cutSet F f) :
    ∃ n : E3, ‖n‖ = 1 ∧ ∀ w : ℝ × E3,
      (y, w) ∈ D.coverSet ↔ w.1 = 0 ∧ ∃ t : ℝ, w.2 = t • n ∧ t ^ 2 = -D.height y := by
  obtain ⟨-, hxF, he, -⟩ := D.of_mem_cutSet hd hy
  obtain ⟨ψ, ν, hxψ, -, hl⟩ := D.exists_localForm _ hxF
  have hn := hl.norm_eq _ hxψ
  have hg : ψ (radialPoint y) 0 = 0 := by
    have h := he
    rw [equation, hl.apply_eq _ hxψ, smul_eq_zero] at h
    exact h.resolve_right fun e => by simp [e] at hn
  refine ⟨_, hn, fun w => ⟨fun h => ?_, fun h => ⟨hd.cutSet_subset_closedBall hy, fun _ => ?_,
    fun hc => absurd hy hc⟩⟩⟩
  · obtain ⟨ha, hr, hv⟩ := h.2.1 hy
    obtain ⟨t, ht⟩ := (D.mem_range_fderiv_iff hl hxψ hg).1 hr
    refine ⟨ha, t, ht, ?_⟩
    simpa [show w.2 = _ from ht, norm_smul, hn] using hv
  · obtain ⟨ha, t, ht, ht'⟩ := h
    refine ⟨ha, (D.mem_range_fderiv_iff hl hxψ hg).2 ⟨t, ht⟩, ?_⟩
    simpa [ht, norm_smul, hn] using ht'

/-- Every point of the ball has a point of the cover above it. -/
theorem exists_mem {y : E4} (hy : y ∈ closedBall (0 : E4) 1) : ∃ w, (y, w) ∈ D.coverSet := by
  by_cases hc : y ∈ cutSet F f
  · obtain ⟨n, -, hn⟩ := D.exists_normal_of_mem_cutSet hd hc
    exact ⟨(0, Real.sqrt (-D.height y) • n), (hn _).2 ⟨rfl, _, rfl,
      Real.sq_sqrt (neg_nonneg.2 (D.of_mem_cutSet hd hc).2.2.2)⟩⟩
  · exact ⟨D.sheet y, hy, fun h => absurd h hc, fun _ => Or.inl rfl⟩

/-- There are at most two points over a point, opposite to each other. -/
theorem eq_or_eq_neg {y : E4} {w w' : ℝ × E3} (h : (y, w) ∈ D.coverSet)
    (h' : (y, w') ∈ D.coverSet) : w' = w ∨ w' = -w := by
  by_cases hc : y ∈ cutSet F f
  · obtain ⟨n, -, hn⟩ := D.exists_normal_of_mem_cutSet hd hc
    obtain ⟨ha, t, ht, ht2⟩ := (hn w).1 h
    obtain ⟨ha', t', ht', ht2'⟩ := (hn w').1 h'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (ht2'.trans ht2.symm) with e | e
    · exact Or.inl (Prod.ext (by rw [ha', ha]) (by rw [ht', ht, e]))
    · exact Or.inr (Prod.ext (show w'.1 = -w.1 by rw [ha', ha, neg_zero])
        (show w'.2 = -w.2 by rw [ht', ht, e, neg_smul]))
  · rcases h.2.2 hc with e | e <;> rcases h'.2.2 hc with e' | e'
    · exact Or.inl ((show w' = _ from e').trans (show w = _ from e).symm)
    · exact Or.inr (by rw [show w' = _ from e', show w = _ from e])
    · exact Or.inr (by rw [show w' = _ from e', show w = _ from e, neg_neg])
    · exact Or.inl ((show w' = _ from e').trans (show w = _ from e).symm)

/-- The two points coincide exactly over the pushed surface. -/
theorem eq_zero_iff {y : E4} {w : ℝ × E3} (h : (y, w) ∈ D.coverSet) :
    w = 0 ↔ y ∈ branchSet F f := by
  by_cases hc : y ∈ cutSet F f
  · obtain ⟨n, hn1, hn⟩ := D.exists_normal_of_mem_cutSet hd hc
    obtain ⟨ha, t, ht, ht2⟩ := (hn w).1 h
    obtain ⟨hrad, hxF, -, -⟩ := D.of_mem_cutSet hd hc
    have hn0 : n ≠ 0 := fun e => by simp [e] at hn1
    have hρ : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_radialDom hrad)
    conv_rhs => rw [← smul_stereoInv_radialPoint hrad, hd.smul_mem_branchSet_iff hρ]
    constructor
    · intro e
      rw [e, Prod.snd_zero, eq_comm, smul_eq_zero] at ht
      rw [ht.resolve_right hn0, height] at ht2
      exact ⟨hxF, by linarith⟩
    · intro e
      have : t ^ 2 = 0 := by rw [ht2, height, e.2]; ring
      rw [sq_eq_zero_iff] at this
      exact Prod.ext ha (by rw [ht, this, zero_smul]; rfl)
  · refine iff_of_false (fun e => ?_) fun hb =>
      hc (branchSet_subset_cutSet (fun x hx => (hd.mem_Ico hx).1) hb)
    have hp := D.sheet_fst_pos hd ⟨h.1, hc⟩
    rcases h.2.2 hc with e' | e' <;>
      rw [show w = _ from e'] at e <;> have := congrArg Prod.fst e <;> simp at this <;> linarith

omit hd in
/-- A map continuous at a limit point of a set vanishes there if it vanishes on the set. -/
theorem eq_zero_of_mem_closure {X : Type*} [TopologicalSpace X] {m : X} {S : Set X}
    {φ : X → ℝ} (hm : m ∈ closure S) (hφ : ContinuousAt φ m)
    (h : ∀ᶠ x in 𝓝[S] m, φ x = 0) : φ m = 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hm
  exact tendsto_nhds_unique (hφ.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun x hx => hx.symm))

/-- The cover is closed. -/
theorem isClosed_coverSet (hFc : IsCompact F) : IsClosed D.coverSet := by
  refine isClosed_of_closure_subset ?_
  rintro ⟨y, w⟩ hm
  have := mem_closure_iff_nhdsWithin_neBot.1 hm
  have hy : y ∈ closedBall (0 : E4) 1 :=
    (isClosed_closedBall.preimage continuous_fst).closure_subset_iff.2 (fun m hm => hm.1) hm
  by_cases hc : y ∈ cutSet F f
  · obtain ⟨-, hxF, -, -⟩ := D.of_mem_cutSet hd hc
    obtain ⟨ψ, ν, hxψ, hsub, hl⟩ := D.exists_localForm _ hxF
    have hcore := D.cutSet_subset_core hc
    have hrad := (D.core_subset hcore).1
    rw [show (y, w) = (y, (w.1, w.2)) from rfl, D.mk_mem_iff hd hl hsub hy hcore hxψ]
    have hev : ∀ᶠ m in 𝓝[D.coverSet] (y, w),
        m.2.2 = ⟪ν (radialPoint m.1), m.2.2⟫_ℝ • ν (radialPoint m.1) ∧
        m.2.1 ^ 2 - ⟪ν (radialPoint m.1), m.2.2⟫_ℝ ^ 2 = D.height m.1 ∧
        2 * m.2.1 * ⟪ν (radialPoint m.1), m.2.2⟫_ℝ = ψ (radialPoint m.1) 0 := by
      have h1 : ∀ᶠ m : E4 × (ℝ × E3) in 𝓝 (y, w), m.1 ∈ D.core ∧ radialPoint m.1 ∈ ψ.source :=
        (continuous_fst.tendsto (y, w)).eventually (inter_mem (D.isOpen_core.mem_nhds hcore)
          ((contDiffOn_radialPoint.continuousOn.continuousAt (isOpen_radialDom.mem_nhds hrad))
            (ψ.open_source.mem_nhds hxψ)))
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with m hm hmS
      exact (D.mk_mem_iff hd hl hsub hmS.1 hm.1 hm.2 m.2.1 m.2.2).1 hmS
    have hr : ContinuousAt (fun m : E4 × (ℝ × E3) => radialPoint m.1) (y, w) :=
      ContinuousAt.comp (g := radialPoint)
        (contDiffOn_radialPoint.continuousOn.continuousAt (isOpen_radialDom.mem_nhds hrad))
        continuousAt_fst
    have hν : ContinuousAt (fun m : E4 × (ℝ × E3) => ν (radialPoint m.1)) (y, w) :=
      ContinuousAt.comp (g := ν)
        (hl.contDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hxψ)) hr
    have hi : ContinuousAt (fun m : E4 × (ℝ × E3) => ⟪ν (radialPoint m.1), m.2.2⟫_ℝ) (y, w) :=
      hν.inner (continuous_snd.comp continuous_snd).continuousAt
    have ha : ContinuousAt (fun m : E4 × (ℝ × E3) => m.2.1) (y, w) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hh : ContinuousAt (fun m : E4 × (ℝ × E3) => D.height m.1) (y, w) :=
      ContinuousAt.comp (g := D.height)
        (D.contDiffOn_height.continuousOn.continuousAt (isOpen_radialDom.mem_nhds hrad))
        continuousAt_fst
    have hψ : ContinuousAt (fun m : E4 × (ℝ × E3) => ψ (radialPoint m.1) 0) (y, w) :=
      ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.continuousAt).comp
        (ContinuousAt.comp (g := ψ) (ψ.continuousAt hxψ) hr)
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq
        ((continuous_snd.comp continuous_snd).continuousAt.mono_left nhdsWithin_le_nhds)
        ((hi.smul hν).mono_left nhdsWithin_le_nhds) (hev.mono fun m h => h.1)
    · exact tendsto_nhds_unique_of_eventuallyEq
        (((ha.pow 2).sub (hi.pow 2)).mono_left nhdsWithin_le_nhds)
        (hh.mono_left nhdsWithin_le_nhds) (hev.mono fun m h => h.2.1)
    · exact tendsto_nhds_unique_of_eventuallyEq
        (((continuousAt_const.mul ha).mul hi).mono_left nhdsWithin_le_nhds)
        (hψ.mono_left nhdsWithin_le_nhds) (hev.mono fun m h => h.2.2)
  · have hb : y ∉ branchSet F f := fun h =>
      hc (branchSet_subset_cutSet (fun x hx => (hd.mem_Ico hx).1) h)
    obtain ⟨O, s, hO, hyO, hs, -, hfib⟩ := D.exists_section hd hFc hy hb
    rw [hfib y ⟨hyO, hy⟩]
    have hs' : ContinuousAt (fun m : E4 × (ℝ × E3) => s m.1) (y, w) :=
      ContinuousAt.comp (g := s) (hs.continuousOn.continuousAt (hO.mem_nhds hyO)) continuousAt_fst
    have h0 : ‖w - s y‖ * ‖w + s y‖ = 0 := by
      refine eq_zero_of_mem_closure (φ := fun m : E4 × (ℝ × E3) => ‖m.2 - s m.1‖ * ‖m.2 + s m.1‖)
        hm (((continuousAt_snd.sub hs').norm).mul (continuousAt_snd.add hs').norm) ?_
      filter_upwards [((continuous_fst.tendsto (y, w)).eventually
        (hO.mem_nhds hyO)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with m hm hmS
      rcases (hfib m.1 ⟨hm, hmS.1⟩ m.2).1 hmS with e | e <;> simp [e]
    rcases mul_eq_zero.1 h0 with e | e
    · exact Or.inl (sub_eq_zero.1 (norm_eq_zero.1 e))
    · exact Or.inr (eq_neg_of_add_eq_zero_left (norm_eq_zero.1 e))

/-- The cover is compact. -/
theorem isCompact_coverSet (hFc : IsCompact F) : IsCompact D.coverSet := by
  set K := tsupport D.cutoff
  have hK : IsCompact K := D.hasCompactSupport_cutoff
  set G : E4 → ℝ := fun y => Real.sqrt (Real.sqrt (D.height y ^ 2 + ‖D.equation y‖ ^ 2))
  have hG : ContinuousOn G K := fun y hy => by
    obtain ⟨h1, h2⟩ := D.tsupport_cutoff hy
    exact (((D.contDiffOn_height.continuousOn.continuousAt (isOpen_radialDom.mem_nhds h1)).pow
      2).add ((D.contDiffAt_equation h1 h2).continuousAt.norm.pow 2)).sqrt.sqrt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.bddAbove_image hG
  have hB' : ∀ y ∈ K, G y ≤ B := fun y hy => hB (mem_image_of_mem G hy)
  refine ((isCompact_closedBall (0 : E4) 1).prod
    (isCompact_closedBall (0 : ℝ × E3) (|B| + 1))).of_isClosed_subset
    (D.isClosed_coverSet hd hFc) ?_
  rintro ⟨y, w⟩ h
  refine ⟨h.1, mem_closedBall_zero_iff.2 ?_⟩
  by_cases hc : y ∈ cutSet F f
  · obtain ⟨n, hn1, hn⟩ := D.exists_normal_of_mem_cutSet hd hc
    obtain ⟨ha, t, ht, ht2⟩ := (hn w).1 h
    have hyK : y ∈ K :=
      subset_tsupport _ (by simp [D.cutoff_eq_one y (D.cutSet_subset_core hc)])
    have hle : |t| ≤ |B| + 1 := by
      have : |t| ≤ G y := by
        rw [← Real.sqrt_sq_eq_abs, ht2]
        exact Real.sqrt_le_sqrt ((neg_le_abs _).trans abs_le_sqrt_sq_add)
      linarith [hB' y hyK, le_abs_self B]
    exact max_le (by rw [ha, norm_zero]; positivity)
      (by rw [ht, norm_smul, hn1, mul_one]; exact hle)
  · suffices h' : ‖D.sheet y‖ ≤ |B| + 1 by
      rcases h.2.2 hc with e | e <;> rw [show w = _ from e]
      · exact h'
      · rwa [norm_neg]
    obtain ⟨h0, h1⟩ := D.cutoff_mem y
    by_cases hχ : D.cutoff y = 0
    · simp [sheet, hχ, Prod.norm_def]
    have hyK : y ∈ K := subset_tsupport _ hχ
    obtain ⟨hr, hdom⟩ := D.tsupport_cutoff hyK
    set p := D.height y
    set e := D.equation y
    have ha₀ : 0 < rootFst p e := rootFst_nonneg.lt_of_ne fun h0 =>
      hc (D.mem_cutSet_of_rootFst_eq_zero hd h.1 ⟨hr, hdom⟩ h0.symm)
    have hbound : rootFst p e ≤ |B| ∧ ‖rootSnd p e‖ ≤ |B| := by
      obtain ⟨h2, -⟩ := rootFst_eqs ha₀
      have hG' : G y ≤ |B| := (hB' y hyK).trans (le_abs_self B)
      have hR := abs_le_sqrt_sq_add (p := p) (h := e)
      have hs := rootFst_sq (p := p) (h := e)
      refine ⟨le_trans ?_ hG', le_trans ?_ hG'⟩
      · exact Real.le_sqrt_of_sq_le (by linarith [le_abs_self p])
      · exact Real.le_sqrt_of_sq_le (by linarith [neg_le_abs p])
    refine max_le ?_ ?_
    · show |D.cutoff y * rootFst p e + (1 - D.cutoff y)| ≤ _
      rw [abs_of_nonneg (add_nonneg (mul_nonneg h0 rootFst_nonneg) (by linarith))]
      nlinarith [abs_nonneg B, rootFst_nonneg (p := p) (h := e), hbound.1]
    · show ‖D.cutoff y • rootSnd p e‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg h0]
      nlinarith [abs_nonneg B, norm_nonneg (rootSnd p e), hbound.2]

end CoverData

end Knot.GordonLitherland

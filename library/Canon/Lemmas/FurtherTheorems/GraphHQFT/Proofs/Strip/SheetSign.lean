/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SideCone
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SlotGerm
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Local
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Orientation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Part
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# The signs of a system outside a ribbon graph at the sheets

A system of tetrahedra in the exterior of a ribbon graph leaves it by the triangles of the sheets on
the left, looking from the ends of the arcs, and enters it by those on the right.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.outgoing_sheetFace`: the signs.
-/

open Set Function Filter
open DefectTQFT.SurgeryHQFT.OpenBook (Model.det_eq Model.cross)
open RibbonGraphB
open FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff Topology

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

section

variable {σ c : ℝ} {w : ℂ}

/-- The point beside the axis that has the coordinates `w` on the side of a box. -/
def sideOffset (σ c : ℝ) (w : ℂ) : ℂ :=
  ((1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹) • ((σ : ℂ) - (2 * w.im) • Complex.I)

theorem sideOffset_re (σ c : ℝ) (w : ℂ) : (sideOffset σ c w).re =
    (1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹ * σ := by
  simp [sideOffset]

theorem sideOffset_im (σ c : ℝ) (w : ℂ) : (sideOffset σ c w).im =
    -((1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹ * (2 * w.im)) := by
  simp [sideOffset]

variable (hσ : σ = 1 ∨ σ = -1)

include hσ

theorem norm_sideOffset (hc : 0 ≤ 1 / 20 + c * w.re) : ‖sideOffset σ c w‖ = 1 / 20 + c * w.re := by
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h : 0 < √(1 + (2 * w.im) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [Complex.norm_eq_sqrt_sq_add_sq, sideOffset_re, sideOffset_im,
    show ((1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹ * σ) ^ 2 +
      (-((1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹ * (2 * w.im))) ^ 2 =
        (1 / 20 + c * w.re) ^ 2 *
          ((√(1 + (2 * w.im) ^ 2))⁻¹ ^ 2 * (σ ^ 2 + (2 * w.im) ^ 2)) by ring,
    hs, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity), mul_one,
    Real.sqrt_sq hc]

theorem sideBox_sideOffset (b : Bool) (hc : 0 < 1 / 20 + c * w.re) :
    sideBox σ b (sideOffset σ c w) =
      (1 / 2 + σ / 2, 1 / 2 + sheetSign b * (c * w.re / stripWidth), 2 * w.im) := by
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h : 0 < (1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹ :=
    mul_pos hc (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  rw [sideBox, norm_sideOffset hσ hc.le, sideOffset_re, sideOffset_im, add_sub_cancel_left, neg_neg,
    mul_comm σ, mul_assoc _ σ, hs, mul_one, mul_div_cancel_left₀ _ h.ne']

theorem sideOffset_mem (h₀ : 0 < c * w.re) (h₁ : c * w.re < stripWidth / 2) (h : |2 * w.im| < 1) :
    sideOffset σ c w ∈ besideAxis σ := by
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr : 0 < (1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹ :=
    mul_pos (by linarith) (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_sideOffset hσ (by linarith)]
    linarith
  · rw [norm_sideOffset hσ (by linarith)]
    linarith
  · rw [sideOffset_re, sideOffset_im, abs_neg, abs_mul, abs_mul _ σ, hs']
    exact mul_lt_mul_of_pos_left h (abs_pos.2 hr.ne')
  · rw [sideOffset_re, mul_comm σ, mul_assoc, hs, mul_one]
    exact hr

theorem exists_hasFDerivAt_sideOffset (hc : 0 < c) (h : 0 < 1 / 20 + c * w.re) :
    ∃ D, HasFDerivAt (sideOffset σ c) D w ∧ σ * D.det < 0 := by
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hp : 0 < 1 + (2 * w.im) ^ 2 := by positivity
  have hsq : DifferentiableAt ℝ (fun y : ℝ => √(1 + (2 * y) ^ 2)) w.im :=
    DifferentiableAt.sqrt (f := fun y : ℝ => 1 + (2 * y) ^ 2) (by fun_prop) hp.ne'
  have hdiff : DifferentiableAt ℝ (fun y : ℝ => (√(1 + (2 * y) ^ 2))⁻¹) w.im :=
    hsq.fun_inv (Real.sqrt_pos.2 hp).ne'
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun y : ℝ => (√(1 + (2 * y) ^ 2))⁻¹) d w.im :=
    ⟨_, hdiff.hasDerivAt⟩
  have hg := hd.comp_hasFDerivAt w Complex.imCLM.hasFDerivAt
  have hr := ((Complex.reCLM.hasFDerivAt (x := w)).const_mul c).const_add (1 / 20)
  have hv := (((Complex.imCLM.hasFDerivAt (x := w)).const_mul 2).smul_const Complex.I).const_sub
    (σ : ℂ)
  refine ⟨_, (hr.mul hg).smul hv, ?_⟩
  rw [Model.det_eq]
  have hv₀ : 0 < (√(1 + (2 * w.im) ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hp)
  have key : 0 < 2 * c * (1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹ ^ 2 := by positivity
  simp
  linear_combination key - 2 * c * (1 / 20 + c * w.re) * (√(1 + (2 * w.im) ^ 2))⁻¹ ^ 2 * hs

end

theorem continuous_sideOffset (σ c : ℝ) : Continuous (sideOffset σ c) := by
  refine ((continuous_const.add (continuous_const.mul Complex.continuous_re)).mul
    (Continuous.inv₀ (by fun_prop) fun w => (Real.sqrt_pos.2 (by positivity)).ne')).smul ?_
  fun_prop

namespace RibbonGraph

open DefectTQFT.SurgeryHQFT.OpenBook (Model.cross)

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- A sheet next to the middle of the arc, in the coordinates of the arc. -/
theorem exists_sheet_eq_arc (a : Γ.Flank) : ∃ α : ℝ, (α = 1 ∨ α = 2) ∧ ∀ s ζ : ℝ, s ≤ 1 / 2 →
    |ζ| ≤ 1 / 2 → sheet a (s, ζ) = Γ.arc a.1.1 (1 / 2 + outward (a.2 == a.1.2) / 2,
      1 / 2 + outward a.1.2 * (α / 2 * s), 2 * ζ) := by
  have h : ∀ s ζ α : ℝ, |ζ| ≤ 1 / 2 →
      armBlock a (α * s, min 1 (2 - 2 * |ζ|), max (-1) (min 1 (2 * ζ))) =
        Γ.arc a.1.1 (1 / 2 + outward (a.2 == a.1.2) / 2, 1 / 2 + outward a.1.2 * (α / 2 * s),
          2 * ζ) := fun s ζ α h => by
      have h' := abs_le.1 h
      rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
        armBlock]
      congr 2
      · ring
      · congr 1
        rw [AffineMap.lineMap_apply_module]
        cases a.1.2 <;> simp [level, outward] <;> ring
  by_cases hl : ∃ l : Γ.Leg, l.tip = a.1
  · obtain ⟨l, hl⟩ := hl
    obtain ⟨_, o⟩ := a
    subst hl
    exact ⟨2, .inr rfl, fun s ζ hs hζ => (block_arm l o hs).trans (h s ζ 2 hζ)⟩
  · refine ⟨1, .inl rfl, fun s ζ _ hζ => ?_⟩
    rw [sheet, block, dif_neg hl]
    convert h s ζ 1 hζ using 3
    exact (one_mul s).symm

theorem block_mem_body (a : Γ.Flank) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : block a p ∈ Γ.body := by
  refine Γ.mem_body_iff.2 ?_
  rcases block_cases a hp with ⟨s, hs, -, ha⟩ | ⟨l, -, s, hs, -, ha⟩
  · rw [show block a p = _ from ha p.2]
    exact .inr ⟨_, mem_image_of_mem _ (arm_mem_box (p := (s, p.2)) a ⟨hs, hp.2⟩)⟩
  · rw [show block a p = _ from ha _ hp.2.1 _ hp.2.2]
    exact .inl ⟨l.1, mem_image_of_mem _ (seat_mem l.sectors (l.2, a.2 != l.2.1)
      (p := (s, p.2)) ⟨hs, hp.2⟩).2⟩

/-- The corners of a triangle of a strip in the complex plane. -/
def complexCorner (rises near : Bool) (i : Fin 3) : ℂ :=
  ⟨(corner rises near i).1, (corner rises near i).2⟩

theorem cross_complexCorner (rises near : Bool) : Model.cross (complexCorner rises near 0)
    (complexCorner rises near 1) (complexCorner rises near 2) = -2 := by
  cases rises <;> cases near <;>
    simp [Model.cross, complexCorner, corner, cornerBit, level, outward] <;> norm_num

/-- Every triangle has inner points in the arc on the side of its box. -/
theorem exists_inner_point (rises near : Bool) : ∃ q : stdSimplex ℝ (Fin 3), (∀ i, 0 < q i) ∧
    (planeMap (complexCorner rises near) ⟨q 1, q 2⟩).re ∈ Ioo (0 : ℝ) (1 / 2) ∧
      |(planeMap (complexCorner rises near) ⟨q 1, q 2⟩).im| < 1 / 2 := by
  have h : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
      ∃ q : stdSimplex ℝ (Fin 3), (∀ i, 0 < q i) ∧ q 1 = b ∧ q 2 = c := fun a b c ha hb hc h =>
    ⟨⟨![a, b, c], fun i => by fin_cases i <;> simp [ha.le, hb.le, hc.le],
      by simpa [Fin.sum_univ_three] using h⟩,
      fun i => by fin_cases i <;> assumption, rfl, rfl⟩
  cases rises <;> cases near
  · obtain ⟨q, hq, h₁, h₂⟩ := h (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨q, hq, ?_⟩
    rw [h₁, h₂]
    simp [planeMap, complexCorner, corner, cornerBit, level, outward, abs_lt]
    norm_num
  · obtain ⟨q, hq, h₁, h₂⟩ := h (1 / 20) (3 / 5) (7 / 20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨q, hq, ?_⟩
    rw [h₁, h₂]
    simp [planeMap, complexCorner, corner, cornerBit, level, outward, abs_lt]
    norm_num
  · obtain ⟨q, hq, h₁, h₂⟩ := h (1 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨q, hq, ?_⟩
    rw [h₁, h₂]
    simp [planeMap, complexCorner, corner, cornerBit, level, outward, abs_lt]
    norm_num
  · obtain ⟨q, hq, h₁, h₂⟩ := h (7 / 20) (3 / 5) (1 / 20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨q, hq, ?_⟩
    rw [h₁, h₂]
    simp [planeMap, complexCorner, corner, cornerBit, level, outward, abs_lt]
    norm_num

/-- The thickened graph near a side of the box of an arc. -/
theorem eventually_arc_mem_body_iff (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (h₁ : p.1 ∈ Icc (0 : ℝ) 1)
    (h₂ : p.2.1 ∈ Ioo (0 : ℝ) 1) (h₃ : p.2.2 ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ y in 𝓝 p, Γ.arc r y ∈ Γ.body ↔ y.1 ∈ Icc (0 : ℝ) 1 := by
  have hp : p ∈ box := ⟨h₁, Ioo_subset_Icc_self h₂, Ioo_subset_Icc_self h₃⟩
  obtain ⟨D⟩ := FurtherTheorems.GraphHQFT.nonempty_thickChart (Γ.isThick_arc r)
  obtain ⟨N, hN, -, hpN, hbody⟩ := Γ.exists_body_eq_arc r rfl D hp fun c ⟨q, hq, h⟩ => by
    obtain ⟨e, -, -, he⟩ := Γ.arc_coupon r c p hp q hq h.symm
    rw [he] at h₂
    cases e <;> simp [level] at h₂
  filter_upwards [hN.mem_nhds hpN,
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => y.2.1)).mem_nhds h₂,
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => y.2.2)).mem_nhds h₃]
    with y hy hy₂ hy₃
  rw [hbody y ⟨hy, fun _ => hy₂.1.le, fun _ => hy₂.2.le⟩]
  exact ⟨fun h => h.1, fun h => ⟨h, trivial, Ioo_subset_Icc_self hy₃⟩⟩

theorem decide_outward_mul (o e : Bool) {d : ℝ} (h : outward (o == e) * d < 0) :
    decide (0 < outward e * (-2 * d)) = o := by
  cases o <;> cases e <;> simp [outward] at h ⊢ <;> linarith

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)} {η : ∀ q, Path (g q) x} {ι : Type}
  {tri : ι → C(stdSimplex ℝ (Fin 3), W.W)}

/-- **The sign of a free face on a sheet.** -/
theorem outgoing_sheetFace (T : (Γ.region g η tri).System φ) (a : Γ.Flank) (rises near : Bool)
    {e : Fin T.system.card × Fin 4} (he : T.system.mate e = none)
    (h : ∀ q, T.place (FieldTheoryResults.Orbifold.faceMapping T.system e q) = sheetFace a rises near q) :
    T.system.outgoing e = a.2 := by
  obtain ⟨q₀, hq₀, hre, him⟩ := exists_inner_point rises near
  obtain ⟨α, hα, hsheet⟩ := exists_sheet_eq_arc a
  have hα₀ : 0 < α ∧ α ≤ 2 := by rcases hα with rfl | rfl <;> norm_num
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  set σ : ℝ := outward (a.2 == a.1.2) with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    rw [hσdef]
    cases (a.2 == a.1.2)
    exacts [.inr rfl, .inl rfl]
  set c : ℝ := stripWidth * (α / 2) with hc
  have hc₀ : 0 < c := mul_pos hw (by linarith)
  set v := complexCorner rises near
  set w₀ := planeMap v ⟨q₀ 1, q₀ 2⟩
  have hcw : 0 < c * w₀.re ∧ c * w₀.re < stripWidth / 2 := by
    refine ⟨mul_pos hc₀ hre.1, ?_⟩
    rw [hc, mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith [hre.1, hre.2, hα₀.1, hα₀.2]) hw |>.trans_eq
      (by ring : stripWidth * (1 / 2) = _)
  set b := !a.1.2 with hb
  have hsign : sheetSign b = outward a.1.2 := by
    rw [hb]
    cases a.1.2 <;> rfl
  set F : ℂ → ℂ := sideOffset σ c ∘ planeMap v with hFdef
  have hv : Continuous (planeMap v) := by
    unfold planeMap
    fun_prop
  have hu : Continuous fun q : stdSimplex ℝ (Fin 3) => (⟨q 1, q 2⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)).mul
        continuous_const)
  let o : C(stdSimplex ℝ (Fin 3), ℂ) :=
    ⟨fun q => F ⟨q 1, q 2⟩, ((continuous_sideOffset σ c).comp hv).comp hu⟩
  have ho : F ⟨q₀ 1, q₀ 2⟩ ∈ besideAxis σ := sideOffset_mem hσ hcw.1 hcw.2 (by
    rw [abs_mul, abs_two]
    linarith)
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_sideOffset hσ hc₀ (w := w₀) (by linarith)
  have hF : HasFDerivAt F (D.comp (planeLin v)) ⟨q₀ 1, q₀ 2⟩ :=
    HasFDerivAt.comp (g := sideOffset σ c) (f := planeMap v) _ hD (hasFDerivAt_planeMap v _)
  have hdet' : (fderiv ℝ F ⟨q₀ 1, q₀ 2⟩).det = -2 * D.det := by
    rw [hF.fderiv]
    have := det_planeLin v
    rw [cross_complexCorner] at this
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      at this ⊢
    rw [this, mul_comm]
  have hbox : ∀ u ∈ besideAxis σ, ∀ t ∈ Icc (0 : ℝ) 1,
      sideBox σ b u + (-(σ / 2) * t, 0, 0) ∈ box := fun u hu t ⟨t₀, t₁⟩ => by
    obtain ⟨h₁, h₂⟩ := sideBox_mem_Ioo hσ b hu
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
    · show 1 / 2 + σ / 2 + -(σ / 2) * t ∈ Icc (0 : ℝ) 1
      rcases hσ with hσ | hσ <;> rw [hσ] <;> constructor <;> linarith
    · exact Ioo_subset_Icc_self h₁
    · exact Ioo_subset_Icc_self h₂
  have hB := sideBox_mem_Ioo hσ b ho
  have hB₁ : (sideBox σ b (F ⟨q₀ 1, q₀ 2⟩)).1 ∈ Icc (0 : ℝ) 1 := by
    show 1 / 2 + σ / 2 ∈ Icc (0 : ℝ) 1
    rcases hσ with hσ | hσ <;> rw [hσ] <;> norm_num
  obtain ⟨ε, hε, -, hreg⟩ := FurtherTheorems.GraphHQFT.exists_isRegularAt (Γ.isThick_arc a.1.1)
  have hreg := hreg (sideBox σ b (F ⟨q₀ 1, q₀ 2⟩)) ⟨⟨hB₁, trivial, Ioo_subset_Icc_self hB.2⟩,
    ⟨by linarith [hB.1.1], by linarith [hB.1.2]⟩, fun _ => hB.1.1, fun _ => hB.1.2⟩
  rw [outgoing_eq_of_sideBox (O := W.orientation.toOrientation) (f := T.place) (body := Γ.body)
    (e := Γ.arc a.1.1) (σ := σ) (b := b) (H := box) (F := F) T.isEmbedding.injective ?_
    (fun U hU hUo hne => ?_) he (fun q => ?_) hσ hbox (Γ.continuousOn_thick (.inl a.1.1))
    (Γ.injOn_thick (.inl a.1.1)) (fun p hp => ?_) hq₀ o ?_ (Eventually.of_forall fun _ => rfl)
    hF.differentiableAt ho ?_ hreg.1 (preservesAt_swap_iff.1 hreg.2)
    (Γ.eventually_arc_mem_body_iff a.1.1 hB₁ hB.1 hB.2)]
  · rw [hdet', hsign]
    exact decide_outward_mul a.2 a.1.2 hdet
  · exact disjoint_left.2 fun z hz => T.range_place.subset hz
  · have hev : ∀ᶠ q : stdSimplex ℝ (Fin 3) in 𝓝 q₀,
        (planeMap v ⟨q 1, q 2⟩).re ∈ Ioo (0 : ℝ) (1 / 2) ∧
          |(planeMap v ⟨q 1, q 2⟩).im| < 1 / 2 :=
      ((Complex.continuous_re.comp (hv.comp hu)).continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds hre)).and ((Complex.continuous_im.comp (hv.comp hu)).abs.continuousAt
          |>.eventually_lt_const him)
    filter_upwards [hev] with q ⟨hq, hq'⟩
    have hsum : ∑ i, (q i : ℝ) • corner rises near i =
        ((planeMap v ⟨q 1, q 2⟩).re, (planeMap v ⟨q 1, q 2⟩).im) := by
      rw [planeMap_eq_sum]
      simp [v, complexCorner, Fin.sum_univ_three, Prod.ext_iff]
    refine (h q).trans ((congrArg (sheet a) hsum).trans ((hsheet _ _ hq.2.le hq'.le).trans ?_))
    have hc' : c * (planeMap v ⟨q 1, q 2⟩).re / stripWidth =
        α / 2 * (planeMap v ⟨q 1, q 2⟩).re := by
      rw [hc, mul_assoc, mul_div_cancel_left₀ _ hw.ne']
    have := sideBox_sideOffset hσ b (c := c) (w := planeMap v ⟨q 1, q 2⟩)
      (by linarith [mul_pos hc₀ hq.1])
    rw [hc', hsign] at this
    exact congrArg (Γ.arc a.1.1) this.symm
  · rw [hdet']
    intro h₀
    rw [show D.det = 0 by linarith, mul_zero] at hdet
    exact lt_irrefl _ hdet
  · obtain ⟨x', hx'⟩ := hne
    obtain ⟨z, rfl⟩ := T.range_place.superset
      (show x' ∈ Γ.exterior from fun h => (hU hx').1 (interior_subset h))
    obtain ⟨t, y, hy, hyU⟩ := FurtherTheorems.GraphHQFT.exists_inner_mem T.system T.place hUo hx'
    exact ⟨_, hyU, T.isLocalCycleAt _ (T.place_cell_notMem hy)⟩
  · have hm := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem
      (fun i _ => q.2.1 i) q.2.2 fun i _ => corner_mem rises near i
    exact (h q).symm ▸ block_mem_body a (p := (_, FieldTheoryResults.CutOpen.edge _))
      ⟨hm.1, FieldTheoryResults.CutOpen.edge_mem hm.2⟩
  · exact Γ.mem_body_iff.2 (.inr ⟨_, mem_image_of_mem _ hp⟩)

end RibbonGraph

end FurtherTheory.GraphHQFT

end

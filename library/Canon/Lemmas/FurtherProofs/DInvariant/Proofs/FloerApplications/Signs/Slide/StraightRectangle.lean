import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.HS.StraighteningCoordinates
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BP.PlanePolygon
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Grid.RectanglePolygon
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.NICE.PolygonBelow

/-!
# A straight rectangle

In a disc of a surface with two families let the upper circles be two horizontals and the lower ones
verticals at finitely many levels.  Between two levels the horizontals bound a rectangle.  The
other levels cut it into squares, so its Euler measure is zero and no non-zero domain below it is
flat, and between two generators that differ at its corners it is an embedded square of index one.
The two parallel copies of the kept circle of a thin slide bound such rectangles.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.IsStraightRectangle`: the picture.
* `FurtherProofs.DInvariant.FarFloer.Signs.IsStraightRectangle.hasNoFlatDomainsBelow`: no flat
  domain below.
* `FurtherProofs.DInvariant.FarFloer.Signs.IsStraightRectangle.exists_class`: the square.
* `FurtherProofs.DInvariant.FarFloer.Signs.IsStraightRectangle.exists_class_one`: on a pointed
  diagram it has index one. -/

noncomputable section

open Set Function Metric Topology Filter HeegaardFloer Manifold3 SymmetricProductSpace

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis Complex

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.FarFloer.Signs

open FurtherProofs.DInvariant

/-- A closed rectangle is a closed disc with the open one as the image of the open disc. -/
theorem exists_rectangle_disc {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = Ioo a b ×ℂ Ioo c d ∧ E '' closedBall 0 1 = Icc a b ×ℂ Icc c d := by
  set p := (b - a) / 2 with hp
  set q := (d - c) / 2 with hq
  have hp0 : 0 < p := by rw [hp]; linarith
  have hq0 : 0 < q := by rw [hq]; linarith
  set F : ℝ × ℝ → ℂ := fun v => ⟨(a + b) / 2 + p * v.1, (c + d) / 2 + q * v.2⟩ with hF
  have hFc : Continuous F :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
        (continuous_const.add (continuous_const.mul continuous_snd)))
  have hFi : Injective F := fun v w h => by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    simp only [hF, add_right_inj, mul_eq_mul_left_iff, hp0.ne', hq0.ne', or_false] at h1 h2
    exact Prod.ext h1 h2
  have hpre : ∀ z : ℂ, F ((z.re - (a + b) / 2) / p, (z.im - (c + d) / 2) / q) = z := fun z => by
    apply Complex.ext <;> simp only [hF] <;> field_simp <;> ring
  refine ⟨F ∘ Grid.squareMap, (hFc.comp Grid.continuous_squareMap).continuousOn,
    (hFi.comp Grid.squareMap_injective).injOn, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff, ← Grid.norm_squareMap, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_lt, abs_lt] at hw
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [comp_apply, hF] <;>
        nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hv : ‖((z.re - (a + b) / 2) / p, (z.im - (c + d) / 2) / q)‖ < 1 := by
        rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt,
          lt_div_iff₀ hp0, div_lt_iff₀ hp0, lt_div_iff₀ hq0, div_lt_iff₀ hq0]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      obtain ⟨w, -, hw⟩ := Grid.exists_squareMap_eq hv.le
      exact ⟨w, by rw [mem_ball_zero_iff, ← Grid.norm_squareMap, hw]; exact hv,
        by rw [comp_apply, hw, hpre]⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := Grid.abs_squareMap_le (mem_closedBall_zero_iff.1 hw)
      rw [abs_le] at h1 h2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [comp_apply, hF] <;>
        nlinarith [h1.1, h1.2, h2.1, h2.2]
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hv : ‖((z.re - (a + b) / 2) / p, (z.im - (c + d) / 2) / q)‖ ≤ 1 := by
        rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le,
          le_div_iff₀ hp0, div_le_iff₀ hp0, le_div_iff₀ hq0, div_le_iff₀ hq0]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      obtain ⟨w, hw1, hw⟩ := Grid.exists_squareMap_eq hv
      exact ⟨w, mem_closedBall_zero_iff.2 hw1, by rw [comp_apply, hw, hpre]⟩

/-- The disc `φ` on `U` shows a rectangle over `[x₀, x₁]`: on it the lower circles are the
verticals at the levels `L` and the upper ones the horizontals at `0` and at `1`, which are arcs
of two different circles `k` and `s` over the interval. -/
structure IsStraightRectangle {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    (low upp : Fin d → Circle → S) (φ : ℂ → S) (U : Set ℂ) (L : Finset ℝ) (x₀ x₁ : ℝ)
    (k s : Fin d) : Prop where
  /-- The picture is a disc. -/
  isDisc : BP.IsDisc φ U
  /-- It holds the closed rectangle. -/
  box_subset : Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1 ⊆ U
  /-- The left side is at a level. -/
  left : x₀ ∈ L
  /-- So is the right one. -/
  right : x₁ ∈ L
  /-- The rectangle is not empty. -/
  lt : x₀ < x₁
  /-- The lower circles are the verticals. -/
  mem_lower : ∀ z ∈ U, φ z ∈ circleSet low ↔ z.re ∈ L
  /-- The upper circles are the horizontals. -/
  mem_upper : ∀ z ∈ U, φ z ∈ circleSet upp ↔ z.im = 0 ∨ z.im = 1
  /-- The bottom lies on the circle `k`. -/
  bottom : ∀ x ∈ Icc x₀ x₁, φ x ∈ range (upp k)
  /-- The top lies on the circle `s`. -/
  top : ∀ x ∈ Icc x₀ x₁, φ (x + I) ∈ range (upp s)
  /-- These are two circles. -/
  ne : k ≠ s

namespace IsStraightRectangle

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {low upp : Fin d → Circle → S} {φ : ℂ → S} {U : Set ℂ} {L : Finset ℝ} {x₀ x₁ : ℝ}
  {k s : Fin d} (P : IsStraightRectangle low upp φ U L x₀ x₁ k s)

omit P in
/-- The open rectangle lies in the closed one. -/
theorem openBox_subset : Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1 ⊆ Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1 :=
  reProdIm_subset_iff.2 (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

include P

omit [RiemannSurface S] [CompactSpace S] in
/-- The open rectangle lies in the picture. -/
theorem open_subset : Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1 ⊆ U := openBox_subset.trans P.box_subset

omit [CompactSpace S] in
/-- The open rectangle is open in the surface. -/
theorem isOpen_image : IsOpen (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)) :=
  P.isDisc.isOpen_image (isOpen_Ioo.reProdIm isOpen_Ioo) P.open_subset

omit [RiemannSurface S] [CompactSpace S] in
/-- The closed rectangle is compact. -/
theorem isCompact_image : IsCompact (φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1)) := by
  obtain ⟨E, hEc, -, -, hcl⟩ := exists_rectangle_disc P.lt (zero_lt_one (α := ℝ))
  exact (hcl ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hEc).image_of_continuousOn
    (P.isDisc.contMDiffOn.continuousOn.mono P.box_subset)

omit [RiemannSurface S] [CompactSpace S] in
/-- A point of the picture is in the open rectangle of the disc exactly when its coordinate is. -/
theorem mem_image_iff {z : ℂ} (hz : z ∈ U) :
    φ z ∈ φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1) ↔ z ∈ Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1 :=
  P.isDisc.injOn.mem_image_iff P.open_subset hz

omit [RiemannSurface S] [CompactSpace S] in
/-- The edge of the rectangle lies on the circles. -/
theorem mem_circles {z : ℂ} (hz : z ∈ Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1)
    (hn : z ∉ Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1) : φ z ∈ circleSet low ∪ circleSet upp := by
  rw [mem_union, P.mem_lower z (P.box_subset hz), P.mem_upper z (P.box_subset hz)]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  by_contra h
  simp only [not_or] at h
  exact hn ⟨⟨h1.lt_of_ne fun e => h.1 (e ▸ P.left), h2.lt_of_ne fun e => h.1 (e ▸ P.right)⟩,
    h3.lt_of_ne (Ne.symm h.2.1), h4.lt_of_ne h.2.2⟩

omit [CompactSpace S] in
/-- The indicator is constant near every point off the circles. -/
theorem eventually_indicator : ∀ x ∉ circleSet low ∪ circleSet upp, ∀ᶠ y in 𝓝 x,
    ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1 y : ℤ) =
      (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1 x := by
  intro x hx
  by_cases hxR : x ∈ (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1))
  · filter_upwards [P.isOpen_image.mem_nhds hxR] with y hy
    rw [indicator_of_mem hy, indicator_of_mem hxR, Pi.one_apply, Pi.one_apply]
  · have hxK : x ∉ (φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1)) := by
      rintro ⟨z, hz, rfl⟩
      exact hx (P.mem_circles hz fun h => hxR (mem_image_of_mem φ h))
    filter_upwards [P.isCompact_image.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    rw [indicator_of_notMem fun h => hy (image_mono openBox_subset h), indicator_of_notMem hxR]

omit [CompactSpace S] in
/-- So it is constant on the regions. -/
theorem indicator_eq_of_mem (x : S) (_ : x ∉ circleSet low ∪ circleSet upp) :
    ∀ y ∈ connectedComponentIn (circleSet low ∪ circleSet upp)ᶜ x,
      ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1 y : ℤ) =
        (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1 x := fun _ hy =>
  BP.eq_of_mem_connectedComponentIn (U' := (circleSet low ∪ circleSet upp)ᶜ)
    (fun q hq => P.eventually_indicator q hq) hy

omit [CompactSpace S] in
/-- **The positive chart at a crossing of the rectangle**, with the sides of its quarters. -/
theorem exists_corner {l h : ℝ} (hl : l ∈ L) (hh : h = 0 ∨ h = 1) (hU : (⟨l, h⟩ : ℂ) ∈ U)
    {N : Set ℂ} (hN : N ∈ 𝓝 (⟨l, h⟩ : ℂ)) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (φ ⟨l, h⟩) Ψ ∧
      (∀ x ∈ Ψ.source, (x ∈ circleSet low ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet upp ↔ (Ψ x).re = 0)) ∧
      ∀ i : ZMod 4, ∃ z ∈ N, z ∈ U ∧ φ z = quadrantPoint (CornerChart.onUniv Ψ) i ∧
        φ z ∉ circleSet low ∪ circleSet upp ∧
        (l < z.re ↔ i = 0 ∨ i = 1) ∧ (z.re < l ↔ i = 2 ∨ i = 3) ∧
        (h < z.im ↔ i = 1 ∨ i = 2) ∧ (z.im < h ↔ i = 0 ∨ i = 3) := by
  classical
  set v : ℂ := ⟨l, h⟩ with hv
  set F : ℂ → ℂ := fun z => I * (z - v) with hF
  have hFre : ∀ z, (F z).re = h - z.im := fun z => by simp [hF, hv]
  have hFim : ∀ z, (F z).im = z.re - l := fun z => by simp [hF, hv]
  have hFc : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hF0 : F v = 0 := by simp [hF]
  have hdF : HasFDerivAt F (I • ContinuousLinearMap.id ℝ ℂ) v := by
    simpa [hF, smul_eq_mul] using ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const v).const_mul I
  have hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ v : ℂ →L[ℝ] ℂ).det * (fderiv ℝ F v).det := by
    refine mul_pos (P.isDisc.det_pos v hU) ?_
    rw [hdF.fderiv, ModelDisk.clm_det]
    simp [ModelDisk.clmHol, ModelDisk.clmAnti, normSq_apply]
  set N' : Set ℂ := N ∩ (Complex.re ⁻¹' (↑(L.erase l) : Set ℝ)ᶜ ∩
    Complex.im ⁻¹' ({0, 1} \ {h} : Set ℝ)ᶜ)
  have hN' : N' ∈ 𝓝 v := inter_mem hN (inter_mem
    (Complex.continuous_re.continuousAt.preimage_mem_nhds
      ((L.erase l).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [hv])))
    (Complex.continuous_im.continuousAt.preimage_mem_nhds
      (((toFinite ({0, 1} : Set ℝ)).sdiff).isClosed.isOpen_compl.mem_nhds (by simp [hv]))))
  obtain ⟨Ψ, r, hr, hΨ, hrep⟩ := HS.exists_straightening_coordinates P.isDisc.isOpen
    P.isDisc.contMDiffOn P.isDisc.injOn hU hFc hF0 hdet hN'
  have hax : ∀ x ∈ Ψ.source, (x ∈ circleSet low ↔ (Ψ x).im = 0) ∧
      (x ∈ circleSet upp ↔ (Ψ x).re = 0) := fun x hx => by
    obtain ⟨z, hzU, hzN, rfl, hval⟩ := hrep x hx
    rw [P.mem_lower z hzU, P.mem_upper z hzU, hval]
    simp only [Complex.smul_re, Complex.smul_im, hFre, hFim, smul_eq_mul, mul_eq_zero,
      inv_eq_zero, hr.ne', false_or, sub_eq_zero]
    refine ⟨⟨fun e => by_contra fun hne => hzN.2.1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, e⟩)),
      fun e => e ▸ hl⟩, ⟨fun e => by_contra fun hne => hzN.2.2 ⟨by simpa using e, Ne.symm hne⟩,
      fun e => e ▸ hh⟩⟩
  refine ⟨Ψ, hΨ, hax, fun i => ?_⟩
  have hmid : ((1 + I) / 2 * I ^ i.val : ℂ) ∈ sector i := CornerChart.middle_mem_sector i
  set w : ℂ := (1 + I) / 2 * I ^ i.val with hw
  have hwt : w ∈ Ψ.target := hΨ.target_eq ▸ sector_subset_ball i hmid
  obtain ⟨z, hzU, hzN, hzx, hval⟩ := hrep _ (Ψ.map_target hwt)
  rw [Ψ.right_inv hwt] at hval
  have hre : h - z.im = r * w.re := by
    rw [← hFre, hval, Complex.smul_re, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
  have him : z.re - l = r * w.im := by
    rw [← hFim, hval, Complex.smul_im, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
  refine ⟨z, hzN.1, hzU, by rw [hzx, quadrantPoint, CornerChart.onUniv_symm_apply], ?_, ?_⟩
  · rw [hzx]
    rintro (e | e)
    · refine im_ne_zero_of_mem_sector hmid ?_
      have := (hax _ (Ψ.map_target hwt)).1.1 e
      rwa [Ψ.right_inv hwt] at this
    · refine re_ne_zero_of_mem_sector hmid ?_
      have := (hax _ (Ψ.map_target hwt)).2.1 e
      rwa [Ψ.right_inv hwt] at this
  obtain ⟨-, s1, s2⟩ := (mem_sector_iff i w).1 hmid
  rcases quarter_cases i with rfl | rfl | rfl | rfl <;>
    norm_num [show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
      show (1 : ZMod 4).val = 1 from rfl] at s1 s2 <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
      | exact iff_of_true (by nlinarith) (by decide)
      | exact iff_of_false (by nlinarith) (by decide)

omit P in
/-- A point between two levels lies between neighbouring ones. -/
theorem exists_gap {a b x : ℝ} (ha : a ∈ L) (hb : b ∈ L) (hx : x ∈ Ioo a b) (hxL : x ∉ L) :
    ∃ a' ∈ L, ∃ b' ∈ L, a ≤ a' ∧ b' ≤ b ∧ x ∈ Ioo a' b' ∧ ∀ c ∈ L, c ∉ Ioo a' b' := by
  classical
  set A := L.filter (· < x)
  set B := L.filter (x < ·)
  have hA : A.Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, hx.1⟩⟩
  have hB : B.Nonempty := ⟨b, Finset.mem_filter.2 ⟨hb, hx.2⟩⟩
  obtain ⟨haL, hax⟩ := Finset.mem_filter.1 (A.max'_mem hA)
  obtain ⟨hbL, hxb⟩ := Finset.mem_filter.1 (B.min'_mem hB)
  refine ⟨_, haL, _, hbL, A.le_max' a (Finset.mem_filter.2 ⟨ha, hx.1⟩),
    B.min'_le b (Finset.mem_filter.2 ⟨hb, hx.2⟩), ⟨hax, hxb⟩, fun c hc hI => ?_⟩
  rcases lt_trichotomy c x with e | rfl | e
  · exact (A.le_max' c (Finset.mem_filter.2 ⟨hc, e⟩)).not_gt hI.1
  · exact hxL hc
  · exact (B.min'_le c (Finset.mem_filter.2 ⟨hc, e⟩)).not_gt hI.2

omit [RiemannSurface S] [CompactSpace S] in
/-- **Between neighbouring levels the rectangle is a square** read in the disc: a closed disc
with the rest on the circles, four corners and the two signs at each of them. -/
theorem exists_cellDisc {a b : ℝ} (ha : a ∈ L) (hb : b ∈ L) (hab : a < b) (ha₀ : x₀ ≤ a)
    (hb₁ : b ≤ x₁) (hgap : ∀ c ∈ L, c ∉ Ioo a b) :
    ∃ (E : ℂ → ℂ) (C : Set ℂ), ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = Ioo a b ×ℂ Ioo (0 : ℝ) 1 ∧ E '' closedBall 0 1 ⊆ U ∧
      (∀ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1, φ z ∉ circleSet low ∪ circleSet upp) ∧
      (∀ z ∈ E '' closedBall 0 1, z ∉ Ioo a b ×ℂ Ioo (0 : ℝ) 1 →
        φ z ∈ circleSet low ∪ circleSet upp) ∧
      C.Finite ∧ C.ncard = 4 ∧ C ⊆ E '' closedBall 0 1 ∧
      (∀ z ∈ E '' closedBall 0 1, φ z ∈ circleSet low ∩ circleSet upp ↔ z ∈ C) ∧
      ∀ v ∈ C, ∃ (N : Set ℂ) (sa sb : ℂ → ℝ), IsOpen N ∧ v ∈ N ∧ N ⊆ U ∧
        ContinuousOn sa N ∧ ContinuousOn sb N ∧
        (∀ u ∈ N, (φ u ∈ circleSet low ↔ sa u = 0) ∧ (φ u ∈ circleSet upp ↔ sb u = 0)) ∧
        (∀ j : ZMod 4, ∃ᶠ u in 𝓝 v, 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb u ∧
          0 < (-1 : ℝ) ^ (j.val / 2) * sa u) ∧
        ∀ u ∈ N, u ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1 ↔ 0 < sb u ∧ 0 < sa u := by
  classical
  obtain ⟨E, hEc, hEi, hop, hcl⟩ := exists_rectangle_disc hab (zero_lt_one (α := ℝ))
  have hKU : E '' closedBall 0 1 ⊆ U := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcl.le hz
    exact P.box_subset ⟨⟨ha₀.trans h1, h2.trans hb₁⟩, h3⟩
  have hSK : Ioo a b ×ℂ Ioo (0 : ℝ) 1 ⊆ E '' closedBall 0 1 :=
    hop ▸ image_mono ball_subset_closedBall
  have hoff : ∀ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1, φ z ∉ circleSet low ∪ circleSet upp :=
    fun z hz => by
    rw [mem_union, P.mem_lower z (hKU (hSK hz)), P.mem_upper z (hKU (hSK hz))]
    rintro (e | e | e)
    exacts [hgap _ e hz.1, hz.2.1.ne' e, hz.2.2.ne e]
  have hends : ∀ {z : ℂ}, z ∈ E '' closedBall 0 1 → z.re ∈ L → z.re = a ∨ z.re = b :=
    fun {z} hz hl => by
      obtain ⟨⟨h1, h2⟩, -⟩ := hcl.le hz
      by_contra h
      rw [not_or] at h
      exact hgap _ hl ⟨h1.lt_of_ne (Ne.symm h.1), h2.lt_of_ne h.2⟩
  have hbd : ∀ z ∈ E '' closedBall 0 1, z ∉ Ioo a b ×ℂ Ioo (0 : ℝ) 1 →
      φ z ∈ circleSet low ∪ circleSet upp := by
    intro z hz hzS
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcl.le hz
    rw [mem_union, P.mem_lower z (hKU hz), P.mem_upper z (hKU hz)]
    by_contra h
    simp only [not_or] at h
    exact hzS ⟨⟨h1.lt_of_ne fun e => h.1 (e ▸ ha), h2.lt_of_ne fun e => h.1 (e ▸ hb)⟩,
      h3.lt_of_ne (Ne.symm h.2.1), h4.lt_of_ne h.2.2⟩
  set C : Set ℂ := ({a, b} : Set ℝ) ×ℂ ({0, 1} : Set ℝ) with hC
  have hCeq : C = {(⟨a, 0⟩ : ℂ), ⟨a, 1⟩, ⟨b, 0⟩, ⟨b, 1⟩} := by
    ext z
    simp [hC, mem_reProdIm, Complex.ext_iff]
    tauto
  have hcard : C.ncard = 4 := by
    rw [hCeq, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair] <;>
      simp [Complex.ext_iff, hab.ne]
  refine ⟨E, C, hEc, hEi, hop, hKU, hoff, hbd, hCeq ▸ toFinite _, hcard, ?_, ?_, ?_⟩
  · rintro z ⟨hz1, hz2⟩
    refine hcl.ge ⟨?_, ?_⟩
    · rcases hz1 with e | e <;> rw [mem_preimage, e] <;>
        [exact left_mem_Icc.2 hab.le; exact right_mem_Icc.2 hab.le]
    · rcases hz2 with e | e <;> rw [mem_preimage, e] <;>
        [exact left_mem_Icc.2 zero_le_one; exact right_mem_Icc.2 zero_le_one]
  · intro z hz
    rw [mem_inter_iff, P.mem_lower z (hKU hz), P.mem_upper z (hKU hz)]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · exact hends hz h.1
    · rcases h.1 with e | e <;> rw [e] <;> assumption
  · rintro v ⟨hv1, hv2⟩
    have hvU : v ∈ U := hKU (hcl.ge ⟨by
      rcases hv1 with e | e <;> rw [mem_preimage, e] <;>
        [exact left_mem_Icc.2 hab.le; exact right_mem_Icc.2 hab.le], by
      rcases hv2 with e | e <;> rw [mem_preimage, e] <;>
        [exact left_mem_Icc.2 zero_le_one; exact right_mem_Icc.2 zero_le_one]⟩)
    have hvL : v.re ∈ L := by rcases hv1 with e | e <;> rw [e] <;> assumption
    -- the sides of the square at the corner
    set α : ℝ := if v.re = a then 1 else -1 with hα
    set β : ℝ := if v.im = 0 then 1 else -1 with hβ
    have hα2 : α * α = 1 := by rw [hα]; split_ifs <;> norm_num
    have hβ2 : β * β = 1 := by rw [hβ]; split_ifs <;> norm_num
    set N : Set ℂ := U ∩ (Complex.re ⁻¹' ((↑(L.erase v.re) : Set ℝ)ᶜ ∩
        Ioo (v.re - (b - a)) (v.re + (b - a))) ∩
      Complex.im ⁻¹' Ioo (v.im - 1) (v.im + 1))
    refine ⟨N, fun u => α * (u.re - v.re), fun u => β * (u.im - v.im),
      P.isDisc.isOpen.inter ((((L.erase v.re).finite_toSet.isClosed.isOpen_compl.inter
        isOpen_Ioo).preimage Complex.continuous_re).inter
        (isOpen_Ioo.preimage Complex.continuous_im)),
      ⟨hvU, ⟨by simp, by linarith, by linarith⟩, by linarith, by linarith⟩, inter_subset_left,
      by fun_prop, by fun_prop, fun u hu => ?_, fun j => ?_, fun u hu => ?_⟩
    · rw [P.mem_lower u hu.1, P.mem_upper u hu.1, mul_eq_zero, mul_eq_zero, sub_eq_zero,
        sub_eq_zero]
      simp only [left_ne_zero_of_mul_eq_one hα2, left_ne_zero_of_mul_eq_one hβ2, false_or]
      refine ⟨⟨fun e => by_contra fun hne =>
          hu.2.1.1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, e⟩)), fun e => e ▸ hvL⟩, ?_⟩
      obtain ⟨h1, h2⟩ := hu.2.2
      rcases hv2 with e | e <;> change v.im = _ at e <;> rw [e] at h1 h2 ⊢ <;>
        constructor <;> intro h'
      · exact h'.resolve_right fun h'' => by linarith
      · exact Or.inl h'
      · exact h'.resolve_left fun h'' => by linarith
      · exact Or.inr h'
    · refine BP.frequently_signs (La := fun u => α * u.re) (Qa := fun _ => 0)
        (Lb := fun u => β * u.im) (Qb := fun _ => 0) (fun u t => by simp; ring)
        (fun u t => by simp; ring) (fun x y => ⟨⟨α * x, β * y⟩, ?_, ?_⟩) j
      · rw [← mul_assoc, hα2, one_mul]
      · rw [← mul_assoc, hβ2, one_mul]
    · obtain ⟨⟨-, h1, h2⟩, h3, h4⟩ := hu.2
      simp only [hα, hβ, mem_reProdIm, mem_Ioo]
      rcases hv1 with e | e <;> rcases hv2 with e' | e' <;> change v.re = _ at e <;>
        change v.im = _ at e' <;>
        rw [e] at h1 h2 ⊢ <;> rw [e'] at h3 h4 ⊢ <;>
          simp only [hab.ne', if_false, if_true, one_ne_zero] <;>
        refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ <;>
        first | linarith [h.1.1, h.1.2, h.2.1, h.2.2] | linarith [h.1, h.2]

omit [RiemannSurface S] [CompactSpace S] in
/-- A point of the rectangle off the lower circles lies in one of its squares. -/
theorem exists_cell {z : ℂ} (hz : z ∈ Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)
    (hoff : φ z ∉ circleSet low) :
    ∃ a ∈ L, ∃ b ∈ L, x₀ ≤ a ∧ b ≤ x₁ ∧ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1 ∧ ∀ c ∈ L, c ∉ Ioo a b := by
  obtain ⟨a, ha, b, hb, h1, h2, h3, h4⟩ := exists_gap P.left P.right hz.1
    fun h => hoff ((P.mem_lower z (P.open_subset hz)).2 h)
  exact ⟨a, ha, b, hb, h1, h2, ⟨h3, hz.2⟩, h4⟩

omit [RiemannSurface S] [CompactSpace S] in
/-- **The Euler measure of the rectangle is zero**: it consists of squares. -/
theorem eulerMeasure_eq
    (hcell : ∀ a ∈ L, ∀ b ∈ L, a < b → x₀ ≤ a → b ≤ x₁ → (∀ c ∈ L, c ∉ Ioo a b) →
      (∀ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1,
        connectedComponentIn (univ \ (circleSet low ∪ circleSet upp)) (φ z) =
          φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)) ∧
        IsPolygonRegion univ (circleSet low) (circleSet upp) 4
          (φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)))
    (hcount : ∀ G, IsPolygonRegion univ (circleSet low) (circleSet upp) 4 G →
      cornerCount (range ∘ low) (range ∘ upp) G = 4) :
    eulerMeasure (range ∘ low) (range ∘ upp)
      ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun G => ?_
  classical
  rw [finsum_eq_if]
  split_ifs with hG
  swap
  · rfl
  obtain ⟨y, hy, rfl⟩ := hG
  set G := connectedComponentIn (offCurves (range ∘ low) (range ∘ upp)) y
  have hne : G.Nonempty := ⟨y, mem_connectedComponentIn hy⟩
  rw [regionValue, dif_pos hne]
  by_cases hm : hne.some ∈ (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1))
  swap
  · simp [indicator_of_notMem hm]
  obtain ⟨z, hz, hzx⟩ := hm
  have hoff := connectedComponentIn_subset _ _ hne.some_mem
  rw [← hzx] at hoff
  obtain ⟨a, ha, b, hb, h1, h2, hzc, hgap⟩ := P.exists_cell hz fun h => hoff (Or.inl h)
  obtain ⟨hcomp, hpol⟩ := hcell _ ha _ hb (hzc.1.1.trans hzc.1.2) h1 h2 hgap
  have hG : G = φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1) := by
    rw [← hcomp z hzc, hzx]
    refine (connectedComponentIn_eq hne.some_mem).trans ?_
    rw [show offCurves (range ∘ low) (range ∘ upp) =
      univ \ (circleSet low ∪ circleSet upp) from compl_eq_univ_sdiff _]
  have h1 : cornerCount (range ∘ low) (range ∘ upp) G = 4 := by
    rw [hG]; exact hcount _ hpol
  have h2 : AlgebraicTopology.eulerCharacteristic ↥G = 1 := by
    rw [hG]; exact Cells.eulerCharacteristic_of_homeomorph_ball hpol.2.1
  rw [h1, h2]
  norm_num

omit [CompactSpace S] in
/-- **The quarters at a crossing of the rectangle**: the point measure, and the alternating sum,
which is one at two opposite corners, minus one at the other two and zero elsewhere. -/
theorem measures {l h : ℝ} (hl : l ∈ L) (hl' : l ∈ Icc x₀ x₁) (hh : h = 0 ∨ h = 1) :
    pointMeasureAt (range ∘ low) (range ∘ upp)
        ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) (φ ⟨l, h⟩) =
        (if l = x₀ ∨ l = x₁ then 1 / 4 else 1 / 2) ∧
      ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (φ ⟨l, h⟩) Ψ ∧
        (∀ x ∈ Ψ.source, (x ∈ circleSet low ↔ (Ψ x).im = 0) ∧
          (x ∈ circleSet upp ↔ (Ψ x).re = 0)) ∧
        CornerChart.alternatingSum ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1)
          (CornerChart.onUniv Ψ) =
          if l = x₀ then (if h = 0 then -1 else 1) else
            if l = x₁ then (if h = 0 then 1 else -1) else 0 := by
  classical
  have hU : (⟨l, h⟩ : ℂ) ∈ U := P.box_subset ⟨hl', by rcases hh with rfl | rfl <;> simp⟩
  set δ : ℝ := if l = x₀ ∨ l = x₁ then x₁ - x₀ else min (l - x₀) (x₁ - l) with hδ
  have hlt := P.lt
  have hδ0 : 0 < δ := by
    rw [hδ]
    split_ifs with hc
    · linarith
    · rw [not_or] at hc
      exact lt_min (sub_pos.2 (hl'.1.lt_of_ne (Ne.symm hc.1))) (sub_pos.2 (hl'.2.lt_of_ne hc.2))
  obtain ⟨Ψ, hΨ, hax, hq⟩ := P.exists_corner hl hh hU
    (N := Ioo (l - δ) (l + δ) ×ℂ Ioo (h - 1) (h + 1))
    ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      ⟨⟨show l - δ < l by linarith, show l < l + δ by linarith⟩,
        show h - 1 < h by linarith, show h < h + 1 by linarith⟩)
  choose z hzN hzU hzq hzoff hr hl₂ hu hd using hq
  set f : S → ℤ := (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1
  have hval : ∀ i, f (quadrantPoint (CornerChart.onUniv Ψ) i) =
      if (l = x₀ → i = 0 ∨ i = 1) ∧ (l = x₁ → i = 2 ∨ i = 3) ∧ (h = 0 → i = 1 ∨ i = 2) ∧
        (h = 1 → i = 0 ∨ i = 3) then 1 else 0 := by
    intro i
    rw [← hzq]
    simp only [f, indicator_apply, P.mem_image_iff (hzU i), Pi.one_apply]
    refine if_congr ⟨fun hm => ⟨fun e => (hr i).1 (e ▸ hm.1.1), fun e => (hl₂ i).1 (e ▸ hm.1.2),
      fun e => (hu i).1 (e ▸ hm.2.1), fun e => (hd i).1 (e ▸ hm.2.2)⟩, fun hm => ?_⟩ rfl rfl
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hzN i
    obtain ⟨m1, m2, m3, m4⟩ := hm
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · by_cases e : l = x₀
      · rw [← e]; exact (hr i).2 (m1 e)
      · by_cases e' : l = x₁
        · have : δ = x₁ - x₀ := by rw [hδ, if_pos (Or.inr e')]
          rw [this, e'] at h1
          linarith
        · have : δ ≤ l - x₀ := by rw [hδ, if_neg (not_or.2 ⟨e, e'⟩)]; exact min_le_left _ _
          linarith
    · by_cases e : l = x₁
      · rw [← e]; exact (hl₂ i).2 (m2 e)
      · by_cases e' : l = x₀
        · have : δ = x₁ - x₀ := by rw [hδ, if_pos (Or.inl e')]
          rw [this, e'] at h2
          linarith
        · have : δ ≤ x₁ - l := by rw [hδ, if_neg (not_or.2 ⟨e', e⟩)]; exact min_le_right _ _
          linarith
    · rcases hh with e | e
      · rw [← e]; exact (hu i).2 (m3 e)
      · linarith
    · rcases hh with e | e
      · linarith
      · rw [← e]; exact (hd i).2 (m4 e)
  refine ⟨?_, Ψ, hΨ, hax, ?_⟩
  · rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ low) (b := range ∘ upp)
      P.indicator_eq_of_mem
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
    have h4 : ∀ g : ZMod 4 → ℚ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    rw [h4]
    change ((f _ : ℚ) + (f _ : ℚ) + (f _ : ℚ) + (f _ : ℚ)) / 4 = _
    rw [hval 0, hval 1, hval 2, hval 3]
    rcases hh with rfl | rfl <;> by_cases e : l = x₀ <;> by_cases e' : l = x₁ <;>
      simp (decide := true) [e, e', hlt.ne, hlt.ne'] <;> norm_num
  · simp only [CornerChart.alternatingSum, hval]
    rcases hh with rfl | rfl <;> by_cases e : l = x₀ <;> by_cases e' : l = x₁ <;>
      simp (decide := true) [e, e', hlt.ne, hlt.ne']

omit [RiemannSurface S] [CompactSpace S] in
/-- A crossing in the closed rectangle lies at a level on one of the two horizontals. -/
theorem exists_of_mem_closed {p : S} (hp : p ∈ φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1))
    (hpc : p ∈ circleSet low ∩ circleSet upp) :
    ∃ l ∈ L, l ∈ Icc x₀ x₁ ∧ ∃ h : ℝ, (h = 0 ∨ h = 1) ∧ φ ⟨l, h⟩ = p := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact ⟨z.re, (P.mem_lower z (P.box_subset hz)).1 hpc.1, hz.1, z.im,
    (P.mem_upper z (P.box_subset hz)).1 hpc.2, rfl⟩

omit [CompactSpace S] in
/-- Off the closed rectangle its point measures and alternating sums vanish. -/
theorem measures_off (ha : CurveFamily.IsCurveFamily low) (hb : CurveFamily.IsCurveFamily upp)
    (hab : CurveFamily.Crosses low upp) {p : S} (hp : p ∈ circleSet low ∩ circleSet upp)
    (hpK : p ∉ (φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1))) :
    pointMeasureAt (range ∘ low) (range ∘ upp)
        ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) p = 0 ∧
      ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 p Ψ ∧
        (∀ x ∈ Ψ.source, (x ∈ circleSet low ↔ (Ψ x).im = 0) ∧
          (x ∈ circleSet upp ↔ (Ψ x).re = 0)) ∧
        CornerChart.alternatingSum ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1)
          (CornerChart.onUniv Ψ) = 0 := by
  obtain ⟨⟨i, u, rfl⟩, ⟨j, v, hv⟩⟩ := (by simpa [circleSet] using hp :
    (∃ i u, low i u = p) ∧ ∃ j v, upp j v = p)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨θ', rfl⟩ := Circle.exp_surjective v
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hsub, -, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hv.symm
      (P.isCompact_image.isClosed.isOpen_compl.mem_nhds hpK)
  have h0 : ∀ j, (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator (1 : S → ℤ)
      (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 :=
    fun j => indicator_of_notMem (fun h => hsub (by
      rw [quadrantPoint, CornerChart.onUniv_symm_apply]
      exact Ψ.map_target (hΨ.target_eq ▸ sector_subset_ball j (CornerChart.middle_mem_sector j)))
      (image_mono openBox_subset h)) _
  refine ⟨?_, Ψ, hΨ, hax, by simp [CornerChart.alternatingSum, h0]⟩
  rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ low) (b := range ∘ upp) P.indicator_eq_of_mem
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
  simp [h0]

omit [CompactSpace S] P in
/-- A crossing of the two families is a common point. -/
theorem isCrossing_iff (ha : CurveFamily.IsCurveFamily low) (hb : CurveFamily.IsCurveFamily upp)
    (hab : CurveFamily.Crosses low upp) {p : S} :
    IsCrossing (range ∘ low) (range ∘ upp) p ↔ p ∈ circleSet low ∩ circleSet upp := by
  constructor
  · rintro ⟨c, -, h0, hax⟩
    have h := hax 0 (mem_ball_self one_pos)
    rw [h0] at h
    exact ⟨h.1.2 Complex.zero_im, h.2.2 Complex.zero_re⟩
  · intro hp
    obtain ⟨⟨i, u, rfl⟩, ⟨j, v, hv⟩⟩ := (by simpa [circleSet] using hp :
      (∃ i u, low i u = p) ∧ ∃ j v, upp j v = p)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective v
    obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ :=
      exists_straightening_crossing (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff
        hv.symm univ_mem
    exact ⟨_, CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax⟩

omit [RiemannSurface S] [CompactSpace S] in
/-- The regions of the rectangle are squares. -/
theorem exists_isPolygonRegion
    (hcell : ∀ a ∈ L, ∀ b ∈ L, a < b → x₀ ≤ a → b ≤ x₁ → (∀ c ∈ L, c ∉ Ioo a b) →
      (∀ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1,
        connectedComponentIn (univ \ (circleSet low ∪ circleSet upp)) (φ z) =
          φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)) ∧
        IsPolygonRegion univ (circleSet low) (circleSet upp) 4
          (φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)))
    {q : S} (hq : q ∈ offCurves (range ∘ low) (range ∘ upp))
    (h : ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1 q : ℤ) ≠ 0) :
    ∃ n ≤ 4, IsPolygonRegion univ (circleSet low) (circleSet upp) n
      (connectedComponentIn (offCurves (range ∘ low) (range ∘ upp)) q) := by
  obtain ⟨z, hz, rfl⟩ := mem_of_indicator_ne_zero h
  obtain ⟨a, ha, b, hb, h1, h2, hzc, hgap⟩ := P.exists_cell hz fun h => hq (Or.inl h)
  obtain ⟨hcomp, hpol⟩ := hcell _ ha _ hb (hzc.1.1.trans hzc.1.2) h1 h2 hgap
  refine ⟨4, le_rfl, ?_⟩
  rw [show offCurves (range ∘ low) (range ∘ upp) =
    univ \ (circleSet low ∪ circleSet upp) from compl_eq_univ_sdiff _, hcomp z hzc]
  exact hpol

omit [CompactSpace S] in
/-- **A corner below the rectangle**: a non-zero function below its indicator has one at the top
left of the first square on which it is not zero. -/
theorem exists_corner_of_le
    (hcell : ∀ a ∈ L, ∀ b ∈ L, a < b → x₀ ≤ a → b ≤ x₁ → (∀ c ∈ L, c ∉ Ioo a b) →
      (∀ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1,
        connectedComponentIn (univ \ (circleSet low ∪ circleSet upp)) (φ z) =
          φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)) ∧
        IsPolygonRegion univ (circleSet low) (circleSet upp) 4
          (φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)))
    {g : S → ℤ}
    (hrc : ∀ q ∈ offCurves (range ∘ low) (range ∘ upp),
      ∀ q' ∈ connectedComponentIn (offCurves (range ∘ low) (range ∘ upp)) q, g q' = g q)
    (hle : ∀ q ∈ offCurves (range ∘ low) (range ∘ upp),
      0 ≤ g q ∧ g q ≤ (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1 q)
    (hne : ∃ q ∈ offCurves (range ∘ low) (range ∘ upp), g q ≠ 0) :
    ∃ p c, IsCrossingChart univ (curveUnion (range ∘ low)) (curveUnion (range ∘ upp)) p c ∧
      CornerChart.alternatingSum g c ≠ 0 := by
  classical
  have hzero : ∀ q ∉ circleSet low ∪ circleSet upp,
      q ∉ (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)) → g q = 0 := fun q hq hqR => by
    have := hle q hq
    rw [indicator_of_notMem hqR] at this
    omega
  set A : Finset ℝ := L.filter fun a => x₀ ≤ a ∧ ∃ b ∈ L, ∃ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1,
    b ≤ x₁ ∧ (∀ c ∈ L, c ∉ Ioo a b) ∧ φ z ∉ circleSet low ∪ circleSet upp ∧ g (φ z) ≠ 0
  have hA : A.Nonempty := by
    obtain ⟨q, hq, hgq⟩ := hne
    obtain ⟨z, hz, rfl⟩ := not_not.1 fun h => hgq (hzero q hq h)
    obtain ⟨a, ha, b, hb, h1, h2, hzc, hgap⟩ := P.exists_cell hz fun h => hq (Or.inl h)
    exact ⟨a, Finset.mem_filter.2 ⟨ha, h1, b, hb, z, hzc, h2, hgap, hq, hgq⟩⟩
  obtain ⟨haL, ha₀, b, hbL, z₀, hz₀, hb₁, hgap, hz₀off, hgz₀⟩ :=
    Finset.mem_filter.1 (A.min'_mem hA)
  set a := A.min' hA
  have hab : a < b := hz₀.1.1.trans hz₀.1.2
  obtain ⟨Ψ, hΨ, hax, hq⟩ := P.exists_corner haL (Or.inr rfl)
    (P.box_subset ⟨⟨ha₀, hab.le.trans hb₁⟩, zero_le_one, le_rfl⟩)
    (N := Iio b ×ℂ Ioi 0) ((isOpen_Iio.reProdIm isOpen_Ioi).mem_nhds
      ⟨hab, show (0 : ℝ) < 1 from one_pos⟩)
  refine ⟨_, _, CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax,
    ?_⟩
  choose z hzb hzU hzq hzoff hr hl₂ hu hd using hq
  have hout : ∀ i, ¬(i = 0 ∨ i = 3) → g (quadrantPoint (CornerChart.onUniv Ψ) i) = 0 :=
    fun i hi => by
      rw [← hzq]
      exact hzero _ (hzoff i) fun h => hi ((hd i).1 ((P.mem_image_iff (hzU i)).1 h).2.2)
  have h3 : g (quadrantPoint (CornerChart.onUniv Ψ) 3) = 0 := by
    rw [← hzq]
    by_contra h
    have ht := (P.mem_image_iff (hzU 3)).1 (not_not.1 fun ht => h (hzero _ (hzoff 3) ht))
    obtain ⟨a', ha', b', hb', h1, h2, hzc, hgap'⟩ :=
      P.exists_cell ht fun h => hzoff 3 (Or.inl h)
    have hle' : a ≤ a' := A.min'_le a'
      (Finset.mem_filter.2 ⟨ha', h1, b', hb', z 3, hzc, h2, hgap', hzoff 3, h⟩)
    exact absurd ((hr 3).1 (hle'.trans_lt hzc.1.1)) (by decide)
  have h0 : g (quadrantPoint (CornerChart.onUniv Ψ) 0) ≠ 0 := by
    rw [← hzq, hrc (φ z₀) hz₀off (φ (z 0)) ?_]
    · exact hgz₀
    · show φ (z 0) ∈ connectedComponentIn _ (φ z₀)
      rw [show offCurves (range ∘ low) (range ∘ upp) = univ \ (circleSet low ∪ circleSet upp) from
        compl_eq_univ_sdiff _, (hcell _ haL _ hbL hab ha₀ hb₁ hgap).1 z₀ hz₀]
      exact mem_image_of_mem φ ⟨⟨(hr 0).2 (Or.inl rfl), (hzb 0).1⟩, (hzb 0).2,
        (hd 0).2 (Or.inl rfl)⟩
  simp only [CornerChart.alternatingSum, h3, hout 1 (by decide), hout 2 (by decide)]
  simpa using h0

omit [CompactSpace S] in
/-- The closure of the rectangle off the circles is the closed rectangle. -/
theorem closure_value_one :
    closure {q ∈ offCurves (range ∘ low) (range ∘ upp) |
      ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1 q : ℤ) = 1} =
        (φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1)) := by
  obtain ⟨E, hEc, -, hop, hcl⟩ := exists_rectangle_disc P.lt (zero_lt_one (α := ℝ))
  have hφ := P.isDisc.contMDiffOn.continuousOn.mono P.box_subset
  have hmem : ∀ q, ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1 q : ℤ) = 1 →
      q ∈ (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)) :=
    fun q hq => mem_of_indicator_ne_zero (by rw [hq]; exact one_ne_zero)
  refine subset_antisymm (closure_minimal (fun q hq => image_mono openBox_subset (hmem q hq.2))
    P.isCompact_image.isClosed) ?_
  set T := (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1) ∩ Complex.re ⁻¹' (L : Set ℝ)ᶜ
  have hclosed : IsClosed (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1) := isClosed_Icc.reProdIm isClosed_Icc
  have hdense : Dense (Complex.re ⁻¹' (L : Set ℝ)ᶜ) :=
    (L.finite_toSet.countable.dense_compl ℝ).preimage Complex.isOpenMap_re
  have hKT : Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1 ⊆ closure T := by
    rw [← hcl, ← closure_ball (0 : ℂ) one_ne_zero]
    refine (hEc.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure.trans ?_
    rw [hop]
    exact closure_minimal (hdense.open_subset_closure_inter (isOpen_Ioo.reProdIm isOpen_Ioo))
      isClosed_closure
  refine (image_mono hKT).trans ((hφ.mono (closure_minimal (inter_subset_left.trans openBox_subset)
    hclosed)).image_closure.trans (closure_mono ?_))
  rintro _ ⟨z, ⟨hz, hzL⟩, rfl⟩
  refine ⟨fun h => ?_, by rw [indicator_of_mem (mem_image_of_mem φ hz), Pi.one_apply]⟩
  have hzU := P.open_subset hz
  change φ z ∈ circleSet low ∪ circleSet upp at h
  rw [mem_union, P.mem_lower z hzU, P.mem_upper z hzU] at h
  rcases h with h | h | h
  exacts [hzL h, hz.2.1.ne' h, hz.2.2.ne h]

/-- **The square of the rectangle.**  Two generators that differ at the corners, the first with the
bottom right and the top left one, have a class of index one whose domain is the rectangle, an
embedded square. -/
theorem exists_class [ConnectedSpace S] (ha : CurveFamily.IsCurveFamily low)
    (hb : CurveFamily.IsCurveFamily upp) (hab : CurveFamily.Crosses low upp)
    (he : eulerMeasure (range ∘ low) (range ∘ upp)
      ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) = 0)
    {x y : SymmetricProductSpace S d} (hxT : x ∈ torus (range ∘ low) ∩ torus (range ∘ upp))
    (hyT : y ∈ torus (range ∘ low) ∩ torus (range ∘ upp)) {R : Multiset S}
    (hx : points x = φ x₁ ::ₘ φ (x₀ + I) ::ₘ R) (hy : points y = φ x₀ ::ₘ φ (x₁ + I) ::ₘ R) :
    (∃ ψ : WhitneyClass (torus (range ∘ low)) (torus (range ∘ upp)) x y,
      IsDomain (range ∘ low) (range ∘ upp) ψ
        ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) ∧
        eulerMeasure (range ∘ low) (range ∘ upp) ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) +
            pointMeasure (range ∘ low) (range ∘ upp)
              ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) x +
            pointMeasure (range ∘ low) (range ∘ upp)
              ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) y = 1) ∧
      IsPolygonDomain (range ∘ low) (range ∘ upp) 2 x y
        ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) := by
  classical
  set f : S → ℤ := (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1
  have hlt := P.lt
  have hc0 : ∀ l : ℝ, (⟨l, 0⟩ : ℂ) = l := fun l => Complex.ext (by simp) (by simp)
  have hc1 : ∀ l : ℝ, (⟨l, 1⟩ : ℂ) = l + I := fun l => Complex.ext (by simp) (by simp)
  have hbox : ∀ {l h : ℝ}, l ∈ Icc x₀ x₁ → h = 0 ∨ h = 1 →
      (⟨l, h⟩ : ℂ) ∈ Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1 := fun hl hh =>
    ⟨hl, by rcases hh with rfl | rfl <;> simp⟩
  have hcr : ∀ {l h : ℝ}, l ∈ L → l ∈ Icc x₀ x₁ → h = 0 ∨ h = 1 →
      φ ⟨l, h⟩ ∈ circleSet low ∩ circleSet upp := fun hl hl' hh =>
    ⟨(P.mem_lower _ (P.box_subset (hbox hl' hh))).2 hl,
      (P.mem_upper _ (P.box_subset (hbox hl' hh))).2 hh⟩
  have hinj : ∀ {l h l' h' : ℝ}, l ∈ Icc x₀ x₁ → h = 0 ∨ h = 1 → l' ∈ Icc x₀ x₁ →
      h' = 0 ∨ h' = 1 → φ ⟨l, h⟩ = φ ⟨l', h'⟩ → l = l' ∧ h = h' := fun hl hh hl' hh' e =>
    Complex.ext_iff.1 (P.isDisc.injOn (P.box_subset (hbox hl hh)) (P.box_subset (hbox hl' hh')) e)
  -- the further points miss the closed rectangle
  have hR : ∀ r ∈ R, r ∈ circleSet low ∩ circleSet upp ∧
      r ∉ (φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1)) := by
    intro r hr
    obtain ⟨i, hi⟩ := BP.mem_iUnion_of_mem_points hxT.1
      (by rw [hx]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
    obtain ⟨j, hj⟩ := BP.mem_iUnion_of_mem_points hxT.2
      (by rw [hx]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
    have hrc : r ∈ circleSet low ∩ circleSet upp :=
      ⟨mem_iUnion.2 ⟨i, hi⟩, mem_iUnion.2 ⟨j, hj⟩⟩
    refine ⟨hrc, fun hm => ?_⟩
    obtain ⟨l, -, hl, h, hh, rfl⟩ := P.exists_of_mem_closed hm hrc
    obtain ⟨t, ht, htx⟩ := hxT.2
    have key : ∀ {v m}, v ∈ points x → v ∈ range (upp m) → v = t m := fun {v m} hv hvm => by
      obtain ⟨a, rfl⟩ := mem_points_mk.1 (htx ▸ hv)
      rw [show a = m from by_contra fun hne =>
        disjoint_left.1 (hb.disjoint hne) (ht a) hvm]
    have hone : ∀ m, (points x).count (t m) ≤ 1 := fun m => by
      rw [← htx, DomainBoundary.count_points_mk]
      refine Finset.card_le_one.2 fun a ha' b hb' => ?_
      have : ∀ {a}, t a = t m → a = m := fun {a} e => by_contra fun hne =>
        disjoint_left.1 (hb.disjoint hne) (ht a) (e ▸ ht m)
      rw [this (Finset.mem_filter.1 ha').2, this (Finset.mem_filter.1 hb').2]
    have hrmem : φ ⟨l, h⟩ ∈ points x := by
      rw [hx]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)
    rcases hh with rfl | rfl
    · have e : φ ⟨l, 0⟩ = φ x₁ :=
        (key (m := k) hrmem (hc0 l ▸ P.bottom l hl)).trans (key (m := k)
          (by rw [hx]; exact Multiset.mem_cons_self _ _)
          (P.bottom x₁ (right_mem_Icc.2 hlt.le))).symm
      have h1 := hone k
      rw [← key hrmem (hc0 l ▸ P.bottom l hl), e, hx, Multiset.count_cons_self] at h1
      rw [e] at hr
      have := Multiset.count_pos.2 (Multiset.mem_cons_of_mem (b := φ (x₀ + I)) hr)
      omega
    · have e : φ ⟨l, 1⟩ = φ (x₀ + I) :=
        (key (m := s) hrmem (hc1 l ▸ P.top l hl)).trans (key (m := s)
          (by rw [hx]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          (P.top x₀ (left_mem_Icc.2 hlt.le))).symm
      have h1 := hone s
      rw [← key hrmem (hc1 l ▸ P.top l hl), e, hx] at h1
      rw [e] at hr
      have := Multiset.count_pos.2 hr
      have h2 : (φ (x₀ + I) ::ₘ R).count (φ (x₀ + I)) ≤
          (φ x₁ ::ₘ φ (x₀ + I) ::ₘ R).count (φ (x₀ + I)) := Multiset.count_le_count_cons _ _ _
      rw [Multiset.count_cons_self] at h2
      omega
  -- the counts at the crossings of the rectangle
  have hcount : ∀ l h : ℝ, l ∈ Icc x₀ x₁ → h = 0 ∨ h = 1 →
      ((points x).count (φ ⟨l, h⟩) : ℤ) - (points y).count (φ ⟨l, h⟩) =
        if l = x₀ then (if h = 0 then -1 else 1) else
          if l = x₁ then (if h = 0 then 1 else -1) else 0 := by
    intro l h hl hh
    have hl0 : x₀ ∈ Icc x₀ x₁ := left_mem_Icc.2 hlt.le
    have hl1 : x₁ ∈ Icc x₀ x₁ := right_mem_Icc.2 hlt.le
    have e : ∀ {l' h'}, l' ∈ Icc x₀ x₁ → (h' = 0 ∨ h' = 1) →
        (φ ⟨l, h⟩ = φ ⟨l', h'⟩ ↔ l = l' ∧ h = h') := fun {l' h'} hl' hh' =>
      ⟨hinj hl hh hl' hh', fun ⟨a, b⟩ => by rw [a, b]⟩
    have hR0 : R.count (φ ⟨l, h⟩) = 0 :=
      Multiset.count_eq_zero_of_notMem fun hm => (hR _ hm).2 (mem_image_of_mem φ (hbox hl hh))
    rw [hx, hy, ← hc1, ← hc1, ← hc0, ← hc0]
    simp only [Multiset.count_cons, hR0, e hl0 (Or.inl rfl), e hl1 (Or.inl rfl),
      e hl0 (Or.inr rfl), e hl1 (Or.inr rfl)]
    rcases hh with rfl | rfl <;> by_cases a : l = x₀ <;> by_cases b : l = x₁ <;>
      simp [a, b, hlt.ne, hlt.ne']
  have hcount0 : ∀ p ∉ (φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1)),
      (points x).count p = R.count p ∧ (points y).count p = R.count p := by
    intro p hp
    have : ∀ {l h}, l ∈ Icc x₀ x₁ → (h = 0 ∨ h = 1) → p ≠ φ ⟨l, h⟩ := fun hl hh e =>
      hp (e ▸ mem_image_of_mem φ (hbox hl hh))
    constructor <;> [rw [hx]; rw [hy]] <;>
      rw [Multiset.count_cons_of_ne, Multiset.count_cons_of_ne] <;>
      first
        | exact hc0 x₀ ▸ this (left_mem_Icc.2 hlt.le) (Or.inl rfl)
        | exact hc0 x₁ ▸ this (right_mem_Icc.2 hlt.le) (Or.inl rfl)
        | exact hc1 x₀ ▸ this (left_mem_Icc.2 hlt.le) (Or.inr rfl)
        | exact hc1 x₁ ▸ this (right_mem_Icc.2 hlt.le) (Or.inr rfl)
  have hcorners : DomainBoundary.HasCorners (circleSet low) (circleSet upp) f x y := by
    intro p hp
    by_cases hpK : p ∈ φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1)
    · obtain ⟨l, hlL, hl, h, hh, rfl⟩ := P.exists_of_mem_closed hpK hp
      obtain ⟨-, Ψ, hΨ, hax, halt⟩ := P.measures hlL hl hh
      exact ⟨Ψ, hΨ, hax, by rw [halt, hcount l h hl hh]⟩
    · obtain ⟨-, Ψ, hΨ, hax, halt⟩ := P.measures_off ha hb hab hp hpK
      obtain ⟨a, b⟩ := hcount0 p hpK
      exact ⟨Ψ, hΨ, hax, by rw [halt, a, b, sub_self]⟩
  have hd : 2 ≤ d := by
    have h1 := k.isLt
    have h2 := s.isLt
    have h3 : (k : ℕ) ≠ s := fun e => P.ne (Fin.ext e)
    omega
  obtain ⟨ψ, hψ⟩ := exists_isDomain_of_hasCorners ha hb hab hd
    (fun z hz => P.indicator_eq_of_mem z hz) hcorners hxT hyT
  have hm4 : ∀ {l h : ℝ}, (l = x₀ ∨ l = x₁) → (h = 0 ∨ h = 1) →
      pointMeasureAt (range ∘ low) (range ∘ upp) f (φ ⟨l, h⟩) = 1 / 4 := by
    intro l h hl hh
    have hlL : l ∈ L ∧ l ∈ Icc x₀ x₁ := by
      rcases hl with rfl | rfl
      exacts [⟨P.left, left_mem_Icc.2 hlt.le⟩, ⟨P.right, right_mem_Icc.2 hlt.le⟩]
    rw [(P.measures hlL.1 hlL.2 hh).1, if_pos hl]
  refine ⟨⟨ψ, hψ, ?_⟩, ⟨ψ, hψ⟩, fun r _ => ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have hsum : (R.map (pointMeasureAt (range ∘ low) (range ∘ upp) f)).sum = 0 := by
      rw [Multiset.map_congr rfl fun r hr => (P.measures_off ha hb hab (hR r hr).1 (hR r hr).2).1]
      simp
    rw [he, pointMeasure, pointMeasure, hx, hy, ← hc1, ← hc1, ← hc0, ← hc0]
    simp only [Multiset.map_cons, Multiset.sum_cons, f] at hsum hm4 ⊢
    rw [hsum, hm4 (Or.inl rfl) (Or.inl rfl), hm4 (Or.inr rfl) (Or.inl rfl),
      hm4 (Or.inl rfl) (Or.inr rfl), hm4 (Or.inr rfl) (Or.inr rfl)]
    norm_num
  · by_cases hm : r ∈ (φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1))
    · exact Or.inr (indicator_of_mem hm _)
    · exact Or.inl (indicator_of_notMem hm _)
  · obtain ⟨E, hEc, hEi, -, hcl⟩ := exists_rectangle_disc hlt (zero_lt_one (α := ℝ))
    rw [P.closure_value_one, ← hcl, ← image_comp]
    have hmaps : MapsTo E (closedBall 0 1) U := fun v hv =>
      P.box_subset (hcl ▸ mem_image_of_mem E hv)
    exact BP.nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) 1)
      (P.isDisc.contMDiffOn.continuousOn.comp hEc hmaps) (P.isDisc.injOn.comp hEi hmaps) subset_rfl
  · have hset : {r | IsCrossing (range ∘ low) (range ∘ upp) r ∧
        pointMeasureAt (range ∘ low) (range ∘ upp) f r = 1 / 4} =
          φ '' (({x₀, x₁} : Set ℝ) ×ℂ ({0, 1} : Set ℝ)) := by
      ext r
      rw [mem_ofPred_eq, isCrossing_iff ha hb hab]
      constructor
      · rintro ⟨hr, hm⟩
        by_cases hrK : r ∈ (φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1))
        · obtain ⟨l, hlL, hl, h, hh, rfl⟩ := P.exists_of_mem_closed hrK hr
          refine ⟨⟨l, h⟩, ⟨?_, hh⟩, rfl⟩
          by_contra hne
          rw [(P.measures hlL hl hh).1, if_neg (show ¬(l = x₀ ∨ l = x₁) from hne)] at hm
          norm_num at hm
        · rw [(P.measures_off ha hb hab hr hrK).1] at hm
          norm_num at hm
      · rintro ⟨⟨l, h⟩, ⟨hl, hh⟩, rfl⟩
        refine ⟨hcr ?_ ?_ hh, hm4 hl hh⟩ <;> rcases hl with rfl | rfl
        exacts [P.left, P.right, left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
    rw [hset, InjOn.encard_image]
    · have : ({x₀, x₁} : Set ℝ) ×ℂ ({0, 1} : Set ℝ) =
          {(⟨x₀, 0⟩ : ℂ), ⟨x₀, 1⟩, ⟨x₁, 0⟩, ⟨x₁, 1⟩} := by
        ext z
        simp [mem_reProdIm, Complex.ext_iff]
        tauto
      rw [this, encard_insert_of_notMem, encard_insert_of_notMem, encard_pair] <;>
        simp [Complex.ext_iff, hlt.ne]
      rfl
    · refine P.isDisc.injOn.mono fun z hz => P.box_subset ⟨?_, ?_⟩
      · rcases hz.1 with e | e <;> rw [mem_preimage, e] <;>
          [exact left_mem_Icc.2 hlt.le; exact right_mem_Icc.2 hlt.le]
      · rcases hz.2 with e | e <;> rw [mem_preimage, e] <;>
          [exact left_mem_Icc.2 zero_le_one; exact right_mem_Icc.2 zero_le_one]
  · rw [isCrossing_iff ha hb hab] at hr
    by_cases hrK : r ∈ (φ '' (Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1))
    · obtain ⟨l, hlL, hl, h, hh, rfl⟩ := P.exists_of_mem_closed hrK hr
      rw [(P.measures hlL hl hh).1]
      split_ifs <;> norm_num
    · rw [(P.measures_off ha hb hab hr hrK).1]
      norm_num
  · rw [P.closure_value_one]
    intro hm
    -- the four corners are the points in the closed rectangle, and they lie on its edge
    obtain ⟨l, hl, h, hh, rfl⟩ : ∃ l : ℝ, (l = x₀ ∨ l = x₁) ∧
        ∃ h : ℝ, (h = 0 ∨ h = 1) ∧ r = φ ⟨l, h⟩ := by
      rcases hr with hr | hr <;> [rw [hx] at hr; rw [hy] at hr] <;>
        rcases Multiset.mem_cons.1 hr with e | hr <;>
        [skip; rcases Multiset.mem_cons.1 hr with e | e;
          skip; rcases Multiset.mem_cons.1 hr with e | e]
      exacts [⟨x₁, Or.inr rfl, 0, Or.inl rfl, by rw [e, hc0]⟩,
        ⟨x₀, Or.inl rfl, 1, Or.inr rfl, by rw [e, hc1]⟩,
        absurd (interior_subset hm) (hR _ e).2,
        ⟨x₀, Or.inl rfl, 0, Or.inl rfl, by rw [e, hc0]⟩,
        ⟨x₁, Or.inr rfl, 1, Or.inr rfl, by rw [e, hc1]⟩,
        absurd (interior_subset hm) (hR _ e).2]
    have hlI : l ∈ Icc x₀ x₁ := by rcases hl with rfl | rfl <;> simp [hlt.le]
    have hvU := P.box_subset (hbox hlI hh)
    have hev := (P.isDisc.contMDiffOn.continuousOn.continuousAt
      (P.isDisc.isOpen.mem_nhds hvU)).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hm)
    set d : ℝ := if h = 0 then -1 else 1
    have hline : Tendsto (fun e : ℝ => (⟨l, h + d * e⟩ : ℂ)) (𝓝[>] 0) (𝓝 ⟨l, h⟩) :=
      ((Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk (continuous_const.add (continuous_const.mul
          continuous_id)))).tendsto'
        0 _ (by apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply])).mono_left
            nhdsWithin_le_nhds
    obtain ⟨e, ⟨hmem, heU⟩, he0⟩ := ((hline.eventually
      (inter_mem hev (P.isDisc.isOpen.mem_nhds hvU))).and self_mem_nhdsWithin).exists
    obtain ⟨p, hp, hpe⟩ := hmem
    obtain rfl := P.isDisc.injOn (P.box_subset hp) heU hpe
    have he : 0 < e := he0
    obtain ⟨h3, h4⟩ := hp.2
    rcases hh with rfl | rfl <;> simp [d] at h3 h4 <;> linarith

omit P

variable {D : PointedDiagram} {φ : ℂ → D.Surface} {k s : Fin D.d}

/-- The squares of a rectangle of a pointed diagram. -/
theorem isPolygonRegion_cell (P : IsStraightRectangle D.lower D.upper φ U L x₀ x₁ k s) :
    ∀ a ∈ L, ∀ b ∈ L, a < b → x₀ ≤ a → b ≤ x₁ → (∀ c ∈ L, c ∉ Ioo a b) →
      (∀ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1,
        connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ z) =
          φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)) ∧
        IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) 4
          (φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)) := by
  intro a ha b hb hab ha₀ hb₁ hgap
  obtain ⟨E, C, hEc, hEi, hop, hKU, hoff, hbd, hCf, hcard, hCK, hC, hcorner⟩ :=
    P.exists_cellDisc ha hb hab ha₀ hb₁ hgap
  have hS : IsOpen (Ioo a b ×ℂ Ioo (0 : ℝ) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
  exact ⟨fun z hz => BP.connectedComponentIn_plane P.isDisc hEc hop hS hKU hoff hbd hz,
    hcard ▸ BP.isPolygonRegion_plane P.isDisc hEc hop hS hKU hoff hbd hEi hCf hCK hC hcorner⟩

/-- **No flat domain below a straight rectangle of a pointed diagram.** -/
theorem hasNoFlatDomainsBelow (P : IsStraightRectangle D.lower D.upper φ U L x₀ x₁ k s) :
    Cells.HasNoFlatDomainsBelow D ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) :=
  Cells.hasNoFlatDomainsBelow_of_polygons
    (fun _ hq h => P.exists_isPolygonRegion P.isPolygonRegion_cell hq h)
    fun _ hrc hle hne => P.exists_corner_of_le P.isPolygonRegion_cell hrc hle hne

/-- **The square of a rectangle of a pointed diagram** has index one. -/
theorem exists_class_one (P : IsStraightRectangle D.lower D.upper φ U L x₀ x₁ k s)
    {x y : D.Generator} {R : Multiset D.Surface}
    (hx : points x.1 = φ x₁ ::ₘ φ (x₀ + I) ::ₘ R) (hy : points y.1 = φ x₀ ::ₘ φ (x₁ + I) ::ₘ R) :
    (∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ
        ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) ∧
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1
        ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) := by
  obtain ⟨⟨ψ, hψ, h⟩, hpoly⟩ := P.exists_class D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses (P.eulerMeasure_eq P.isPolygonRegion_cell
      fun G hG => (BP.cornerCount_of_isPolygonRegion hG).2) x.2 y.2 hx hy
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses ψ
  obtain rfl : μ = 1 := Int.cast_injective (α := ℚ)
    ((D.maslovIndex_eq_measures x y (μ := μ) hμ hψ).trans (h.trans Int.cast_one.symm))
  exact ⟨⟨ψ, hψ, hμ⟩, hpoly⟩

end IsStraightRectangle

end FurtherProofs.DInvariant.FarFloer.Signs

end

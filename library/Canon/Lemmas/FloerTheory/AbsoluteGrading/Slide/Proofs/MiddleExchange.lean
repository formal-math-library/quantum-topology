/-
The exchange of the circles at the middle of a slide, outside the pants.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.Exchange
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.LensCircle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.BandSwap
import Canon.Lemmas.RiemannSurface.Trap

/-!
# The exchange about the middle of a slide

A circle just inside the lens of the old and the slid circle and its image under the inversion
just outside the two replace the old and the kept circle in the system before a slide.  Their
sides away from the pants lie in one connected set, the part outside the core, so a diffeomorphism
exchanges them and, by the orientations, it is the inversion near both.

## Main results

* `FloerTheory.AbsoluteGrading.isAnnularBand_of_isBand`: bands as annular bands.
* `FloerTheory.AbsoluteGrading.LensCircle.isPreconnected_offCores`: the system cuts once.
* `FloerTheory.AbsoluteGrading.LensCircle.exists_middleExchange`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsBand IsDiagramFamily)

noncomputable section

namespace FloerTheory.AbsoluteGrading

open Canon (coreSide)

/-- The heights between minus one and one as a line. -/
def stripHeight (u : ℝ) : ℝ :=
  2 / π * Real.arctan u

/-- They are inside the strip, with the sign of the parameter. -/
theorem stripHeight_spec (u : ℝ) :
    |stripHeight u| < 1 ∧ (0 < u → 0 < stripHeight u) ∧ (u < 0 → stripHeight u < 0) := by
  have hπ := Real.pi_pos
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [stripHeight, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π), div_mul_eq_mul_div,
      div_lt_one hπ]
    linarith [abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩]
  · exact mul_pos (by positivity) (Real.arctan_pos.2 h)
  · exact mul_neg_of_pos_of_neg (by positivity) (Real.arctan_lt_zero.2 h)

/-- The tangent undoes it. -/
theorem stripHeight_tan {y : ℝ} (hy : |y| < 1) : stripHeight (Real.tan (π / 2 * y)) = y := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  rw [stripHeight, Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- **Band coordinates give annular bands.** -/
theorem isAnnularBand_of_isBand {G : ℝ × ℝ → S} (hG : IsBand G) :
    Canon.IsAnnularBand 𝓘(ℝ, ℂ) fun q : ℝ × ℝ => G (2 * π * q.1, stripHeight q.2) := by
  set F : ℝ × ℝ → ℝ × ℝ := fun q => (2 * π * q.1, stripHeight q.2)
  have hπ := Real.pi_pos
  have hF : ContDiff ℝ ∞ F := (contDiff_const.mul contDiff_fst).prodMk
    (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  refine ⟨hG.contMDiff.comp hF.contMDiff, fun x s => ?_, fun p q h => ?_, fun q => ?_⟩
  · show G (2 * π * (x + 1), stripHeight s) = G (2 * π * x, stripHeight s)
    rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring]
    exact hG.periodic _ _
  · obtain ⟨h1, k, hk⟩ := hG.injective (F p) (F q) (stripHeight_spec _).1 (stripHeight_spec _).1 h
    refine ⟨Real.arctan_injective (mul_left_cancel₀ (by positivity : (2 / π : ℝ) ≠ 0) h1), -k, ?_⟩
    simp only [F] at hk
    push_cast
    exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linarith)
  · have hd : HasFDerivAt F (((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 / π * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (hasFDerivAt_fst.const_mul (2 * π)).prodMk
        (((Real.hasDerivAt_arctan q.2).const_mul (2 / π)).comp_hasFDerivAt q hasFDerivAt_snd)
    have hc : (0 : ℝ) < 2 / π * (1 / (1 + q.2 ^ 2)) := by positivity
    have hA : Bijective (((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 / π * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      refine ⟨fun v w h => ?_, fun v => ⟨(v.1 / (2 * π), v.2 / (2 / π * (1 / (1 + q.2 ^ 2)))), ?_⟩⟩
      · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          Prod.mk.injEq] at h
        exact Prod.ext (mul_left_cancel₀ (by positivity) h.1) (mul_left_cancel₀ hc.ne' h.2)
      · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        exact Prod.ext (mul_div_cancel₀ _ (by positivity)) (mul_div_cancel₀ _ hc.ne')
    rw [show (fun q : ℝ × ℝ => G (2 * π * q.1, stripHeight q.2)) = G ∘ F from rfl,
      mfderiv_comp q (hG.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hd.fderiv]
    exact ((hG.isLocalDiffeomorphAt (F q) (stripHeight_spec _).1).mfderivToContinuousLinearEquiv
      (by simp)).bijective.comp hA

/-- Near a round circle the coordinates round it have small heights. -/
theorem eventually_exists_roundPoint {k R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {z : ℂ}
    (hz : ‖z - (k : ℂ)‖ = R) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ u in 𝓝 z, ∃ θ y : ℝ, roundPoint k R δ (θ, y) = u ∧ |y| < 1 ∧
      |Real.tan (π / 2 * y)| < r := by
  set Y : ℂ → ℝ := fun u => (‖u - (k : ℂ)‖ ^ 2 - R ^ 2) / (2 * ‖u - (k : ℂ)‖ * δ)
  have hne : ‖z - (k : ℂ)‖ ≠ 0 := by rw [hz]; exact hR.ne'
  have hn : Continuous fun u : ℂ => ‖u - (k : ℂ)‖ := by fun_prop
  have hY : ContinuousAt Y z := ((hn.continuousAt.pow 2).sub continuousAt_const).div
    ((continuousAt_const.mul hn.continuousAt).mul continuousAt_const) (by positivity)
  have hT : ContinuousAt (fun u => Real.tan (π / 2 * Y u)) z := by
    refine ContinuousAt.comp (g := Real.tan) ?_ (continuousAt_const.mul hY)
    exact Real.continuousAt_tan.2 (by simp [Y, hz])
  filter_upwards [hn.continuousAt.eventually_ne hne,
    hY.eventually (Metric.ball_mem_nhds _ one_pos), hT.eventually (Metric.ball_mem_nhds _ hr)]
    with u hu h1 h2
  obtain ⟨θ, y, hy, he⟩ := exists_roundPoint_eq (k := k) hR hδ (z := u)
    fun h => hu (by rw [h, sub_self, norm_zero])
  have hYy : Y u = y := by
    simp only [Y]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hu) hδ.ne'), he]
    ring
  refine ⟨θ, y, hy, ?_, ?_⟩
  · simpa [Y, hz, hYy, Real.dist_eq] using h1
  · simpa [Y, hz, hYy, Real.dist_eq] using h2

namespace LensCircle

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideBase D K} (C : LensCircle B)

/-- The bands of the system: round the circle in the lens and its image in the places of the old
and the kept circle, the bands of a base elsewhere. -/
def chartBand (l : Fin D.d) : ℝ × ℝ → D.Surface :=
  if l = B.slid then roundBand B.chart C.centre C.radius (C.ε / 8)
  else if l = B.kept then roundBand (fun z => B.chart (middleFlip B z)) C.centre C.radius (C.ε / 8)
  else B.shell l

/-- Their values in the strip. -/
theorem chartBand_apply {θ y : ℝ} (hy : |y| < 1) :
    C.chartBand B.slid (θ, y) = B.chart (roundPoint C.centre C.radius (C.ε / 8) (θ, y)) ∧
      C.chartBand B.kept (θ, y) =
        B.chart (middleFlip B (roundPoint C.centre C.radius (C.ε / 8) (θ, y))) ∧
      ∀ l, l ≠ B.kept → l ≠ B.slid → C.chartBand l = B.shell l := by
  refine ⟨?_, ?_, fun l h h' => by simp [chartBand, h, h']⟩ <;>
    simp [chartBand, B.kept_ne, roundBand, heightClamp_of_abs_le hy.le]

/-- The inversion is a disc about the coordinates. -/
theorem isDisc_middleFlip :
    BP.IsDisc (fun z => B.chart (middleFlip B z))
      ({z : ℂ | z ≠ middlePole B} ∩ middleFlip B ⁻¹' B.window) := by
  obtain ⟨g1, g2, g3⟩ := cut_order B
  obtain ⟨-, -, hκ, -⟩ := flipPole_spec g1 g2 g3
  have hμ : ∀ z : ℂ, z ≠ middlePole B → ContDiffAt ℝ ∞ (middleFlip B) z := fun z hz =>
    (flipMap_spec hκ.ne' hz).2.2.1
  refine ⟨ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hμ z hz).continuousAt.continuousWithinAt) isOpen_compl_singleton
    B.isOpen_window, fun z hz => ?_, fun u hu v hv h => ?_, fun z hz => ?_⟩
  · exact ((B.isDisc.contMDiffOn.contMDiffAt (B.isDisc.isOpen.mem_nhds
      (B.window_subset hz.2))).comp z (hμ z hz.1).contMDiffAt).contMDiffWithinAt
  · rw [← (flipMap_spec hκ.ne' hu.1).2.1, ← (flipMap_spec hκ.ne' hv.1).2.1]
    exact congrArg _ (B.isDisc.injOn (B.window_subset hu.2) (B.window_subset hv.2) h)
  · rw [show (fun z => B.chart (middleFlip B z)) = B.chart ∘ middleFlip B from rfl,
      mfderiv_comp z (B.isDisc.mdifferentiableAt (B.window_subset hz.2))
        ((hμ z hz.1).differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
    exact det_comp_pos (B.isDisc.det_pos _ (B.window_subset hz.2))
      (flipMap_spec hκ.ne' hz.1).2.2.2

/-- They are bands. -/
theorem isBand_chartBand (l : Fin D.d) : Isotopy.IsBand (C.chartBand l) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hR, hδ⟩ := C.radius_pos
  simp only [chartBand]
  split_ifs
  · exact isBand_roundBand B.isDisc hR hδ fun θ y hy =>
      B.window_subset (C.coordinates_spec hy rfl).1
  · exact isBand_roundBand (isDisc_middleFlip (B := B)) hR hδ fun θ y hy =>
      ⟨(C.coordinates_spec hy rfl).2.2.1, (C.coordinates_spec hy rfl).2.1⟩
  · exact B.isBandFamily_shell.isBand l

/-- They are disjoint. -/
theorem disjoint_chartBand {i l : Fin D.d} (hil : i ≠ l) :
    Disjoint (C.chartBand i '' {q : ℝ × ℝ | |q.2| < 1})
      (C.chartBand l '' {q : ℝ × ℝ | |q.2| < 1}) := by
  have hinj : ∀ {u v}, u ∈ B.window → v ∈ B.window → B.chart u = B.chart v → u = v :=
    fun hu hv h => B.isDisc.injOn (B.window_subset hu) (B.window_subset hv) h
  have key : ∀ i l, i ≠ l → (i = B.slid ∨ i = B.kept ∧ l ≠ B.slid) →
      Disjoint (C.chartBand i '' {q : ℝ × ℝ | |q.2| < 1})
        (C.chartBand l '' {q : ℝ × ℝ | |q.2| < 1}) := by
    intro i l hil hi
    rw [disjoint_left]
    rintro _ ⟨⟨θ, y⟩, hy, rfl⟩ ⟨⟨θ', y'⟩, hy', he⟩
    replace hy : |y| < 1 := hy
    replace hy' : |y'| < 1 := hy'
    obtain ⟨eI, eJ, -⟩ := C.chartBand_apply (θ := θ) hy
    obtain ⟨-, eJ', eo⟩ := C.chartBand_apply (θ := θ') hy'
    obtain ⟨p1, p2, -, p4, -⟩ := C.coordinates_spec (θ := θ) (y := y) (hy.le.trans one_le_two) rfl
    obtain ⟨-, q2, -, -, q5, -⟩ := C.coordinates_spec (θ := θ') (y := y') (hy'.le.trans one_le_two)
        rfl
    rcases hi with rfl | ⟨rfl, hl⟩
    · rw [eI] at he
      by_cases hlk : l = B.kept
      · rw [hlk, eJ'] at he
        rw [← hinj q2 p1 he] at p4
        exact q5.not_gt p4
      · rw [eo l hlk hil.symm] at he
        exact B.shell_window l hlk hil.symm (θ', y') hy' ⟨_, p1, he.symm⟩
    · rw [eJ, eo l hil.symm hl] at he
      exact B.shell_window l hil.symm hl (θ', y') hy' ⟨_, p2, he.symm⟩
  by_cases h1 : i = B.slid
  · exact key i l hil (Or.inl h1)
  by_cases h2 : l = B.slid
  · exact (key l i hil.symm (Or.inl h2)).symm
  by_cases h3 : i = B.kept
  · exact key i l hil (Or.inr ⟨h3, h2⟩)
  by_cases h4 : l = B.kept
  · exact (key l i hil.symm (Or.inr ⟨h4, h1⟩)).symm
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  have eo := (C.chartBand_apply (θ := 0) (y := 0) (by norm_num)).2.2
  rw [eo i h3 h1, eo l h4 h2] at he
  exact hil (B.isBandFamily_shell.eq_of_apply_eq l i q p hq hp he).symm

/-- The points off their cores. -/
def offCores : Set D.Surface :=
  {y | ∀ l θ, C.chartBand l (θ, 0) ≠ y}

/-- The cores are in the core of the base. -/
theorem chartBand_core_mem_slideCore (l : Fin D.d) (θ : ℝ) :
    C.chartBand l (θ, 0) ∈ B.slideCore := by
  obtain ⟨eI, eJ, eo⟩ := C.chartBand_apply (θ := θ) (y := 0) (by norm_num)
  have h0 := (C.coordinates_spec (θ := θ) (y := 0) (by norm_num) rfl).2.2.2.2.2.2.2.2.2.2 rfl
  by_cases hl : l = B.slid
  · subst hl; rw [eI]
    exact C.chart_mem_slideCore (C.mem_closedMiddle_of_eq (Or.inl h0.1))
  by_cases hlk : l = B.kept
  · subst hlk; rw [eJ]
    exact C.chart_mem_slideCore (C.mem_closedMiddle_of_eq (Or.inr h0.2))
  rw [eo l hlk hl]
  exact B.skeleton_subset_slideCore (B.shell_mem_skeleton (by norm_num))

/-- In the window they are the two circles. -/
theorem chart_mem_offCores {z : ℂ} (hz : z ∈ B.window) (hI : C.inner z ≠ 0)
    (hJ : C.outer z ≠ 0) : B.chart z ∈ C.offCores := fun l θ he => by
  obtain ⟨eI, eJ, eo⟩ := C.chartBand_apply (θ := θ) (y := 0) (by norm_num)
  obtain ⟨w1, w2, -, -, -, -, -, -, -, -, h0⟩ :=
    C.coordinates_spec (θ := θ) (y := 0) (by norm_num) rfl
  by_cases hl : l = B.slid
  · rw [hl, eI] at he
    rw [← B.isDisc.injOn (B.window_subset w1) (B.window_subset hz) he] at hI
    exact hI (h0 rfl).1
  by_cases hlk : l = B.kept
  · rw [hlk, eJ] at he
    rw [← B.isDisc.injOn (B.window_subset w2) (B.window_subset hz) he] at hJ
    exact hJ (h0 rfl).2
  rw [eo l hlk hl] at he
  exact B.shell_window l hlk hl (θ, 0) (by norm_num) ⟨z, hz, he.symm⟩

/-- The part outside the core with the outer sides of the two circles. -/
def outside : Set D.Surface :=
  B.slideCoreᶜ ∪ B.chart '' C.innerSide ∪ B.chart '' C.outerSide

/-- The images of open parts of the window are open. -/
theorem isOpen_chart_image {A : Set ℂ} (hA : IsOpen A) (hAw : A ⊆ B.window) :
    IsOpen (B.chart '' A) :=
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  B.isDisc.isOpen_image hA (hAw.trans B.window_subset)

/-- The chart is continuous on parts of the window. -/
theorem continuousOn_chart {A : Set ℂ} (hA : A ⊆ B.window) : ContinuousOn B.chart A :=
  B.isDisc.contMDiffOn.continuousOn.mono (hA.trans B.window_subset)

/-- It is open, connected and off the cores. -/
theorem outside_spec (hk : D.k = 1) (hw : range D.w ⊆ K) (hb : IsDiagramFamily D B.coreCurve) :
    IsOpen C.outside ∧ IsPreconnected C.outside ∧ C.outside ⊆ C.offCores ∧
      ∀ j, D.w j ∈ B.slideCoreᶜ := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hc : ∀ x y, Continuous (roundForm x y) := fun x y => by unfold roundForm; fun_prop
  obtain ⟨hAI, hAJ, -, -, -⟩ := C.subset_window
  obtain ⟨hAIc, hAJc, -, -, hm2, hm0, -⟩ := C.connected_spec
  have hsub : ∀ i j : Fin D.k, i = j := fun i j => Fin.ext (by omega)
  have hmark : ∀ x ∈ ({B.modelMark 0, B.modelMark 2, B.modelMark 4} : Set ℝ),
      B.chart x ∈ B.slideCoreᶜ := fun x hx => B.rim_notMem_slideCore hw hb hx
  have hwX : ∀ j, D.w j ∈ B.slideCoreᶜ := fun j => by
    obtain ⟨i, hi⟩ := B.exists_w_of_notMem (hmark _ (Or.inl rfl))
    exact hsub i j ▸ connectedComponentIn_subset _ _ hi
  have hXc : IsPreconnected B.slideCoreᶜ := by
    rw [show B.slideCoreᶜ = connectedComponentIn B.slideCoreᶜ (D.w ⟨0, by omega⟩) from
      Subset.antisymm (fun y hy => by
        obtain ⟨i, hi⟩ := B.exists_w_of_notMem hy
        rw [hsub i ⟨0, by omega⟩] at hi
        exact (connectedComponentIn_eq hi).symm ▸ mem_connectedComponentIn hy)
        (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  refine ⟨(B.isClosed_slideCore.isOpen_compl.union (isOpen_chart_image
      ((isOpen_lt (hc _ _) continuous_const).inter (isOpen_lt continuous_const (hc _ _))) hAI)).union
      (isOpen_chart_image
        ((isOpen_lt (hc _ _) continuous_const).inter (isOpen_lt continuous_const (hc _ _))) hAJ),
    (hXc.union _ (hmark _ (by simp)) (mem_image_of_mem _ hm2)
      (hAIc.image _ (continuousOn_chart hAI))).union _ (Or.inl (hmark _ (by simp)))
      (mem_image_of_mem _ hm0) (hAJc.image _ (continuousOn_chart hAJ)), ?_, hwX⟩
  rintro y ((hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
  · exact fun l θ he => hy (he ▸ C.chartBand_core_mem_slideCore l θ)
  · exact C.chart_mem_offCores (hAI hz) hz.1.ne (C.signs.2.1 (C.signs.1 hz.1.le).le).ne
  · exact C.chart_mem_offCores (hAJ hz)
      (fun h => (C.signs.2.1 (C.signs.1 h.le).le).not_gt hz.2) hz.2.ne'

/-- The middle region is off the cores. -/
theorem chart_middle_subset_offCores : B.chart '' C.middle ⊆ C.offCores := by
  rintro _ ⟨z, hz, rfl⟩
  exact C.chart_mem_offCores (C.subset_window.2.2.1 hz) hz.2.1.ne' hz.1.ne

/-- A point of the wide pants off the cores is in the outside or the middle region. -/
theorem mem_outside_or_middle {z : ℂ}
    (z1 : roundForm (B.shape.outLeft - 4 * B.δ) (B.shape.outRight + 4 * B.δ) z < 0)
    (z2 : 0 < roundForm (B.shape.oldLeft + 4 * B.δ) (B.shape.oldRight - 4 * B.δ) z)
    (z3 : 0 < roundForm (B.shape.keptLeft + 4 * B.δ) (B.shape.keptRight - 4 * B.δ) z)
    (hz : B.chart z ∈ C.offCores) : B.chart z ∈ C.outside ∪ B.chart '' C.middle := by
  rcases lt_trichotomy (C.inner z) 0 with h | h | h
  · exact Or.inl (Or.inl (Or.inr ⟨z, ⟨h, z2⟩, rfl⟩))
  · obtain ⟨θ, hθ⟩ := C.exists_angle h
    exact absurd (by rw [(C.chartBand_apply (θ := θ) (by norm_num)).1, hθ]) (hz B.slid θ)
  rcases lt_trichotomy (C.outer z) 0 with h' | h' | h'
  · exact Or.inr ⟨z, ⟨h', h, z3⟩, rfl⟩
  · obtain ⟨-, θ, hθ⟩ := C.exists_outer_angle h'
    exact absurd (by rw [(C.chartBand_apply (θ := θ) (by norm_num)).2.1, hθ]) (hz B.kept θ)
  · exact Or.inl (Or.inr ⟨z, ⟨z1, h'⟩, rfl⟩)

/-- The band of a hole up to half the width is in the wide pants. -/
theorem collar_signs {l r : ℝ} (hlen : 16 * B.δ < r - l) {θ t : ℝ} (ht : |t| < 1 / 2) {z : ℂ}
    (hz : z = roundPoint ((l + r) / 2) ((r - l) / 2) B.δ (θ, t)) :
    roundForm (l - 4 * B.δ) (r + 4 * B.δ) z < 0 ∧
      0 < roundForm (l + 4 * B.δ) (r - 4 * B.δ) z := by
  have hδ := B.δ_pos
  obtain ⟨a1, a2⟩ := abs_lt.1 ht
  have hR : 0 < (r - l) / 2 := by linarith
  have hρ0 := roundRadius_pos (δ := B.δ) hR t
  have h1 := strictMono_roundRadius hR hδ (show t < 2 by linarith)
  have h2 := strictMono_roundRadius hR hδ (show (-2 : ℝ) < t by linarith)
  obtain ⟨-, v2⟩ := abs_le.1 (abs_roundRadius_sub_le hR hδ (y := (2 : ℝ)) (by norm_num))
  obtain ⟨v3, -⟩ := abs_le.1 (abs_roundRadius_sub_le hR hδ (y := (-2 : ℝ)) (by norm_num))
  rw [hz, roundForm_roundPoint, roundForm_roundPoint]
  constructor <;> nlinarith

/-- A point of a band of a base on the pants is in the wide pants. -/
theorem shell_pants_signs {l : Fin D.d} (hl : l = B.kept ∨ l = B.slid) {θ t : ℝ}
    (ht : |t| < 1 / 2) :
    ∃ z, B.shell l (θ, t) = B.chart z ∧
      roundForm (B.shape.outLeft - 4 * B.δ) (B.shape.outRight + 4 * B.δ) z < 0 ∧
      0 < roundForm (B.shape.oldLeft + 4 * B.δ) (B.shape.oldRight - 4 * B.δ) z ∧
      0 < roundForm (B.shape.keptLeft + 4 * B.δ) (B.shape.keptRight - 4 * B.δ) z := by
  obtain ⟨h, o1, o2, o3, o4, o5⟩ := middle_order B
  rcases hl with rfl | rfl
  · obtain ⟨g1, g2⟩ := collar_signs (B := B) (l := B.shape.keptLeft) (r := B.shape.keptRight)
      (by linarith) ht rfl
    refine ⟨_, by rw [B.shell_kept, roundBand, heightClamp_of_abs_le (ht.le.trans (by norm_num))],
      roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) g1.le,
      roundForm_pos_of_lt (by linarith) (by linarith) (by linarith) g1.le, g2⟩
  · obtain ⟨g1, g2⟩ := collar_signs (B := B) (l := B.shape.oldLeft) (r := B.shape.oldRight)
      (lt_sub_iff_add_lt'.2 o2) ht rfl
    refine ⟨_, by rw [B.shell_slid, roundBand, heightClamp_of_abs_le (ht.le.trans (by norm_num))],
      roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) g1.le, g2,
      lt_of_not_ge fun h' => g1.not_gt
        (roundForm_pos_of_lt (by linarith) (by linarith) (by linarith) h')⟩

/-- **The system does not disconnect.** -/
theorem isPreconnected_offCores (hk : D.k = 1) (hw : range D.w ⊆ K)
    (hb : IsDiagramFamily D B.coreCurve) : IsPreconnected C.offCores := by
  obtain ⟨-, hQc, hQ, hwX⟩ := C.outside_spec hk hw hb
  obtain ⟨-, -, hWc, -, -, -, hm4⟩ := C.connected_spec
  have hδ := B.δ_pos
  obtain ⟨-, o1, o2, o3, o4, o5⟩ := middle_order B
  set Z := C.outside ∪ B.chart '' C.middle with hZ
  have hZc : IsPreconnected Z :=
    hQc.union _ (Or.inl (Or.inl (B.rim_notMem_slideCore hw hb (by simp))))
      (mem_image_of_mem _ hm4) (hWc.image _ (continuousOn_chart C.subset_window.2.2.1))
  have hZs : Z ⊆ C.offCores := union_subset hQ C.chart_middle_subset_offCores
  set w := D.w ⟨0, by omega⟩
  have hwZ : w ∈ Z := Or.inl (Or.inl (Or.inl (hwX _)))
  refine isPreconnected_of_forall w fun y hy => ?_
  by_cases hyZ : y ∈ Z
  · exact ⟨Z, hZs, hwZ, hyZ, hZc⟩
  have hop : y ∉ B.chart '' B.openPants := by
    rintro ⟨z, ⟨z1, z2, z3⟩, rfl⟩
    exact hyZ (C.mem_outside_or_middle
      (roundForm_neg_of_nested (sub_lt_sub_left (lt_mul_of_one_lt_left hδ (by norm_num)) _)
          (by linarith)
          (add_lt_add_of_le_of_lt le_rfl (lt_mul_of_one_lt_left hδ (by norm_num))) z1.le)
      (lt_of_not_ge fun h => z2.not_gt
        (roundForm_neg_of_nested (lt_add_of_pos_right _ (mul_pos zero_lt_four hδ)) (by linarith)
            (sub_lt_self _ (mul_pos zero_lt_four hδ)) h))
      (lt_of_not_ge fun h => z3.not_gt
        (roundForm_neg_of_nested (lt_add_of_pos_right _ (mul_pos zero_lt_four hδ)) (by linarith)
            (sub_lt_self _ (mul_pos zero_lt_four hδ)) h)) hy)
  by_cases hband : ∃ l θ t, |t| < 1 / 2 ∧ B.shell l (θ, t) = y
  swap
  · push Not at hband
    exact absurd (Or.inl (Or.inl (Or.inl (B.notMem_slideCore hw hb hop hband)))) hyZ
  obtain ⟨l, θ, t, ht, he⟩ := hband
  by_cases hl : l = B.kept ∨ l = B.slid
  · obtain ⟨z, hz, z1, z2, z3⟩ := shell_pants_signs hl (θ := θ) ht
    rw [hz] at he
    exact absurd (he ▸ C.mem_outside_or_middle z1 z2 z3 (he.symm ▸ hy)) hyZ
  -- the segment to the outside of the band
  obtain ⟨hlk, hls⟩ := not_or.1 hl
  have eo := (C.chartBand_apply (θ := 0) (y := 0) (by norm_num)).2.2 l hlk hls
  have ht0 : t ≠ 0 := fun h => hy l θ (by rw [eo, ← he, h])
  obtain ⟨a1, a2⟩ := abs_lt.1 ht
  obtain ⟨t', ht', hseg⟩ : ∃ t', |t'| = 3 / 4 ∧ ∀ s ∈ uIcc t t', s ≠ 0 ∧ |s| < 1 := by
    rcases ht0.lt_or_gt with h | h
    · refine ⟨-(3 / 4), by norm_num, fun s hs => ?_⟩
      rw [uIcc_of_ge (by linarith)] at hs
      exact ⟨(hs.2.trans_lt h).ne, abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hs.1, by linarith [hs.2]⟩⟩
    · refine ⟨3 / 4, by norm_num, fun s hs => ?_⟩
      rw [uIcc_of_le (by linarith)] at hs
      exact ⟨(h.trans_le hs.1).ne', abs_lt.2 ⟨by linarith [hs.1], hs.2.trans_lt (by norm_num)⟩⟩
  have ht1 : |t'| < 1 := by rw [ht']; norm_num
  refine ⟨(fun s => B.shell l (θ, s)) '' uIcc t t' ∪ Z, union_subset ?_ hZs, Or.inr hwZ,
    Or.inl ⟨t, left_mem_uIcc, he⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hs0, hs1⟩ := hseg s hs
    intro l' θ' e'
    beta_reduce at e'
    rw [← eo] at e'
    by_cases hll : l' = l
    · subst hll
      exact hs0 ((C.isBand_chartBand l').injective (θ', 0) (θ, s) (by norm_num) hs1 e').1.symm
    · exact disjoint_left.1 (C.disjoint_chartBand hll)
        ⟨(θ', 0), show |(0 : ℝ)| < 1 by norm_num, rfl⟩ ⟨(θ, s), hs1, e'.symm⟩
  · refine IsPreconnected.union (B.shell l (θ, t')) ⟨t', right_mem_uIcc, rfl⟩
      (Or.inl (Or.inl (Or.inl (B.notMem_slideCore hw hb ?_ ?_))))
      ((isPreconnected_uIcc).image _ ((B.isBandFamily_shell.isBand l).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn) hZc
    · rintro ⟨z, ⟨z1, z2, z3⟩, e'⟩
      exact B.shell_window l hlk hls (θ, t') ht1
        ⟨z, B.outerPants_subset_window ⟨z1.le, z2.le, z3.le⟩, e'⟩
    · intro l' θ' s hs e'
      obtain rfl := B.isBandFamily_shell.eq_of_apply_eq l' l (θ', s) (θ, t') (by
        show |s| < 1; exact hs.trans_le (by norm_num)) ht1 e'
      obtain rfl := ((B.isBandFamily_shell.isBand l').injective (θ', s) (θ, t') (by
        show |s| < 1; linarith) ht1 e').1
      rw [ht'] at hs
      norm_num at hs

/-- **The exchange about the middle.**  An orientation preserving diffeomorphism fixes the
basepoints, the annulus round the middle circle and the thin bands of the other circles, keeps
the region between the two circles outside the middle disc, and is the inversion near them. -/
theorem exists_middleExchange (hk : D.k = 1) (hw : range D.w ⊆ K)
    (hb : IsDiagramFamily D B.coreCurve) :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y : ℂ →L[ℝ] ℂ).det) ∧ (∀ j, e (D.w j) = D.w j) ∧
      (∀ y, e y ∈ B.chart '' C.between ↔ y ∈ B.chart '' C.between) ∧
      (∀ z : ℂ, |‖z - (middleCentre B : ℂ)‖ - middleRadius B| ≤ B.δ / 8 →
        e (B.chart z) = B.chart z) ∧
      (∀ z, (C.inner z = 0 ∨ C.outer z = 0) → ∀ᶠ u in 𝓝 z,
        e (B.chart u) = B.chart (middleFlip B u) ∧ u ≠ middlePole B ∧
          u ∉ crescent B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B)) ∧
      ∀ l, l ≠ B.kept → l ≠ B.slid → ∀ θ t, |t| ≤ 1 / 4 →
        e (B.shell l (θ, t)) = B.shell l (θ, t) := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hc : ∀ x y, Continuous (roundForm x y) := fun x y => by unfold roundForm; fun_prop
  have hinj : ∀ {u v}, u ∈ B.window → v ∈ B.window → B.chart u = B.chart v → u = v :=
    fun hu hv h => B.isDisc.injOn (B.window_subset hu) (B.window_subset hv) h
  obtain ⟨hR, hδ⟩ := C.radius_pos
  obtain ⟨hQo, hQc, hQ, hwX⟩ := C.outside_spec hk hw hb
  obtain ⟨hAIw, hAJw, -, hTw, hVT⟩ := C.subset_window
  obtain ⟨-, -, -, hVc, -⟩ := C.connected_spec
  set m₀ : Fin D.k := ⟨0, by omega⟩
  have hm₀ : ∀ j, j = m₀ := fun j => Fin.ext (by omega)
  set w := D.w m₀
  have hwin : ∀ z ∈ B.window, B.chart z ≠ w := fun z hz he =>
    disjoint_left.1 B.disjoint_avoid (mem_image_of_mem _ hz) (he ▸ hw (mem_range_self m₀))
  set b₀ : Fin D.d → ℝ × ℝ → D.Surface :=
    fun l q => C.chartBand l (2 * π * q.1, stripHeight q.2) with hb₀
  have hb₀v : ∀ l x u, b₀ l (x, u) = C.chartBand l (2 * π * x, stripHeight u) := fun l x u => rfl
  have hs0 : stripHeight 0 = 0 := by simp [stripHeight]
  have hΓ : {y | ∀ l t, b₀ l (t, 0) ≠ y} = C.offCores := by
    ext y
    simp only [offCores, mem_ofPred_eq, hb₀v, hs0]
    refine ⟨fun h l θ => ?_, fun h l t => h l _⟩
    have := h l (θ / (2 * π))
    rwa [mul_div_cancel₀ θ (by positivity)] at this
  set P : Bool → Set D.Surface := fun s => bif s then B.chart '' C.farMiddle else C.outside \ {w}
    with hPdef
  set ix : Bool → Fin D.d := fun t => bif t then B.slid else B.kept with hix
  have hS : Surface.IsOfType D.Surface D.d 0 0 := by
    have := D.d_add_one
    rw [show D.d = D.genus by omega]
    exact D.isOfType
  have hfar : ∀ z ∈ C.farMiddle, B.chart z ∈ C.offCores := fun z hz =>
    C.chart_mem_offCores (hTw (hVT hz)) hz.2.1.ne' hz.1.ne
  have hside : ∀ (t s : Bool) (x u : ℝ), 0 < u → u < (fun _ => (1 : ℝ)) t →
      b₀ (ix t) (x, coreSide s * u) ∈ P s := by
    intro t s x u hu _
    obtain ⟨hy, hpos, -⟩ := stripHeight_spec u
    have hneg : stripHeight (-u) = -stripHeight u := by simp [stripHeight, Real.arctan_neg]
    have hy' : |(-stripHeight u)| < 1 := by rwa [abs_neg]
    obtain ⟨eI, eJ, -⟩ := C.chartBand_apply (θ := 2 * π * x) hy
    obtain ⟨eI', eJ', -⟩ := C.chartBand_apply (θ := 2 * π * x) hy'
    obtain ⟨-, -, -, -, -, -, a1, -, a3, -⟩ :=
      C.coordinates_spec (θ := 2 * π * x) (y := stripHeight u) (hy.le.trans one_le_two) rfl
    obtain ⟨-, -, -, -, -, -, -, a2, -, a4, -⟩ :=
      C.coordinates_spec (θ := 2 * π * x) (y := -stripHeight u) (hy'.le.trans one_le_two) rfl
    have h0 := neg_neg_of_pos (hpos hu)
    cases t <;> cases s <;>
      simp only [hPdef, hix, cond_true, cond_false, hb₀v, coreSide, neg_mul, one_mul, hneg]
    · rw [eJ']
      exact ⟨Or.inr (mem_image_of_mem _ (a4 h0)), hwin _ (hAJw (a4 h0))⟩
    · rw [eJ]
      exact mem_image_of_mem _ (a3 (hpos hu))
    · rw [eI']
      exact ⟨Or.inl (Or.inr (mem_image_of_mem _ (a2 h0))), hwin _ (hAIw (a2 h0))⟩
    · rw [eI]
      exact mem_image_of_mem _ (a1 (hpos hu))
  have hrange : ∀ l, range (b₀ l) ⊆ C.chartBand l '' {q : ℝ × ℝ | |q.2| < 1} := fun l => by
    rintro _ ⟨q, rfl⟩
    exact ⟨(2 * π * q.1, stripHeight q.2), (stripHeight_spec q.2).1, rfl⟩
  obtain ⟨e, η, re, hre, hedet, henear, hefix, heP, heswap⟩ :=
    exists_exchange hS (fun l => isAnnularBand_of_isBand (C.isBand_chartBand l))
      (fun i l hil => (C.disjoint_chartBand hil).mono (hrange i) (hrange l))
      (hΓ ▸ C.isPreconnected_offCores hk hw hb) (w := w)
      (fun i t => by
        rw [← hΓ] at hQ
        exact hQ (Or.inl (Or.inl (hwX m₀))) i t)
      (ix := ix) (fun t t' h => by
        cases t <;> cases t' <;> simp only [hix, cond_true, cond_false] at h <;>
          first | rfl | exact absurd h B.kept_ne | exact absurd h.symm B.kept_ne)
      (P := P) (fun s => by
        cases s
        exacts [hQo.sdiff isClosed_singleton, isOpen_chart_image
          ((isOpen_lt (hc _ _) continuous_const).inter ((isOpen_lt continuous_const (hc _ _)).inter
            (isOpen_lt continuous_const (hc _ _)))) (hVT.trans hTw)])
      (fun s => by
        cases s
        exacts [RiemannSurface.Trap.isPreconnected_sdiff_singleton hQo hQc w,
          hVc.image _ (continuousOn_chart (hVT.trans hTw))])
      (disjoint_left.2 fun y hy hy' => by
        obtain ⟨z, hz, rfl⟩ := hy
        rcases hy'.1 with (h | ⟨u, hu, h⟩) | ⟨u, hu, h⟩
        · exact h (C.chart_mem_slideCore (hVT hz))
        · exact (hVT hz).2.1.not_gt (hinj (hAIw hu) (hTw (hVT hz)) h ▸ hu.1)
        · exact (hVT hz).1.not_gt (hinj (hAJw hu) (hTw (hVT hz)) h ▸ hu.2))
      (fun s i t hmem => by
        have h : ∀ y ∈ P s, y ∈ C.offCores := by
          cases s
          · exact fun y hy => hQ hy.1
          · rintro _ ⟨z, hz, rfl⟩; exact hfar z hz
        have h' := h _ hmem
        rw [← hΓ] at h'
        exact h' i t rfl)
      (fun s hs => by
        cases s
        · exact hs.2 rfl
        · obtain ⟨z, hz, he⟩ := hs
          exact hwin z (hTw (hVT hz)) he)
      (ε := fun _ => 1) (fun _ => one_pos) hside
  -- near the two circles
  have hswap : ∀ θ y : ℝ, |y| < 1 → |Real.tan (π / 2 * y)| < re →
      e (B.chart (roundPoint C.centre C.radius (C.ε / 8) (θ, y))) =
          B.chart (middleFlip B (roundPoint C.centre C.radius (C.ε / 8)
            (((η : ℤ) : ℝ) * θ, y))) ∧
        e (B.chart (middleFlip B (roundPoint C.centre C.radius (C.ε / 8) (θ, y)))) =
          B.chart (roundPoint C.centre C.radius (C.ε / 8) (((η : ℤ) : ℝ) * θ, y)) := by
    intro θ y hy hy'
    have hx : 2 * π * (θ / (2 * π)) = θ := mul_div_cancel₀ θ (by positivity)
    have hx' : 2 * π * (((η : ℤ) : ℝ) * (θ / (2 * π))) = ((η : ℤ) : ℝ) * θ := by
      rw [mul_left_comm, hx]
    obtain ⟨eI, eJ, -⟩ := C.chartBand_apply (θ := θ) hy
    obtain ⟨eI', eJ', -⟩ := C.chartBand_apply (θ := ((η : ℤ) : ℝ) * θ) hy
    constructor
    · have h := heswap true (θ / (2 * π)) _ hy'
      simp only [hix, cond_true, Bool.not_true, cond_false, stripHeight_tan hy, hx, hx'] at h
      rwa [eI, eJ'] at h
    · have h := heswap false (θ / (2 * π)) _ hy'
      simp only [hix, cond_true, Bool.not_false, cond_false, stripHeight_tan hy, hx, hx'] at h
      rwa [eJ, eI'] at h
  have hI0 : ‖(C.left : ℂ) - (C.centre : ℂ)‖ = C.radius := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [centre, radius] at hR ⊢
    rw [abs_of_neg (by linarith)]
    ring
  have hη : η = 1 := by
    rcases Int.units_eq_one_or η with h | h
    · exact h
    exfalso
    obtain ⟨h1, h2, h3, -⟩ := C.coordinates_spec (θ := π) (y := 0) (by norm_num)
      (z := (C.left : ℂ)) (by
        rw [roundPoint, roundRadius, mul_zero, zero_add, zero_pow two_ne_zero, add_zero,
          Real.sqrt_sq hR.le, Complex.exp_pi_mul_I, centre, radius]
        push_cast
        ring)
    set T : ℂ → ℂ := fun u => conj u
    have hT0 : T (C.left : ℂ) = C.left := by simp [T]
    have hev : (fun u => e (B.chart u)) =ᶠ[𝓝 (C.left : ℂ)]
        fun u => B.chart (middleFlip B (T u)) := by
      filter_upwards [eventually_exists_roundPoint hR hδ hI0 hre] with u ⟨θ, y, hu, hy, hy'⟩
      rw [← hu, (hswap θ y hy hy').1, h]
      congr 2
      simp only [T, roundPoint, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Complex.ofReal_neg, mul_neg]
    have hTd : HasFDerivAt T (Complex.conjCLE : ℂ →L[ℝ] ℂ) (C.left : ℂ) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    have h1d := mfderiv_comp (C.left : ℂ) (e.mdifferentiable (by simp) _)
      (B.isDisc.mdifferentiableAt (B.window_subset h1))
    have hmem : T (C.left : ℂ) ∈
        {z : ℂ | z ≠ middlePole B} ∩ middleFlip B ⁻¹' B.window := by rw [hT0]; exact ⟨h3, h2⟩
    have hdisc := isDisc_middleFlip (B := B)
    have h2d := mfderiv_comp (C.left : ℂ) (hdisc.mdifferentiableAt hmem)
      hTd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hTd.fderiv] at h2d
    let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (B.chart C.left)
    let A' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B.chart (C.left : ℂ)
    let M : ℂ →L[ℝ] ℂ :=
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => B.chart (middleFlip B z)) (T (C.left : ℂ))
    have heq : A.comp A' = M.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
      h1d.symm.trans (hev.mfderiv_eq.trans h2d)
    have hconj : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 :=
      show LinearMap.det Complex.conjAe.toLinearMap = -1 by rw [Complex.det_conjAe]
    have hmul : A.det * A'.det = M.det * -1 := by rw [← BP.det_comp, heq, BP.det_comp, hconj]
    have hA : 0 < A.det := hedet _
    have hA' : 0 < A'.det := B.isDisc.det_pos _ (B.window_subset h1)
    have hM : 0 < M.det := hdisc.det_pos _ hmem
    linarith [mul_pos hA hA']
  simp only [hη, Units.val_one, Int.cast_one, one_mul] at hswap
  have hfixT : ∀ z ∈ C.closedMiddle, C.inner z ≠ 0 → C.outer z ≠ 0 → z ∉ C.farMiddle →
      e (B.chart z) = B.chart z := fun z hz hI hJ hzV => by
    refine hefix _ (fun s => ?_) fun t x => ?_
    · cases s
      · rintro ⟨(h | ⟨u, hu, h⟩) | ⟨u, hu, h⟩, -⟩
        · exact h (C.chart_mem_slideCore hz)
        · exact hz.2.1.not_gt (hinj (hAIw hu) (hTw hz) h ▸ hu.1)
        · exact hz.1.not_gt (hinj (hAJw hu) (hTw hz) h ▸ hu.2)
      · rintro ⟨u, hu, h⟩
        exact hzV (hinj (hTw (hVT hu)) (hTw hz) h ▸ hu)
    · have h := C.chart_mem_offCores (hTw hz) hI hJ
      rw [← hΓ] at h
      exact h (ix t) x
  have hannulus : ∀ z : ℂ, middleRadius B - B.δ / 8 ≤ ‖z - (middleCentre B : ℂ)‖ →
      ‖z - (middleCentre B : ℂ)‖ ≤ middleRadius B + B.δ / 8 →
      e (B.chart z) = B.chart z := fun z z1 z2 => by
    obtain ⟨g1, g2, -⟩ := C.middle_signs z2
    exact hfixT z ⟨g2.le, g1.le, z1⟩ g1.ne' g2.ne fun h => (C.mem_farMiddle.1 h).2.2.not_ge z2
  refine ⟨e, hedet, fun j => by rw [hm₀ j]; exact henear.self_of_nhds, ?_, ?_, ?_, ?_⟩
  · have hδ0 := B.δ_pos
    have hUV : ∀ z ∈ C.between, z ∈ C.farMiddle ∨ e (B.chart z) = B.chart z := fun z hz => by
      by_cases h : middleRadius B + B.δ / 8 < ‖z - (middleCentre B : ℂ)‖
      · exact Or.inl (C.mem_farMiddle.2 ⟨hz.1, hz.2.1, h⟩)
      · exact Or.inr (hannulus z (by linarith [hz.2.2]) (not_lt.1 h))
    have hVU : ∀ y, y ∈ P true → y ∈ B.chart '' C.between := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z1, z2, z3⟩ := C.mem_farMiddle.1 hz
      exact ⟨z, ⟨z1, z2, (le_add_of_nonneg_right (div_nonneg hδ0.le (by norm_num))).trans_lt z3⟩,
          rfl⟩
    intro y
    constructor
    · rintro ⟨z, hz, he⟩
      rcases hUV z hz with h | h
      · exact hVU y ((heP true y).1 (he ▸ mem_image_of_mem _ h))
      · exact ⟨z, hz, e.injective (h.trans he)⟩
    · rintro ⟨z, hz, rfl⟩
      rcases hUV z hz with h | h
      · exact hVU _ ((heP true _).2 (mem_image_of_mem _ h))
      · exact ⟨z, hz, h.symm⟩
  · intro z hz
    obtain ⟨z1, z2⟩ := abs_le.1 hz
    exact hannulus z (by linarith) (sub_le_iff_le_add'.1 z2)
  · rintro z (hz | hz)
    · have hn : ‖z - (C.centre : ℂ)‖ = C.radius := by
        rw [inner, roundForm_eq_norm, sub_eq_zero] at hz
        exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 hz
      filter_upwards [eventually_exists_roundPoint hR hδ hn hre] with u ⟨θ, y, hu, hy, hy'⟩
      obtain ⟨-, -, hne, hO, -⟩ := C.coordinates_spec (θ := θ) (y := y) (hy.le.trans one_le_two)
          hu.symm
      exact ⟨by rw [← hu]; exact (hswap θ y hy hy').1, hne, fun h => h.2.not_gt hO⟩
    · obtain ⟨hzp, θ₀, hθ₀⟩ := C.exists_outer_angle hz
      obtain ⟨g1, g2, g3⟩ := cut_order B
      obtain ⟨-, -, hκ, -⟩ := flipPole_spec g1 g2 g3
      obtain ⟨-, -, hne₀, -⟩ := C.coordinates_spec (θ := θ₀) (y := 0) (by norm_num) rfl
      have hμz : middleFlip B z = roundPoint C.centre C.radius (C.ε / 8) (θ₀, 0) := by
        rw [← hθ₀]; exact (flipMap_spec hκ.ne' hne₀).2.1
      have hn : ‖middleFlip B z - (C.centre : ℂ)‖ = C.radius := by
        rw [hμz, norm_roundPoint_sub hR, roundRadius]
        simp [hR.le]
      filter_upwards [(flipMap_spec hκ.ne' hzp).2.2.1.continuousAt.eventually
        (eventually_exists_roundPoint hR hδ hn hre), eventually_ne_nhds hzp]
        with u ⟨θ, y, hu, hy, hy'⟩ hup
      have hμμ : middleFlip B (middleFlip B u) = u := (flipMap_spec hκ.ne' hup).2.1
      obtain ⟨-, -, -, -, -, hC, -⟩ :=
        C.coordinates_spec (θ := θ) (y := y) (by linarith) hu.symm
      have h := (hswap θ y hy hy').2
      rw [hu] at h
      simp only [middleFlip] at h hC hμμ
      rw [hμμ] at h hC
      exact ⟨h, hup, fun h' => h'.1.not_gt hC⟩
  · intro l hlk hls θ t ht
    have ht1 : |t| < 1 := ht.trans_lt (by norm_num)
    have eo := (C.chartBand_apply (θ := 0) (y := 0) (by norm_num)).2.2 l hlk hls
    refine hefix _ (fun s => ?_) fun s x he => ?_
    · cases s
      · rintro ⟨(h | ⟨u, hu, h⟩) | ⟨u, hu, h⟩, -⟩
        · exact h (B.skeleton_subset_slideCore (B.shell_mem_skeleton ht))
        · exact B.shell_window l hlk hls (θ, t) ht1 ⟨u, hAIw hu, h⟩
        · exact B.shell_window l hlk hls (θ, t) ht1 ⟨u, hAJw hu, h⟩
      · rintro ⟨u, hu, h⟩
        exact B.shell_window l hlk hls (θ, t) ht1 ⟨u, hTw (hVT hu), h⟩
    · have hne : l ≠ ix s := by cases s <;> simp [hix, hlk, hls]
      refine disjoint_left.1 (C.disjoint_chartBand hne) ⟨(θ, t), ht1, congrFun eo _⟩ ?_
      exact ⟨(2 * π * x, 0), show |(0 : ℝ)| < 1 by norm_num, by simpa [hb₀v, hs0] using he⟩

end LensCircle

end FloerTheory.AbsoluteGrading

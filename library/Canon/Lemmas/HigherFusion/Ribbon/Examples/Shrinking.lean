import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlatValues
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Flux
import Canon.Lemmas.HigherFusion.Ribbon.Examples.PlanePaths
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Shrinking flat pictures to the centres of the gaps

Each gap of the target is stretched about its centre, and each height slides to the middle of its
interval.  Flat data shrink by this to small sets around the finitely many points over the
centres, without a change of the element of a natural family.

## Main definitions and results

* `HigherFusion.Cell.gapMiddle`, `HigherFusion.Cell.gapRadius`: the centres and half widths.
* `HigherFusion.Cell.slabMiddle`: the middles of the intervals of heights.
* `HigherFusion.FlatSheets.shrinkFamily`: the homotopy.
* `HigherFusion.FlatSheets.finite_centred`: there are finitely many points over the centres.
* `HigherFusion.FlatSheets.exists_shrink_subset`: shrunk data lie near these points.
-/

open Set Filter Topology HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

namespace Cell

variable (K : Cell) (k : Fin (K.dim + 1))

/-- The centre of the gap of a horizontal point, at a vertex of the parameters. -/
def gapMiddle (c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ q : K.GapIndex, {c | K.InGap q c (ExtSimplex.vertex k)}.indicator
    (fun _ => K.gapCentre q (ExtSimplex.vertex k)) c

/-- Half the widths of the gap of a horizontal point, at a vertex of the parameters. -/
def gapRadius (c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ q : K.GapIndex, {c | K.InGap q c (ExtSimplex.vertex k)}.indicator
    (fun _ i => ((K.I i.castSucc).a (q i).succ (ExtSimplex.vertex k) -
      (K.I i.castSucc).b (q i).castSucc (ExtSimplex.vertex k)) / 2) c

/-- The middle of the interval of a height, at a vertex of the parameters. -/
def slabMiddle (z : ℝ) : ℝ :=
  ∑ j, (Icc ((K.I 2).a j (ExtSimplex.vertex k)) ((K.I 2).b j (ExtSimplex.vertex k))).indicator
    (fun _ => K.slabHeight j (ExtSimplex.vertex k)) z

variable {K k}

/-- The centre and the half widths in a gap. -/
theorem InGap.gapMiddle_eq {q : K.GapIndex} {c : Fin 2 → ℝ}
    (h : K.InGap q c (ExtSimplex.vertex k)) :
    K.gapMiddle k c = K.gapCentre q (ExtSimplex.vertex k) ∧
      K.gapRadius k c = fun i => ((K.I i.castSucc).a (q i).succ (ExtSimplex.vertex k) -
        (K.I i.castSucc).b (q i).castSucc (ExtSimplex.vertex k)) / 2 := by
  constructor
  · rw [gapMiddle, Finset.sum_eq_single q
      (fun q' _ hq' => indicator_of_notMem (fun h' => hq' (InGap.unique h' h)) _)
      (fun hq => absurd (Finset.mem_univ q) hq)]
    exact indicator_of_mem (s := {c | K.InGap q c (ExtSimplex.vertex k)}) h _
  · rw [gapRadius, Finset.sum_eq_single q
      (fun q' _ hq' => indicator_of_notMem (fun h' => hq' (InGap.unique h' h)) _)
      (fun hq => absurd (Finset.mem_univ q) hq)]
    exact indicator_of_mem (s := {c | K.InGap q c (ExtSimplex.vertex k)}) h _

/-- A point is in a gap exactly when it is within the half widths of its centre. -/
theorem InGap.inGap_iff {q : K.GapIndex} {c d : Fin 2 → ℝ}
    (h : K.InGap q c (ExtSimplex.vertex k)) :
    K.InGap q d (ExtSimplex.vertex k) ↔ ∀ i, |d i - K.gapMiddle k c i| < K.gapRadius k c i := by
  rw [h.gapMiddle_eq.1, h.gapMiddle_eq.2]
  refine forall_congr' fun i => ?_
  simp only [gapCentre, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The centre and the half widths are constant near each point of a gap. -/
theorem InGap.eventually_eq {q : K.GapIndex} {c : Fin 2 → ℝ}
    (h : K.InGap q c (ExtSimplex.vertex k)) :
    ∀ᶠ d in 𝓝 c, K.gapMiddle k d = K.gapMiddle k c ∧ K.gapRadius k d = K.gapRadius k c := by
  have : ∀ᶠ d in 𝓝 c, K.InGap q d (ExtSimplex.vertex k) := eventually_all.2 fun i =>
    (continuous_apply i).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show c i ∈ Ioo _ _ from h i))
  filter_upwards [this] with d hd
  exact ⟨hd.gapMiddle_eq.1.trans h.gapMiddle_eq.1.symm,
    hd.gapMiddle_eq.2.trans h.gapMiddle_eq.2.symm⟩

/-- The middle of an interval of heights. -/
theorem slabMiddle_eq {j : Fin (K.len 2 + 1)} {z : ℝ}
    (h : z ∈ Icc ((K.I 2).a j (ExtSimplex.vertex k)) ((K.I 2).b j (ExtSimplex.vertex k))) :
    K.slabMiddle k z = K.slabHeight j (ExtSimplex.vertex k) := by
  rw [slabMiddle, Finset.sum_eq_single j (fun j' _ hj' => indicator_of_notMem (fun h' => ?_) _)
    (fun hj => absurd (Finset.mem_univ j) hj), indicator_of_mem h]
  rcases lt_or_gt_of_ne hj' with hlt | hlt <;>
    linarith [h.1, h.2, h'.1, h'.2, K.separated 2 hlt (ExtSimplex.vertex k)]

/-- A horizontal point of the strand region is in a gap. -/
theorem exists_inGap_vertex {y : Fin 2 → ℝ} {z : ℝ} (h : targetPoint k y z ∈ K.tubeSpace) :
    ∃ q : K.GapIndex, K.InGap q y (ExtSimplex.vertex k) := by
  obtain ⟨q, hq⟩ := exists_inGap h
  exact ⟨q, by simpa [targetPoint] using hq⟩

variable (K k)

/-- A compact set of points of the gaps and an inner interval of heights give a compact part of
the strand region. -/
theorem isCompact_targetPoint_image {Y : Set (Fin 2 → ℝ)} (hY : IsCompact Y)
    (hgap : ∀ y ∈ Y, ∃ q : K.GapIndex, K.InGap q y (ExtSimplex.vertex k)) {lo hi : ℝ}
    (hlo : (K.I 2).a 0 (ExtSimplex.vertex k) < lo)
    (hhi : hi < (K.I 2).b (Fin.last _) (ExtSimplex.vertex k)) :
    (fun p : (Fin 2 → ℝ) × ℝ => targetPoint k p.1 p.2) '' (Y ×ˢ Icc lo hi) ⊆ K.tubeSpace ∧
      IsCompact ((fun p : (Fin 2 → ℝ) × ℝ => targetPoint k p.1 p.2) '' (Y ×ˢ Icc lo hi)) := by
  refine ⟨?_, (hY.prod isCompact_Icc).image ?_⟩
  · rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    obtain ⟨q, hq⟩ := hgap y hy
    have key : ∀ i : Fin 2, ¬ K.InSlab i.castSucc (targetPoint k y z) := fun i ⟨n, h1, h2⟩ => by
      simp only [targetPoint, Fin.snoc_castSucc] at h1 h2
      rcases hq.gapFree i n with h | h
      · exact absurd h1 (not_le.2 h)
      · exact absurd h2 (not_le.2 h)
    refine ⟨fun d => ?_, key 0, key 1⟩
    induction d using Fin.lastCases with
    | last =>
      simp only [targetPoint, Fin.snoc_last]
      exact ⟨hlo.trans_le hz.1, hz.2.trans_lt hhi⟩
    | cast i =>
      simp only [targetPoint, Fin.snoc_castSucc]
      exact ⟨(((K.I _).a_mono _ _ (Fin.zero_le _) _).trans_lt ((K.I _).lt _ _)).trans (hq i).1,
        (hq i).2.trans_le (((K.I _).lt _ _).le.trans ((K.I _).b_mono _ _ (Fin.le_last _) _))⟩
  · refine (continuous_pi fun d => ?_).prodMk continuous_const
    induction d using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; fun_prop
    | cast i => simp only [Fin.snoc_castSucc]; fun_prop

end Cell

namespace FlatSheets

variable {K : Cell} (D : FlatSheets K)

/-- The images lie in gaps. -/
theorem exists_inGap {x : Fin 2 → ℝ} (hx : x ∈ D.U) :
    ∃ q : K.GapIndex, K.InGap q (D.φ x) (ExtSimplex.vertex D.vertex) :=
  Cell.exists_inGap_vertex (D.mem_tubeSpace x hx)

/-- Near a point of the set the centres and half widths of the images are constant. -/
theorem eventually_gapMiddle_eq {x : Fin 2 → ℝ} (hx : x ∈ D.U) : ∀ᶠ y in 𝓝 x,
    K.gapMiddle D.vertex (D.φ y) = K.gapMiddle D.vertex (D.φ x) ∧
      K.gapRadius D.vertex (D.φ y) = K.gapRadius D.vertex (D.φ x) := by
  obtain ⟨q, hq⟩ := D.exists_inGap hx
  exact (D.smooth.continuousOn.continuousAt (D.isOpen.mem_nhds hx)).eventually hq.eventually_eq

/-- The heights are locally constant. -/
theorem eventually_height_eq {x : Fin 2 → ℝ} (hx : x ∈ D.U) :
    ∀ᶠ y in 𝓝 x, D.height y = D.height x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 D.isOpen x hx
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (convex_ball x r).is_const_of_fderivWithin_eq_zero
    ((D.smooth_height.differentiableOn (by simp)).mono hball) (fun z hz => ?_) hy
    (Metric.mem_ball_self hr)
  obtain ⟨L, -, -, -, hh⟩ := D.deriv z (hball hz)
  exact hh.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hz)

/-- The factor of the stretching at a time. -/
def factor (κ t : ℝ) : ℝ := 1 + t * (κ - 1)

/-- The factor is at least one between the times zero and one. -/
theorem one_le_factor {κ : ℝ} (hκ : 1 ≤ κ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ factor κ t := by
  simp only [factor]
  nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hκ)]

/-- The points and times of the stretched data. -/
def shrinkSet (κ : ℝ) : Set ((Fin 2 → ℝ) × ℝ) :=
  {v | v.1 ∈ D.U ∧ ∀ i, factor κ v.2 * |D.φ v.1 i - K.gapMiddle D.vertex (D.φ v.1) i| <
    K.gapRadius D.vertex (D.φ v.1) i}

/-- The stretched map. -/
def shrinkMap (κ : ℝ) (v : (Fin 2 → ℝ) × ℝ) : Fin 2 → ℝ := fun i =>
  K.gapMiddle D.vertex (D.φ v.1) i +
    factor κ v.2 * (D.φ v.1 i - K.gapMiddle D.vertex (D.φ v.1) i)

/-- The sliding heights. -/
def slideHeight (v : (Fin 2 → ℝ) × ℝ) : ℝ :=
  D.height v.1 + v.2 * (K.slabMiddle D.vertex (D.height v.1) - D.height v.1)

/-- Stretched points lie in the gaps of their preimages. -/
theorem inGap_shrinkMap {κ : ℝ} (hκ : 1 ≤ κ) {v : (Fin 2 → ℝ) × ℝ} (hv : v ∈ D.shrinkSet κ)
    (ht : v.2 ∈ Icc (0 : ℝ) 1) :
    ∃ q : K.GapIndex, K.InGap q (D.φ v.1) (ExtSimplex.vertex D.vertex) ∧
      K.InGap q (D.shrinkMap κ v) (ExtSimplex.vertex D.vertex) := by
  obtain ⟨q, hq⟩ := D.exists_inGap hv.1
  refine ⟨q, hq, hq.inGap_iff.2 fun i => ?_⟩
  rw [shrinkMap, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (zero_le_one.trans (one_le_factor hκ ht))]
  exact hv.2 i

/-- Near a point the stretched map is affine in the original. -/
theorem eventually_shrinkMap_eq (κ : ℝ) {v : (Fin 2 → ℝ) × ℝ} (hv : v.1 ∈ D.U) :
    ∀ᶠ w in 𝓝 v, D.shrinkMap κ w = fun i => K.gapMiddle D.vertex (D.φ v.1) i +
      factor κ w.2 * (D.φ w.1 i - K.gapMiddle D.vertex (D.φ v.1) i) := by
  filter_upwards [continuous_fst.continuousAt.eventually (D.eventually_gapMiddle_eq hv)] with w hw
  funext i
  rw [shrinkMap, hw.1]

/-- The set of the stretched data is open. -/
theorem isOpen_shrinkSet (κ : ℝ) : IsOpen (D.shrinkSet κ) := by
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  have hφ : ∀ i, ContinuousAt (fun w : (Fin 2 → ℝ) × ℝ => D.φ w.1 i) v := fun i =>
    ((continuous_apply i).continuousAt.comp
      (D.smooth.continuousOn.continuousAt (D.isOpen.mem_nhds hv.1))).comp
        continuous_fst.continuousAt
  filter_upwards [continuous_fst.continuousAt.eventually (D.isOpen.mem_nhds hv.1),
    continuous_fst.continuousAt.eventually (D.eventually_gapMiddle_eq hv.1),
    eventually_all.2 fun i => ContinuousAt.eventually_lt
      (f := fun w : (Fin 2 → ℝ) × ℝ =>
        factor κ w.2 * |D.φ w.1 i - K.gapMiddle D.vertex (D.φ v.1) i|)
      (g := fun _ => K.gapRadius D.vertex (D.φ v.1) i)
      (((show Continuous fun w : (Fin 2 → ℝ) × ℝ => factor κ w.2 by
          unfold factor; fun_prop).continuousAt).mul ((hφ i).sub continuousAt_const).abs)
      continuousAt_const (hv.2 i)] with w h1 h2 h3
  refine ⟨h1, fun i => ?_⟩
  rw [h2.1, h2.2]
  exact h3 i

/-- The heights of flat data lie between inner bounds together with the middles of their
intervals. -/
theorem exists_slide_bounds : ∃ lo hi : ℝ, (K.I 2).a 0 (ExtSimplex.vertex D.vertex) < lo ∧
    hi < (K.I 2).b (Fin.last _) (ExtSimplex.vertex D.vertex) ∧ ∀ x ∈ D.U,
      D.height x ∈ Icc lo hi ∧ K.slabMiddle D.vertex (D.height x) ∈ Icc lo hi := by
  obtain ⟨lo, hi, hlo, hhi, h⟩ := D.exists_bounds
  set p := ExtSimplex.vertex D.vertex
  refine ⟨min lo (((K.I 2).a 0 p + (K.I 2).b 0 p) / 2),
    max hi (((K.I 2).a (Fin.last _) p + (K.I 2).b (Fin.last _) p) / 2),
    lt_min hlo (by linarith [(K.I 2).lt 0 p]), max_lt hhi (by linarith [(K.I 2).lt (Fin.last _) p]),
    fun x hx => ⟨⟨(min_le_left _ _).trans (h x hx).1, (h x hx).2.trans (le_max_left _ _)⟩, ?_⟩⟩
  obtain ⟨j, hj1, hj2⟩ := D.inSlab x hx
  have e : (targetPoint D.vertex (D.φ x) (D.height x)).1 2 = D.height x := by
    simp [targetPoint, Fin.snoc]
  rw [e] at hj1 hj2
  rw [Cell.slabMiddle_eq (k := D.vertex) ⟨hj1, hj2⟩, Cell.slabHeight]
  exact ⟨(min_le_right _ _).trans (by
      linarith [(K.I 2).a_mono 0 j (Fin.zero_le _) p, (K.I 2).b_mono 0 j (Fin.zero_le _) p]),
    le_trans (by linarith [(K.I 2).a_mono j _ (Fin.le_last _) p,
      (K.I 2).b_mono j _ (Fin.le_last _) p]) (le_max_right _ _)⟩

/-- The sliding heights stay in the intervals and between bounds. -/
theorem slideHeight_mem {x : Fin 2 → ℝ} (hx : x ∈ D.U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ j, D.slideHeight (x, t) ∈ Icc ((K.I 2).a j (ExtSimplex.vertex D.vertex))
      ((K.I 2).b j (ExtSimplex.vertex D.vertex))) ∧
      ∀ lo hi, D.height x ∈ Icc lo hi → K.slabMiddle D.vertex (D.height x) ∈ Icc lo hi →
        D.slideHeight (x, t) ∈ Icc lo hi := by
  obtain ⟨j, hj1, hj2⟩ := D.inSlab x hx
  have e : (targetPoint D.vertex (D.φ x) (D.height x)).1 2 = D.height x := by
    simp [targetPoint, Fin.snoc]
  rw [e] at hj1 hj2
  have key : ∀ lo hi, D.height x ∈ Icc lo hi → K.slabMiddle D.vertex (D.height x) ∈ Icc lo hi →
      D.slideHeight (x, t) ∈ Icc lo hi := fun lo hi h h' => by
    simp only [slideHeight]
    constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h'.1), ht.1, ht.2,
      mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h.1), mul_nonneg ht.1 (sub_nonneg.2 h'.2),
      mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h.2)]
  refine ⟨⟨j, key _ _ ⟨hj1, hj2⟩ ?_⟩, key⟩
  rw [Cell.slabMiddle_eq (k := D.vertex) ⟨hj1, hj2⟩]
  exact Cell.inSlab_slabHeight j _

/-- The homotopy that stretches the gaps about their centres and slides the heights to the
middles of their intervals. -/
def shrinkFamily {κ : ℝ} (hκ : 1 ≤ κ) : FlatFamily K where
  vertex := D.vertex
  U := D.shrinkSet κ
  φ := D.shrinkMap κ
  height := D.slideHeight
  frame v s := blockMatrix (((1 - (s : ℝ)) * factor κ v.2 + s) • 1) 1 * D.frame v.1 s
  isOpen := D.isOpen_shrinkSet κ
  mem_gap v hv _ := D.mem_gap v.1 hv.1
  mem_tubeSpace v hv ht := by
    obtain ⟨lo, hi, hlo, hhi, h⟩ := D.exists_slide_bounds
    obtain ⟨q, -, hq⟩ := D.inGap_shrinkMap hκ hv ht
    exact (K.isCompact_targetPoint_image D.vertex (Y := {D.shrinkMap κ v}) isCompact_singleton
      (fun y hy => ⟨q, by rwa [mem_singleton_iff.1 hy]⟩) hlo hhi).1
      ⟨(D.shrinkMap κ v, D.slideHeight v), ⟨rfl,
        (D.slideHeight_mem hv.1 ht).2 lo hi (h _ hv.1).1 (h _ hv.1).2⟩, rfl⟩
  inSlab v hv ht := by
    obtain ⟨⟨j, hj⟩, -⟩ := D.slideHeight_mem hv.1 ht
    exact ⟨j, by simpa [targetPoint, Fin.snoc] using hj⟩
  exists_bounds := by
    obtain ⟨lo, hi, hlo, hhi, h⟩ := D.exists_slide_bounds
    exact ⟨lo, hi, hlo, hhi, fun v hv ht =>
      (D.slideHeight_mem hv.1 ht).2 lo hi (h _ hv.1).1 (h _ hv.1).2⟩
  smooth v hv := by
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_
      (D.eventually_shrinkMap_eq κ hv.1))
    refine contDiffAt_pi.2 fun i => contDiffAt_const.add
      ((show ContDiff ℝ ∞ fun w : (Fin 2 → ℝ) × ℝ => factor κ w.2 by
        unfold factor; fun_prop).contDiffAt.mul (ContDiffAt.sub ?_ contDiffAt_const))
    exact (contDiff_apply ℝ ℝ i).contDiffAt.comp v
      ((D.smooth.contDiffAt (D.isOpen.mem_nhds hv.1)).comp v contDiff_fst.contDiffAt)
  smooth_height v hv := by
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq
      (f := fun w : (Fin 2 → ℝ) × ℝ =>
        D.height v.1 + w.2 * (K.slabMiddle D.vertex (D.height v.1) - D.height v.1)) ?_ ?_)
    · exact (contDiff_const.add (contDiff_snd.mul contDiff_const)).contDiffAt
    · filter_upwards [continuous_fst.continuousAt.eventually (D.eventually_height_eq hv.1)]
        with w hw
      rw [slideHeight, hw]
  continuous_frame := by
    refine ContinuousOn.mul (Continuous.continuousOn (continuous_blockMatrix
      (Continuous.smul (show Continuous fun p : ((Fin 2 → ℝ) × ℝ) × unitInterval =>
        (1 - (p.2 : ℝ)) * (1 + p.1.2 * (κ - 1)) + p.2 by fun_prop) continuous_const)
      continuous_const)) ?_
    exact D.continuous_frame.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hp.1.1, mem_univ _⟩
  deriv v hv ht := by
    obtain ⟨L, hL, hf, hd, -⟩ := D.deriv v.1 hv.1
    have hc : 0 < factor κ v.2 := lt_of_lt_of_le one_pos (one_le_factor hκ ht)
    refine ⟨factor κ v.2 • L, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hc.ne') hL
    · rw [hf, blockMatrix_mul, one_mul, Set.Icc.coe_zero, sub_zero, one_mul, add_zero,
        Matrix.smul_mul, one_mul]
    · have he : (fun y => D.shrinkMap κ (y, v.2)) =ᶠ[𝓝 v.1]
          fun y => factor κ v.2 • D.φ y + ((1 - factor κ v.2) •
            fun i => K.gapMiddle D.vertex (D.φ v.1) i) := by
        filter_upwards [(Continuous.prodMk_left v.2).continuousAt.eventually
          (D.eventually_shrinkMap_eq κ (v := (v.1, v.2)) hv.1)] with y hy
        rw [hy]
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      refine HasFDerivAt.congr_of_eventuallyEq ?_ he
      exact ((hd.const_smul (factor κ v.2)).add_const _).congr_fderiv
        (ContinuousLinearMap.ext fun z => by simp)
    · refine (hasFDerivAt_const (D.slideHeight v) v.1).congr_of_eventuallyEq ?_
      filter_upwards [D.eventually_height_eq hv.1] with y hy
      rw [slideHeight, slideHeight, hy]
  det_pos v hv ht s hs := by
    have hs0 : (0 : ℝ) < s := hs
    have hc : 0 < (1 - (s : ℝ)) * factor κ v.2 + s := by
      nlinarith [one_le_factor hκ ht, s.2.2]
    rw [Matrix.det_mul, det_blockMatrix, Matrix.det_smul, Matrix.det_one, mul_one, mul_one]
    exact mul_pos (pow_pos hc _) (D.det_pos v.1 hv.1 s hs)
  frame_one v hv _ := by
    rw [D.frame_one v.1 hv.1, mul_one, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_smul,
      blockMatrix_one]
  proper W hW hWc := by
    set k := D.vertex
    obtain ⟨lo, hi, hlo, hhi, hb⟩ := D.exists_slide_bounds
    -- the contraction of the horizontal projection of `W` towards the centres
    let W₀ := W ∩ (fun q : SpacePoint K.dim => q.2) ⁻¹' {ExtSimplex.vertex k}
    have hW₀ : IsCompact W₀ := hWc.inter_right (isClosed_singleton.preimage continuous_snd)
    let P : Set (Fin 2 → ℝ) := (fun q : SpacePoint K.dim => fun i : Fin 2 => q.1 i.castSucc) '' W₀
    have hPgap : ∀ y ∈ P, ∃ q : K.GapIndex, K.InGap q y (ExtSimplex.vertex k) := by
      rintro _ ⟨w, ⟨hw, hwk⟩, rfl⟩
      rw [← show w.2 = ExtSimplex.vertex k from hwk]
      exact Cell.exists_inGap (hW hw)
    let Y : Set (Fin 2 → ℝ) := (fun p : (Fin 2 → ℝ) × ℝ =>
      K.gapMiddle k p.1 + p.2 • (p.1 - K.gapMiddle k p.1)) '' (P ×ˢ Icc 0 1)
    have hY : IsCompact Y := by
      refine ((hW₀.image (continuous_pi fun i => (continuous_apply _).comp continuous_fst)).prod
        isCompact_Icc).image_of_continuousOn fun p hp => ContinuousAt.continuousWithinAt ?_
      obtain ⟨q, hq⟩ := hPgap p.1 hp.1
      have hc : ContinuousAt (fun p : (Fin 2 → ℝ) × ℝ => K.gapMiddle k p.1) p :=
        ContinuousAt.congr (f := fun _ => K.gapMiddle k p.1) continuousAt_const
          ((continuous_fst.continuousAt.eventually hq.eventually_eq).mono fun w hw => hw.1.symm)
      exact hc.add (continuous_snd.continuousAt.smul (continuous_fst.continuousAt.sub hc))
    have hYgap : ∀ y ∈ Y, ∃ q : K.GapIndex, K.InGap q y (ExtSimplex.vertex k) := by
      rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
      obtain ⟨q, hq⟩ := hPgap y hy
      refine ⟨q, hq.inGap_iff.2 fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left,
        abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt (hq.inGap_iff.1 hq i)
    obtain ⟨hW', hW'c⟩ := K.isCompact_targetPoint_image k hY hYgap hlo hhi
    let S : Set ((Fin 2 → ℝ) × ℝ) :=
      {x | x ∈ D.U ∧ targetPoint k (D.φ x) (D.height x) ∈
        (fun p : (Fin 2 → ℝ) × ℝ => targetPoint k p.1 p.2) '' (Y ×ˢ Icc lo hi)} ×ˢ
          Icc (0 : ℝ) 1
    have hS : IsCompact S := (D.proper _ hW' hW'c).prod isCompact_Icc
    have hat : ∀ v ∈ S,
        ContinuousAt (fun w : (Fin 2 → ℝ) × ℝ => D.φ w.1) v ∧
        ContinuousAt (fun w : (Fin 2 → ℝ) × ℝ => K.gapMiddle k (D.φ w.1)) v ∧
        ContinuousAt (fun w : (Fin 2 → ℝ) × ℝ => K.gapRadius k (D.φ w.1)) v := fun v hv => by
      have he := continuous_fst.continuousAt.eventually
        (D.eventually_gapMiddle_eq (x := v.1) hv.1.1)
      exact ⟨(D.smooth.continuousOn.continuousAt (D.isOpen.mem_nhds hv.1.1)).comp
          continuous_fst.continuousAt,
        ContinuousAt.congr continuousAt_const (he.mono fun w hw => hw.1.symm),
        ContinuousAt.congr continuousAt_const (he.mono fun w hw => hw.2.symm)⟩
    have hf : Continuous fun w : (Fin 2 → ℝ) × ℝ => factor κ w.2 := by
      unfold factor
      fun_prop
    have hle : ContinuousOn (fun w : (Fin 2 → ℝ) × ℝ => fun i =>
        factor κ w.2 * |D.φ w.1 i - K.gapMiddle k (D.φ w.1) i| -
          K.gapRadius k (D.φ w.1) i) S := fun v hv => by
      obtain ⟨h1, h2, h3⟩ := hat v hv
      exact ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun i =>
        (hf.continuousAt.mul ((continuousAt_pi.1 h1 i).sub (continuousAt_pi.1 h2 i)).abs).sub
          (continuousAt_pi.1 h3 i))
    have hpt : ContinuousOn (fun w : (Fin 2 → ℝ) × ℝ =>
        targetPoint k (D.shrinkMap κ w) (D.slideHeight w)) S := fun v hv => by
      obtain ⟨h1, h2, -⟩ := hat v hv
      have hs : ContinuousAt D.slideHeight v := by
        refine ContinuousAt.congr (f := fun w : (Fin 2 → ℝ) × ℝ =>
          D.height v.1 + w.2 * (K.slabMiddle k (D.height v.1) - D.height v.1))
          (by fun_prop) ?_
        filter_upwards [continuous_fst.continuousAt.eventually (D.eventually_height_eq hv.1.1)]
          with w hw
        rw [slideHeight, hw]
      refine ContinuousAt.continuousWithinAt ((continuousAt_pi.2 fun d => ?_).prodMk
        continuousAt_const)
      induction d using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hs
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (continuousAt_pi.1 h2 i).add
          (hf.continuousAt.mul ((continuousAt_pi.1 h1 i).sub (continuousAt_pi.1 h2 i)))
    have hT := hpt.preimage_isClosed_of_isClosed hS.isClosed hWc.isClosed
    have hT' := hle.preimage_isClosed_of_isClosed hS.isClosed (isClosed_Iic (a := (0 : Fin 2 → ℝ)))
    convert hS.of_isClosed_subset (hT.inter hT') (fun v hv => hv.1.1) using 1
    ext v
    constructor
    · rintro ⟨hv, ht, hvW⟩
      have hvS : v ∈ S := by
        refine ⟨⟨hv.1, (D.φ v.1, D.height v.1), ⟨?_, (hb _ hv.1).1⟩, rfl⟩, ht⟩
        obtain ⟨q, hq, hq'⟩ := D.inGap_shrinkMap hκ hv ht
        have hc := hq'.gapMiddle_eq.1.trans hq.gapMiddle_eq.1.symm
        have hpos : 0 < factor κ v.2 := lt_of_lt_of_le one_pos (one_le_factor hκ ht)
        refine ⟨(D.shrinkMap κ v, (factor κ v.2)⁻¹), ⟨⟨_, ⟨hvW, rfl⟩, ?_⟩,
          inv_nonneg.2 hpos.le, inv_le_one_of_one_le₀ (one_le_factor hκ ht)⟩, ?_⟩
        · funext i
          simp [targetPoint]
        · funext i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [hc, shrinkMap, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul,
            add_sub_cancel]
      exact ⟨⟨hvS, hvW⟩, hvS, fun i => sub_nonpos.2 (hv.2 i).le⟩
    · rintro ⟨⟨hvS, hvW⟩, -, hle'⟩
      refine ⟨⟨hvS.1.1, fun i => lt_of_le_of_ne (sub_nonpos.1 (hle' i)) fun heq => ?_⟩,
        hvS.2, hvW⟩
      obtain ⟨q, hq⟩ := D.exists_inGap hvS.1.1
      obtain ⟨q', hq'⟩ := Cell.exists_inGap_vertex (k := k) (hW hvW)
      -- the image is an end of its gap, so lies in an interval
      have hfree := hq'.gapFree i
      simp only [shrinkMap, hq.gapMiddle_eq.1, hq.gapMiddle_eq.2, Cell.gapCentre] at heq hfree
      rcases le_total 0 (D.φ v.1 i - ((K.I i.castSucc).b (q i).castSucc (ExtSimplex.vertex k) +
        (K.I i.castSucc).a (q i).succ (ExtSimplex.vertex k)) / 2) with hs | hs
      · rw [abs_of_nonneg hs] at heq
        rcases hfree (q i).succ with h | h <;>
          linarith [(K.I i.castSucc).lt (q i).succ (ExtSimplex.vertex k)]
      · rw [abs_of_nonpos hs] at heq
        rcases hfree (q i).castSucc with h | h <;>
          linarith [(K.I i.castSucc).lt (q i).castSucc (ExtSimplex.vertex k)]

/-- The stretched data. -/
def shrink {κ : ℝ} (hκ : 1 ≤ κ) : FlatSheets K := (D.shrinkFamily hκ).atTime 1

/-- The points over the centres of the gaps. -/
def centred : Set (Fin 2 → ℝ) :=
  {x ∈ D.U | D.φ x = K.gapMiddle D.vertex (D.φ x)}

/-- There are finitely many points over the centres of the gaps. -/
theorem finite_centred : D.centred.Finite := by
  set k := D.vertex
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := D.exists_bounds
  let Y : Set (Fin 2 → ℝ) := range fun q : K.GapIndex => K.gapCentre q (ExtSimplex.vertex k)
  obtain ⟨hW, hWc⟩ := K.isCompact_targetPoint_image k (Y := Y) (finite_range _).isCompact
    (fun y hy => by
      obtain ⟨q, rfl⟩ := hy
      exact ⟨q, Cell.inGap_gapCentre q _⟩) hlo hhi
  have heq : D.centred = {x | x ∈ D.U ∧ targetPoint k (D.φ x) (D.height x) ∈
      (fun p : (Fin 2 → ℝ) × ℝ => targetPoint k p.1 p.2) '' (Y ×ˢ Icc lo hi)} := by
    ext x
    refine and_congr_right fun hx => ⟨fun h => ⟨(D.φ x, D.height x), ⟨?_, hb x hx⟩, rfl⟩, ?_⟩
    · obtain ⟨q, hq⟩ := D.exists_inGap hx
      exact ⟨q, hq.gapMiddle_eq.1.symm.trans h.symm⟩
    · rintro ⟨⟨y, z⟩, ⟨⟨q, hq⟩, -⟩, he⟩
      have hyi : y = D.φ x := funext fun i => by
        have := congrArg (fun w : SpacePoint K.dim => w.1 i.castSucc) he
        simpa [targetPoint] using this
      subst hyi
      simp only at hq
      rw [← hq, (Cell.inGap_gapCentre (J := K) q _).gapMiddle_eq.1]
  refine IsCompact.finite (heq ▸ D.proper _ hW hWc) (isDiscrete_iff_discreteTopology.2 ?_)
  refine discreteTopology_subtype_iff.2 fun x hx => ?_
  obtain ⟨L, hL, -, hd, -⟩ := D.deriv x hx.1
  have hne : ∀ᶠ y in 𝓝[≠] x, D.φ y ≠ D.φ x := by
    refine hd.eventually_ne ⟨‖(Matrix.toLin' L⁻¹).toContinuousLinearMap‖₊,
      ContinuousLinearMap.antilipschitz_of_bound _ fun z => ?_⟩
    have : Matrix.toLin' L⁻¹ (Matrix.toLin' L z) = z := by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hL), Matrix.one_mulVec]
    calc ‖z‖ = ‖(Matrix.toLin' L⁻¹).toContinuousLinearMap
          ((Matrix.toLin' L).toContinuousLinearMap z)‖ := by
            rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap', this]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
  rw [inf_principal_eq_bot]
  filter_upwards [hne, nhdsWithin_le_nhds (D.eventually_gapMiddle_eq hx.1)] with y hy hc hyZ
  exact hy (by rw [hyZ.2, hc.1, ← hx.2])

/-- For large factors the stretched data lie near the points over the centres. -/
theorem exists_shrink_subset {O : Set (Fin 2 → ℝ)} (hO : IsOpen O) (hZ : D.centred ⊆ O) :
    ∃ κ₀ ≥ (1 : ℝ), ∀ κ ≥ κ₀, ∀ x ∈ D.U,
      (∀ i, κ * |D.φ x i - K.gapMiddle D.vertex (D.φ x) i| <
        K.gapRadius D.vertex (D.φ x) i) → x ∈ O := by
  set k := D.vertex
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := D.exists_bounds
  let Y : Set (Fin 2 → ℝ) := ⋃ q : K.GapIndex, pi univ fun i =>
    Icc ((3 * (K.I i.castSucc).b (q i).castSucc (ExtSimplex.vertex k) +
        (K.I i.castSucc).a (q i).succ (ExtSimplex.vertex k)) / 4)
      (((K.I i.castSucc).b (q i).castSucc (ExtSimplex.vertex k) +
        3 * (K.I i.castSucc).a (q i).succ (ExtSimplex.vertex k)) / 4)
  obtain ⟨hW, hWc⟩ := K.isCompact_targetPoint_image k (Y := Y)
    (isCompact_iUnion fun q => isCompact_univ_pi fun i => isCompact_Icc) (fun y hy => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 hy
      refine ⟨q, fun i => ?_⟩
      have := K.separated i.castSucc (Fin.castSucc_lt_succ (i := q i)) (ExtSimplex.vertex k)
      constructor <;> linarith [(hq i (mem_univ i)).1, (hq i (mem_univ i)).2]) hlo hhi
  have hC := (D.proper _ hW hWc).inter_right hO.isClosed_compl
  set C := {x | x ∈ D.U ∧ targetPoint k (D.φ x) (D.height x) ∈
    (fun p : (Fin 2 → ℝ) × ℝ => targetPoint k p.1 p.2) '' (Y ×ˢ Icc lo hi)} ∩ Oᶜ
  let g : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x =>
    |D.φ x i - K.gapMiddle k (D.φ x) i| / K.gapRadius k (D.φ x) i
  have hrad : ∀ x ∈ D.U, ∀ i, 0 < K.gapRadius k (D.φ x) i := fun x hx i => by
    obtain ⟨q, hq⟩ := D.exists_inGap hx
    exact (abs_nonneg _).trans_lt (hq.inGap_iff.1 hq i)
  have hf : ContinuousOn (fun x => max (g 0 x) (g 1 x)) C := fun x hx => by
    have hx' : x ∈ D.U := hx.1.1
    have hi : ∀ i, ContinuousAt (g i) x := fun i => by
      refine ContinuousAt.congr (f := fun y => |D.φ y i - K.gapMiddle k (D.φ x) i| /
        K.gapRadius k (D.φ x) i) ?_ ?_
      · exact ((((continuous_apply i).continuousAt.comp
          (D.smooth.continuousOn.continuousAt (D.isOpen.mem_nhds hx'))).sub
            continuousAt_const).abs).div_const _
      · filter_upwards [D.eventually_gapMiddle_eq hx'] with y hy
        simp only [g, k, hy.1, hy.2]
    exact ContinuousAt.continuousWithinAt ((hi 0).max (hi 1))
  obtain ⟨m, hm, hmle⟩ := hC.exists_forall_le' hf (a := 0) fun x hx => by
    by_contra hle
    refine hx.2 (hZ ⟨hx.1.1, funext fun i => ?_⟩)
    have hz : g i x ≤ 0 := by
      fin_cases i
      · exact (le_max_left _ _).trans (not_lt.1 hle)
      · exact (le_max_right _ _).trans (not_lt.1 hle)
    simp only [g] at hz
    rw [div_le_iff₀ (hrad x hx.1.1 i), zero_mul, abs_nonpos_iff, sub_eq_zero] at hz
    exact hz
  refine ⟨max 2 (2 / m), (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _),
    fun κ hκ x hx hlt => ?_⟩
  by_contra hxO
  have h2 : 2 ≤ κ := (le_max_left _ _).trans hκ
  have hmem : x ∈ C := by
    refine ⟨⟨hx, (D.φ x, D.height x), ⟨?_, hb x hx⟩, rfl⟩, hxO⟩
    obtain ⟨q, hq⟩ := D.exists_inGap hx
    refine mem_iUnion.2 ⟨q, fun i _ => ?_⟩
    have := hlt i
    rw [hq.gapMiddle_eq.1, hq.gapMiddle_eq.2] at this
    simp only [Cell.gapCentre] at this
    set d := D.φ x i - ((K.I i.castSucc).b (q i).castSucc (ExtSimplex.vertex k) +
      (K.I i.castSucc).a (q i).succ (ExtSimplex.vertex k)) / 2 with hd
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg d)
    constructor <;> linarith [neg_abs_le d, le_abs_self d]
  have hκm : 2 ≤ κ * m := (div_le_iff₀ hm).1 ((le_max_right _ _).trans hκ)
  have key : ∀ i, κ * g i x < 1 := fun i => by
    simp only [g]
    rw [← mul_div_assoc, div_lt_one (hrad x hx i)]
    exact hlt i
  rcases le_max_iff.1 (hmle x hmem) with h | h <;> nlinarith [key 0, key 1]

end FlatSheets

namespace GroupExample

variable {A : Type} [AddCommGroup A] {K : Cell}

/-- Stretching keeps the element. -/
theorem IsNatural.squareValue_shrink {δ : Family A K} (h : IsNatural δ) (D : FlatSheets K) {κ : ℝ}
    (hκ : 1 ≤ κ) : squareValue δ (D.shrink hκ) = squareValue δ D := by
  rw [FlatSheets.shrink, ← h.squareValue_eq]
  refine squareValue_congr δ rfl ?_ (fun x hx => funext fun i => ?_) (fun x _ => ?_) fun x _ => ?_
  · ext x
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun i => ?_⟩⟩
    obtain ⟨q, hq⟩ := D.exists_inGap hx
    simpa [FlatSheets.factor] using hq.inGap_iff.1 hq i
  · simp [FlatSheets.shrinkFamily, FlatFamily.atTime, FlatSheets.shrinkMap, FlatSheets.factor]
  · simp [FlatSheets.shrinkFamily, FlatFamily.atTime, FlatSheets.slideHeight]
  · funext s
    simp [FlatSheets.shrinkFamily, FlatFamily.atTime, FlatSheets.factor, blockMatrix_one]

end GroupExample

end HigherFusion

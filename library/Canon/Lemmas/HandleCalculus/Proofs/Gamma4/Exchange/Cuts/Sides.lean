/-
The sides of cuts in the slab of two saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Restrict
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CutSides
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Circles
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Divide

/-!
# Sides of cuts in the slab

A thin cut in the slab outside the inner heights leaves the core on one of its sides. The zeros
of the slab function over the base of the core and over a loop are on the same side, away from
the wall of the cut. So the ball on that side is given in the inner part of the slab by the model
of a plane function agreeing with the old one there.

## Main definitions and results

* `HandleCalculus.Gamma4.SaddlePair.IsCutAt`, `exists_cutAt`
* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.mem_upper_of_core`
* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.exists_piece`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove capBelow cutBox)

/-- A connected part of the boundary off the middle of the wall is on the side it meets. -/
theorem Cut.Sides.subset_upper {c : Cut} {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ : ℝ}
    (hs : c.Sides B B₁ B₂ κ P Q) {S : Set (ℂ × ℝ)} (hS : IsPreconnected S)
    (hsub : S ⊆ frontier B) (hmid : Disjoint S (c.wall (Icc (-2) 2))) (hne : (S ∩ P).Nonempty) :
    S ⊆ P := by
  refine (Cut.subset_or_subset_of_isClosed hS hs.isCompact_upper.isClosed
    hs.isCompact_lower.isClosed hs.disjoint fun p hp => ?_).resolve_right fun h => ?_
  · rcases hs.frontier_eq.subset (hsub hp) with (h | h) | h
    exacts [.inl h, absurd h (disjoint_left.1 hmid hp), .inr h]
  · obtain ⟨p, hpS, hpP⟩ := hne
    exact disjoint_left.1 hs.disjoint hpP (h hpS)

namespace SaddlePair

variable (X : SaddlePair)

/-- A cut at relative height `a`, thin against the unit of the slab. -/
structure IsCutAt (c : Cut) (a : ℝ) : Prop where
  height_eq : c.height = X.level + a * X.unit
  scale_le : |c.scale / X.unit| ≤ 1 / 100

/-- The point over `v` at relative height `t`. -/
def point (v : ℂ) (t : ℝ) : ℂ × ℝ :=
  (v, X.level + X.unit * t)

/-- Its relative height. -/
@[simp] theorem relHeight_point (v : ℂ) (t : ℝ) : X.relHeight (X.point v t) = t := by
  simp [point, relHeight, X.unit_ne_zero]

/-- A point is the one at its relative height over its shadow. -/
theorem point_relHeight (p : ℂ × ℝ) : X.point p.1 (X.relHeight p) = p := by
  simp [point, relHeight, mul_div_cancel₀ _ X.unit_ne_zero]

variable {X} {c : Cut} {a h : ℝ} {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ : ℝ}

namespace IsCutAt

/-- The same cut from the other side. -/
theorem flip (hc : X.IsCutAt c a) : X.IsCutAt c.flip a :=
  ⟨hc.height_eq, by simpa [Cut.flip, neg_div, abs_neg] using hc.scale_le⟩

/-- Heights in the chart of the cut. -/
theorem relHeight_map (hc : X.IsCutAt c a) (w : ℂ × ℝ) :
    X.relHeight (c.map w) = a + c.scale / X.unit * w.2 := by
  have := X.unit_ne_zero
  simp only [relHeight, Cut.map_apply, hc.height_eq]
  field_simp
  ring

/-- The box of the cut is near the level. -/
theorem le_abs_relHeight (hc : X.IsCutAt c a) {w : ℂ × ℝ} (hw : |w.2| ≤ 5) :
    |a| - 1 / 20 ≤ |X.relHeight (c.map w)| := by
  have h1 : |c.scale / X.unit * w.2| ≤ 1 / 20 := by
    rw [abs_mul]
    nlinarith [hc.scale_le, abs_nonneg (c.scale / X.unit), abs_nonneg w.2]
  have h2 := abs_sub_abs_le_abs_sub a (X.relHeight (c.map w))
  rw [hc.relHeight_map, sub_add_cancel_left, abs_neg] at h2
  rw [hc.relHeight_map]
  linarith

end IsCutAt

/-- **Cuts in the slab**, turned upwards and as thin as wanted. -/
theorem exists_cutAt (X : SaddlePair) {A : Finset ℝ} (hB : IsBall B) (hs : IsStraight A B)
    (ha : X.level + a * X.unit ∈ A) {ψ : ℂ ≃ₘ[ℝ] ℂ} {K' : Set ℂ} (hK' : IsClosed K')
    (hd : Disjoint K' (ψ '' closedBall 0 1))
    (hslice : {x : ℂ | ((x, X.level + a * X.unit) : ℂ × ℝ) ∈ frontier B} = ψ '' sphere 0 1 ∪ K')
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : Cut) (κ : ℝ) (B₁ B₂ P Q : Set (ℂ × ℝ)), c.IsAt A ∧ X.IsCutAt c a ∧
      0 < c.scale / X.unit ∧ c.scale / X.unit < δ ∧
      (c.chart '' closedBall 0 1 = ψ '' closedBall 0 1 ∧ c.chart '' sphere 0 1 = ψ '' sphere 0 1 ∧
        c.chart '' ball 0 1 = ψ '' ball 0 1) ∧ c.Sides B B₁ B₂ κ P Q := by
  have hu := abs_pos.2 X.unit_ne_zero
  obtain ⟨c, κ, hc, hch, rfl, hsc, hκ, hbox⟩ := hs.exists_cut (a := X.level + a * X.unit) ha hK' hd
    hslice (δ := min δ (1 / 100) * |X.unit|) (mul_pos (lt_min hδ (by norm_num)) hu)
  have hsc' : |c.scale / X.unit| < min δ (1 / 100) := by rwa [abs_div, div_lt_iff₀ hu]
  obtain ⟨B₁, B₂, hdiv⟩ := Cut.exists_divides hB hκ hbox
  have hat : X.IsCutAt c a := ⟨hch, (hsc'.trans_le (min_le_right _ _)).le⟩
  rcases (div_ne_zero c.scale_ne_zero X.unit_ne_zero).lt_or_gt with h | h
  · obtain ⟨κ', P, Q, hsd⟩ := hdiv.flip.exists_sides
    have hconj : ∀ {S : Set ℂ}, Cut.conjPlane '' S = S →
        c.flip.chart '' S = c.chart '' S := fun hS => by
      show (Cut.conjPlane.trans c.chart) '' _ = _
      rw [Diffeomorph.coe_trans, image_comp, hS]
    have hinv : ∀ {S : Set ℂ}, (∀ x, starRingEnd ℂ x ∈ S ↔ x ∈ S) → Cut.conjPlane '' S = S :=
      fun {S} hS => Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ (hS y).2 hy,
        fun hx => ⟨starRingEnd ℂ x, (hS x).2 hx, Complex.conj_conj x⟩⟩
    refine ⟨c.flip, κ', _, _, P, Q, ?_, hat.flip, ?_, ?_,
      ⟨hconj (hinv (by simp)), hconj (hinv (by simp)), hconj (hinv (by simp))⟩, hsd⟩
    · exact ⟨hc.1, fun b hb hne => by simpa [Cut.flip] using hc.2 b hb hne⟩
    · simpa [Cut.flip, neg_div] using h
    · rw [abs_of_neg h] at hsc'
      simpa [Cut.flip, neg_div] using hsc'.trans_le (min_le_left _ _)
  · obtain ⟨κ', P, Q, hsd⟩ := hdiv.exists_sides
    exact ⟨c, κ', B₁, B₂, P, Q, hc, hat, h,
      (le_abs_self _).trans_lt (hsc'.trans_le (min_le_left _ _)), ⟨rfl, rfl, rfl⟩, hsd⟩

/-- Where the weights are full the slab function is the section over the slab. -/
theorem slabFun_point_of_two_le {t : ℝ} (ht : 2 ≤ t) (v : ℂ) :
    X.slabFun (3 / 2) (-(3 / 2)) (X.point v t) = X.side * X.sectionFun (1 / 100) (-(1 / 100)) v :=
        by
  rw [slabFun, relHeight_point, saddleWeight_of_ge (by linarith), saddleWeight_of_ge (by linarith)]
  rfl

/-- A connected set of heights gives a connected segment over a point. -/
theorem isPreconnected_point (v : ℂ) (I : Set ℝ) (hI : IsPreconnected I) :
    IsPreconnected (X.point v '' I) :=
  hI.image _ (by unfold point; fun_prop)

namespace IsSlabBall

/-- The slice above the boxes. -/
theorem slice_eq (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (ha : 2 ≤ a) (hah : a < h) :
    {x : ℂ | ((x, X.level + a * X.unit) : ℂ × ℝ) ∈ frontier B} =
      {v | X.sectionFun (1 / 100) (-(1 / 100)) v = 0} := by
  ext v
  rw [mem_ofPred_eq, mem_ofPred_eq, mul_comm a]
  show X.point v a ∈ _ ↔ _
  rw [hB.mem_frontier_iff (by rw [relHeight_point, abs_of_nonneg (by linarith)]; exact hah),
    slabFun_point_of_two_le ha, mul_eq_zero, or_iff_right X.side_ne_zero]

/-- The core lies on the boundary. -/
theorem core_subset (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hh : 5 / 2 < h) :
    X.core ⊆ frontier B :=
  fun _ hp => (hB.mem_frontier_iff (hp.1.trans_lt hh)).2 hp.2.1

/-- **The core is on one side of a cut outside the inner heights.** -/
theorem core_subset_or (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hh : 5 / 2 < h)
    (hconn : X.chart 1 0 ∈ X.nodeComponent) (hc : X.IsCutAt c a) (ha : 11 / 4 ≤ |a|)
    (hs : c.Sides B B₁ B₂ κ P Q) : X.core ⊆ P ∨ X.core ⊆ Q := by
  refine Cut.subset_or_subset_of_isClosed (X.isPreconnected_core hconn)
    hs.isCompact_upper.isClosed hs.isCompact_lower.isClosed hs.disjoint fun p hp => ?_
  rcases hs.frontier_eq.subset (hB.core_subset hh hp) with (h' | h') | h'
  · exact .inl h'
  · obtain ⟨w, hw, rfl⟩ := h'
    have := hc.le_abs_relHeight (w := w) (abs_le.2 ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
    linarith [hp.1]
  · exact .inr h'

/-- The point of a loop on the left branch is in the core. -/
theorem left_mem_core {ψ : ℂ ≃ₘ[ℝ] ℂ} (hL : X.IsLoop ψ) :
    X.point (X.chart 0 ((-(1 / 10) : ℝ) : ℂ)) 2 ∈ X.core := by
  refine X.mem_core_of_mem_box (i := 0) (by rw [relHeight_point]; norm_num) ?_
    ⟨_, mem_closedBall_zero_iff.2 (by rw [Complex.norm_real]; norm_num), rfl⟩
  rw [slabFun_point_of_two_le le_rfl, hL.sectionFun_eq_zero _ hL.left_mem, mul_zero]

/-- **The band over the core's base and over a loop is on the core's side.** -/
theorem mem_upper_of_core (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hh : 5 / 2 < h)
    (hc : X.IsCutAt c a) (ha : 29 / 10 ≤ |a|) (hs : c.Sides B B₁ B₂ κ P Q) (hcore : X.core ⊆ P)
    {ψ : ℂ ≃ₘ[ℝ] ℂ} (hL : X.IsLoop ψ) {p : ℂ × ℝ} (hp : |X.relHeight p| < h)
    (h0 : X.slabFun (3 / 2) (-(3 / 2)) p = 0) (hbase : p.1 ∈ X.coreBase ∪ ψ '' sphere 0 1)
    (hmid : p.1 ∉ c.chart '' sphere 0 1 ∨ |X.relHeight p| ≤ 14 / 5) : p ∈ P := by
  set ζ := X.relHeight p with hζ
  have hfar : ∀ q ∈ c.wall (Icc (-2) 2), q.1 ∈ c.chart '' sphere 0 1 ∧
      14 / 5 < |X.relHeight q| := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨w.1, mem_sphere_zero_iff_norm.2 hw.1, rfl⟩, ?_⟩
    have := hc.le_abs_relHeight (w := w) (abs_le.2 ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
    linarith
  -- a segment of zeros over the point, ending at an inner height in `P`
  have hseg : ∀ t : ℝ, |t| ≤ 5 / 2 → (∀ u ∈ uIcc t ζ, X.slabFun (3 / 2) (-(3 / 2)) (X.point p.1 u)
      = 0) →
      X.point p.1 t ∈ P → p ∈ P := fun t ht hzero htP => by
    have habs : ∀ u ∈ uIcc t ζ, |u| ≤ max (5 / 2) |ζ| := fun u hu => by
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (abs_le_max_abs_abs h1 h2).trans (max_le_max ht le_rfl)
      · exact (abs_le_max_abs_abs h1 h2).trans (max_le (le_max_right _ _) (ht.trans (le_max_left _
          _)))
    refine hs.subset_upper (isPreconnected_point p.1 _ isPreconnected_uIcc) ?_ ?_
      ⟨_, mem_image_of_mem _ left_mem_uIcc, htP⟩ ⟨ζ, right_mem_uIcc, X.point_relHeight p⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact (hB.mem_frontier_iff (by
        rw [relHeight_point]
        exact (habs u hu).trans_lt (max_lt hh hp))).2 (hzero u hu)
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ hw
      obtain ⟨h1, h2⟩ := hfar _ hw
      rw [relHeight_point] at h2
      rcases hmid with h | h
      · exact h h1
      · linarith [(habs u hu).trans (max_le (by norm_num : (5 / 2 : ℝ) ≤ 14 / 5) h)]
  by_cases hb : p.1 ∈ X.coreBase
  · rcases le_or_gt |ζ| (5 / 2) with hle | hgt
    · exact hcore ⟨hle, h0, hb⟩
    have key : ∀ t : ℝ, |t| = 5 / 2 → (∀ u ∈ uIcc t ζ,
        saddleWeight (u - 3 / 2) = saddleWeight (ζ - 3 / 2) ∧
        saddleWeight (u - -(3 / 2)) = saddleWeight (ζ - -(3 / 2))) → p ∈ P := fun t ht hW => by
      have hz : ∀ u ∈ uIcc t ζ, X.slabFun (3 / 2) (-(3 / 2)) (X.point p.1 u) = 0 := fun u hu => by
        rw [← h0]
        simp only [slabFun, relHeight_point, (hW u hu).1, (hW u hu).2]
        rfl
      refine hseg t ht.le hz (hcore ⟨(relHeight_point X _ _).symm ▸ ht.le, hz t left_mem_uIcc, hb⟩)
    rcases lt_abs.1 hgt with hpos | hneg
    · refine key (5 / 2) (by norm_num) fun u hu => ?_
      rw [uIcc_of_le hpos.le] at hu
      constructor <;> rw [saddleWeight_of_ge (by linarith [hu.1]), saddleWeight_of_ge (by linarith)]
    · refine key (-(5 / 2)) (by norm_num) fun u hu => ?_
      rw [uIcc_of_ge (by linarith)] at hu
      constructor <;> rw [saddleWeight_of_le (by linarith [hu.2]), saddleWeight_of_le (by linarith)]
  · have hv : p.1 ∈ ψ '' sphere 0 1 := hbase.resolve_left hb
    have hoff : ∀ i, p.1 ∉ X.chart i '' ball 0 1 := fun i hi => hb (.inr (mem_iUnion.2
      ⟨i, image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)) hi⟩))
    have hz : ∀ u, X.slabFun (3 / 2) (-(3 / 2)) (X.point p.1 u) = 0 := fun u => by
      rw [← h0, point, X.slabFun_eq_planeFun hoff]
      exact (X.slabFun_eq_planeFun hoff _ _ p.2).symm
    refine hseg 2 (by norm_num) (fun u _ => hz u) ?_
    refine hs.subset_upper ((((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
      (0 : ℂ) zero_le_one).image _ ψ.continuous.continuousOn).isPreconnected).image
      (fun v => X.point v 2) (by unfold point; fun_prop)) ?_ ?_
      ⟨_, ⟨_, hL.left_mem, rfl⟩, hcore (left_mem_core hL)⟩ ⟨p.1, hv, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (hB.mem_frontier_iff (by rw [relHeight_point]; norm_num; linarith)).2
        (by rw [slabFun_point_of_two_le le_rfl, hL.sectionFun_eq_zero v hv, mul_zero])
    · refine disjoint_left.2 ?_
      rintro _ ⟨v, -, rfl⟩ hw
      have := (hfar _ hw).2
      rw [relHeight_point] at this
      norm_num at this

/-- **The model of the ball on the core's side.** -/
theorem exists_piece (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B)
    (hconn : X.chart 1 0 ∈ X.nodeComponent) (hs : c.Sides B B₁ B₂ κ P Q) (hcore : X.core ⊆ P)
    {m : ℝ} (hm : 5 / 2 < m) (hmh : m < h)
    (hfar : ∀ w : ℂ × ℝ, w.2 ∈ Icc 1 2 → m < |X.relHeight (c.map w)|) {D : Set ℂ}
    (hDc : IsCompact D) (hD : IsPreconnected D) (hmeet : (D ∩ X.coreBase).Nonempty)
    (hDP : ∀ p, |X.relHeight p| ≤ m → p.1 ∈ D → p ∈ frontier B → p ∈ P) :
    ∃ Y : SaddlePair, Y.level = X.level ∧ Y.unit = X.unit ∧ Y.chart = X.chart ∧
      Y.factor = X.factor ∧ Y.chart 1 0 ∈ Y.nodeComponent ∧
      (∀ v ∈ D ∪ X.coreBase, Y.planeFun v = X.planeFun v) ∧
      ∀ p, |X.relHeight p| < m → (p ∈ B₂ ↔ Y.slabFun (3 / 2) (-(3 / 2)) p ≤ 0) := by
  have hcap : ∀ p ∈ c.map '' capBelow 2, m < |X.relHeight p| := by
    rintro _ ⟨w, hw, rfl⟩
    have hb := (Canon.Alexander.mem_capBelow_bounds hw).1
    norm_num at hb
    exact hfar w hb
  have hT : ∀ p, |X.relHeight p| ≤ m → p ∈ c.wall (Icc (-2) 2) ∪ Q → p ∉ P := by
    rintro p hp (hw | hq) hP
    · obtain ⟨w, hw, rfl⟩ := hw
      obtain ⟨w', hw', e⟩ := hs.upper_inter_box.subset ⟨hP, Cut.wall_subset_box hs.pos.le
        (Icc_subset_Icc (by norm_num) (by norm_num)) ⟨w, hw, rfl⟩⟩
      rw [c.map.injective e] at hw'
      linarith [hfar w ⟨by linarith [hw'.2.1], hw.2.2⟩]
    · exact disjoint_left.1 hs.disjoint hP hq
  refine exists_restrict hconn hm hs.isBall₂ (T := c.wall (Icc (-2) 2) ∪ Q)
    (((Gamma4.isCompact_cylinder (-2) 2).image c.map.continuous).union hs.isCompact_lower)
    (fun p hp => ?_) (fun p hp hpT hpf => ?_)
    (fun p hp => hs.frontier_eq₂ ▸ .inl (hcore hp)) hDc hD hmeet fun p hp hpD hpT => ?_
  · rw [← hB.mem_frontier_iff (hp.trans_lt hmh), hs.frontier_eq₂, hs.frontier_eq]
    constructor
    · rintro ((h' | h') | h')
      exacts [.inl (.inl h'), .inr (.inl h'), .inr (.inr h')]
    · rintro ((h' | h') | (h' | h'))
      exacts [.inl (.inl h'), absurd (hcap p h') (not_lt.2 hp), .inl (.inr h'), .inr h']
  · rcases (hs.frontier_eq₂ ▸ hpf : p ∈ P ∪ c.map '' capBelow 2) with h' | h'
    exacts [hT p hp hpT h', absurd (hcap p h') (not_lt.2 hp)]
  · refine hT p hp hpT (hDP p hp hpD ?_)
    rw [hs.frontier_eq]
    exact hpT.elim (fun h' => .inl (.inr h')) .inr

end IsSlabBall

/-- Models with equal charts, multiples and plane functions at a point have equal sections there. -/
theorem sectionFun_eq_of_planeFun {Y : SaddlePair} (hc : Y.chart = X.chart)
    (hf : Y.factor = X.factor) {v : ℂ} (hv : Y.planeFun v = X.planeFun v) (s t : ℝ) :
    Y.sectionFun s t v = X.sectionFun s t v := by
  simp [sectionFun, hc, hf, hv]

/-- Loops pass to models agreeing on them. -/
theorem IsLoop.of_eqOn {Y : SaddlePair} {ψ : ℂ ≃ₘ[ℝ] ℂ} (hL : X.IsLoop ψ) (hc : Y.chart = X.chart)
    (hf : Y.factor = X.factor) (hv : ∀ v ∈ ψ '' sphere 0 1, Y.planeFun v = X.planeFun v) :
    Y.IsLoop ψ where
  sectionFun_eq_zero v hm := by
    rw [sectionFun_eq_of_planeFun hc hf (hv v hm)]
    exact hL.sectionFun_eq_zero v hm
  left_mem := hc ▸ hL.left_mem
  right_notMem := hc ▸ hL.right_notMem
  disjoint_box := hc ▸ hL.disjoint_box

end SaddlePair

end HandleCalculus.Gamma4

end

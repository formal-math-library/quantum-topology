/-
The side of a cut at a loop which holds the core is a capped ball.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel.Loop
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Capped
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cuts.Sides
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Neck

/-!
# Capped pieces

A slab ball cut at relative height three along a loop whose disc carries nothing of the section
falls into a side with the core and one without.  The former is a capped ball for a model with
the same charts: below the cap it is given by the restricted model, over the disc the cap is all
of its boundary.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.core_subset_lower`
* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.exists_isCappedBall`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove cutBox capProfile)

/-- In the chart of a cut the lower ball has, near the neck, the boundary where the gap vanishes. -/
theorem Cut.Sides.mem_frontier_iff_capGap {c : Cut} {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ : ℝ}
    (hs : c.Sides B B₁ B₂ κ P Q) {p : ℂ × ℝ} (hp : p ∈ neckRegion κ) :
    c.map p ∈ frontier B₁ ↔ capGap p = 0 := by
  rw [hs.frontier_eq₁]
  constructor
  · rintro (hq | ⟨q, hq, e⟩)
    · obtain ⟨q, ⟨h1, -, h2⟩, e⟩ := hs.lower_inter_box.subset
        ⟨hq, p, ⟨ball_subset_closedBall hp.1, by linarith [hp.2.1], hp.2.2.le⟩, rfl⟩
      obtain rfl := c.map.injective e
      simp [capGap, h1, Canon.Alexander.capProfile_of_nonpos (by linarith : q.2 + 2 ≤ 0)]
    · obtain rfl := c.map.injective e
      rw [capGap, hq.2, sub_neg_eq_add, sub_self]
  · intro he
    rw [capGap, sub_eq_zero] at he
    rcases le_or_gt p.2 (-2) with h2 | h2
    · rw [Canon.Alexander.capProfile_of_nonpos (by linarith),
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at he
      exact .inl (hs.lower_inter_box.ge ⟨p, ⟨he, by linarith [hp.2.1], h2⟩, rfl⟩).1
    · exact .inr ⟨p, ⟨h2.le, by rw [he, sub_neg_eq_add]⟩, rfl⟩

/-- Near the neck the lower ball lies on the two sides of the cap in opposite ways. -/
theorem Cut.Sides.neck_cases {c : Cut} {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ : ℝ}
    (hs : c.Sides B B₁ B₂ κ P Q) :
    (∀ p ∈ neckRegion κ, capGap p < 0 → (c.map p ∈ B₁ ↔ c.map (0, -5 / 2) ∈ B₁)) ∧
      ∀ p ∈ neckRegion κ, 0 < capGap p → (c.map p ∈ B₁ ↔ c.map (0, -5 / 2) ∉ B₁) := by
  have hκ := hs.pos
  have hneg : ∀ p ∈ neckRegion κ, capGap p < 0 → (c.map p ∈ B₁ ↔ c.map (0, -5 / 2) ∈ B₁) := by
    intro p hp hp'
    have hbase : ((0 : ℂ), (-5 / 2 : ℝ)) ∈ {q | q ∈ neckRegion κ ∧ capGap q < 0} := by
      refine ⟨⟨mem_ball_zero_iff.2 (by simp; linarith), by norm_num, by norm_num⟩, ?_⟩
      simp [capGap, Canon.Alexander.capProfile_of_nonpos (by norm_num : (-5 / 2 : ℝ) + 2 ≤ 0)]
    rcases hs.isBall₁.subset_interior_or_compl
      ((isPreconnected_capGap_neg κ).image _ c.map.continuous.continuousOn)
      (disjoint_left.2 (by
        rintro _ ⟨q, hq, rfl⟩ hf
        exact hq.2.ne ((hs.mem_frontier_iff_capGap hq.1).1 hf))) with h | h
    · exact iff_of_true (interior_subset (h ⟨p, ⟨hp, hp'⟩, rfl⟩))
        (interior_subset (h ⟨_, hbase, rfl⟩))
    · exact iff_of_false (h ⟨p, ⟨hp, hp'⟩, rfl⟩) (h ⟨_, hbase, rfl⟩)
  refine ⟨hneg, fun p hp hp' => ?_⟩
  have hpos : ∀ q ∈ neckRegion κ, 0 < capGap q → (c.map q ∈ B₁ ↔ c.map p ∈ B₁) := by
    intro q hq hq'
    rcases hs.isBall₁.subset_interior_or_compl
      ((isPreconnected_capGap_pos hκ).image _ c.map.continuous.continuousOn)
      (disjoint_left.2 (by
        rintro _ ⟨r, hr, rfl⟩ hf
        exact hr.2.ne' ((hs.mem_frontier_iff_capGap hr.1).1 hf))) with h | h
    · exact iff_of_true (interior_subset (h ⟨q, ⟨hq, hq'⟩, rfl⟩))
        (interior_subset (h ⟨p, ⟨hp, hp'⟩, rfl⟩))
    · exact iff_of_false (h ⟨q, ⟨hq, hq'⟩, rfl⟩) (h ⟨p, ⟨hp, hp'⟩, rfl⟩)
  -- the apex is a point of the boundary
  have hnbhd : c.map '' neckRegion κ ∈ 𝓝 (c.map (0, -1)) :=
    (c.map.toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_Ioo)).mem_nhds
      ⟨_, ⟨mem_ball_zero_iff.2 (by simp; linarith), by norm_num, by norm_num⟩, rfl⟩
  have htop : c.map (0, -1) ∈ frontier B₁ :=
    (hs.mem_frontier_iff_capGap
      ⟨mem_ball_zero_iff.2 (by simp; linarith), by norm_num, by norm_num⟩).2
      (by rw [capGap, Canon.Alexander.capProfile_eq_mul]; norm_num)
  constructor
  · intro hin hbase
    refine htop.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset hnbhd ?_))
    rintro _ ⟨q, hq, rfl⟩
    rcases lt_trichotomy (capGap q) 0 with hg | hg | hg
    · exact (hneg q hq hg).2 hbase
    · exact hs.isBall₁.frontier_subset ((hs.mem_frontier_iff_capGap hq).2 hg)
    · exact (hpos q hq hg).2 hin
  · intro hbase
    by_contra hout
    obtain ⟨_, ⟨q, hq, rfl⟩, hqi⟩ := mem_closure_iff_nhds.1
      (hs.isBall₁.frontier_subset_closure_interior htop) _ hnbhd
    rcases lt_trichotomy (capGap q) 0 with hg | hg | hg
    · exact hbase ((hneg q hq hg).1 (interior_subset hqi))
    · exact ((hs.mem_frontier_iff_capGap hq).2 hg).2 hqi
    · exact hout ((hpos q hq hg).1 (interior_subset hqi))

namespace SaddlePair

variable {X : SaddlePair} {c : Cut} {h : ℝ} {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ : ℝ}

/-- Beyond the boxes the slab function does not change with the height. -/
theorem slabFun_point_eq (X : SaddlePair) (v : ℂ) {t u : ℝ}
    (h : 2 ≤ t ∧ 2 ≤ u ∨ t ≤ -2 ∧ u ≤ -2) :
    X.slabFun (3 / 2) (-(3 / 2)) (X.point v t) = X.slabFun (3 / 2) (-(3 / 2)) (X.point v u) := by
  rcases h with ⟨ht, hu⟩ | ⟨ht, hu⟩
  · rw [slabFun_point_of_two_le ht, slabFun_point_of_two_le hu]
  · simp only [slabFun, relHeight_point]
    rw [saddleWeight_of_le (by linarith : t - 3 / 2 ≤ -1 / 2),
      saddleWeight_of_le (by linarith : u - 3 / 2 ≤ -1 / 2),
      saddleWeight_of_le (by linarith : t - -(3 / 2) ≤ -1 / 2),
      saddleWeight_of_le (by linarith : u - -(3 / 2) ≤ -1 / 2)]
    rfl

/-- A point over a point of the chart of the cut. -/
theorem IsCutAt.map_eq_point {a : ℝ} (hc : X.IsCutAt c a) (w : ℂ × ℝ) :
    c.map w = X.point (c.chart w.1) (a + c.scale / X.unit * w.2) := by
  conv_lhs => rw [← X.point_relHeight (c.map w), hc.relHeight_map]
  rfl

/-- **The core lies below a cut at a loop above it.** -/
theorem IsSlabBall.core_subset_lower (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hh : 7 / 2 < h)
    (hconn : X.chart 1 0 ∈ X.nodeComponent) (hc : X.IsCutAt c 3) (hsgn : 0 < c.scale / X.unit)
    (hL : X.IsLoop c.chart) (hs : c.Sides B B₁ B₂ κ P Q) : X.core ⊆ Q := by
  obtain ⟨w₀, hw₀, hw₀v⟩ := hL.left_mem
  set v := X.chart 0 ((-(1 / 10) : ℝ) : ℂ)
  set σ := c.scale / X.unit
  have hσ : σ ≤ 1 / 100 := (le_abs_self _).trans hc.scale_le
  refine (hB.core_subset_or (by linarith) hconn hc (by norm_num) hs).resolve_left fun hcore => ?_
  have hsub : X.point v '' Icc 2 (3 - 3 * σ) ⊆ Q := by
    refine hs.flip.subset_upper (isPreconnected_point v _ isPreconnected_Icc) ?_ ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      refine (hB.mem_frontier_iff ?_).2 ?_
      · rw [relHeight_point, abs_of_nonneg (by linarith [hu.1])]
        linarith [hu.2]
      · rw [slabFun_point_of_two_le hu.1, hL.sectionFun_eq_zero v hL.left_mem, mul_zero]
    · rw [Cut.wall_flip]
      refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨w, ⟨-, hw⟩, e⟩
      simp only [Set.mem_preimage, Set.mem_Icc] at hw
      have := congrArg X.relHeight e
      rw [hc.relHeight_map, relHeight_point] at this
      nlinarith [hu.2]
    · refine ⟨_, ⟨3 - 3 * σ, right_mem_Icc.2 (by linarith), rfl⟩, ?_⟩
      rw [show X.point v (3 - 3 * σ) = c.map (w₀, -3) by
        rw [hc.map_eq_point, show c.chart (w₀, (-3 : ℝ)).1 = v from hw₀v]
        congr 1
        ring]
      exact (hs.lower_inter_box.ge ⟨_, ⟨mem_sphere_zero_iff_norm.1 hw₀, by norm_num, by norm_num⟩,
        rfl⟩).1
  exact disjoint_left.1 hs.disjoint (hcore (left_mem_core hL))
    (hsub ⟨2, left_mem_Icc.2 (by linarith), rfl⟩)

/-- **The side with the core of a cut at an empty loop is a capped ball.** -/
theorem IsSlabBall.exists_isCappedBall (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hh : 7 / 2 < h)
    (hconn : X.chart 1 0 ∈ X.nodeComponent) (hc : X.IsCutAt c 3) (hsgn : 0 < c.scale / X.unit)
    (hL : X.IsLoop c.chart)
    (hempty : ∀ v ∈ c.chart '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0)
    (hs : c.Sides B B₁ B₂ κ P Q) :
    X.core ⊆ Q ∧ ∃ Y : SaddlePair, Y.level = X.level ∧ Y.unit = X.unit ∧ Y.chart = X.chart ∧
      Y.IsLoop c.chart ∧
      (∀ v ∈ c.chart '' ball 0 1, Y.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0) ∧
      Y.IsCappedBall (3 / 2) (-(3 / 2)) c B₁ := by
  have hQ := hB.core_subset_lower hh hconn hc hsgn hL hs
  refine ⟨hQ, ?_⟩
  set σ := c.scale / X.unit with hσdef
  have hσ : σ ≤ 1 / 100 := (le_abs_self _).trans hc.scale_le
  have hscale : c.flip.scale / X.unit = -σ := by simp [Cut.flip, hσdef, neg_div]
  have hfar : ∀ w : ℂ × ℝ, w.2 ∈ Icc 1 2 → 14 / 5 < |X.relHeight (c.flip.map w)| := fun w hw => by
    rw [hc.flip.relHeight_map, hscale]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith [hw.1, hw.2]
  have hmeet : (c.chart '' closedBall 0 1 ∩ X.coreBase).Nonempty :=
    ⟨_, image_mono sphere_subset_closedBall hL.left_mem, .inr (mem_iUnion.2
      ⟨0, _, mem_closedBall_zero_iff.2 (by rw [Complex.norm_real]; norm_num), rfl⟩)⟩
  -- over the disc nothing is on the other side
  have hDQ : ∀ p, |X.relHeight p| ≤ 14 / 5 → p.1 ∈ c.chart '' closedBall 0 1 → p ∈ frontier B →
      p ∈ Q := fun p hp hv hpf => by
    have h0 := (hB.mem_frontier_iff (hp.trans_lt (by linarith))).1 hpf
    refine hB.mem_upper_of_core (by linarith) hc.flip (by norm_num) hs.flip hQ hL (by linarith) h0
      ?_ (.inr hp)
    obtain ⟨w, hw, hwp⟩ := hv
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
    · by_contra hn
      have hoff : ∀ i, p.1 ∉ X.chart i '' ball 0 1 := fun i hi => hn (.inl (.inr (mem_iUnion.2
        ⟨i, image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))
          hi⟩)))
      refine hempty p.1 ⟨w, mem_ball_zero_iff.2 hlt, hwp⟩ ?_
      have e := X.slabFun_eq_planeFun hoff (3 / 2) (-(3 / 2)) p.2
      have e' := X.slabFun_eq_planeFun hoff (3 / 2) (-(3 / 2)) (X.level + X.unit * 2)
      rw [h0] at e
      rw [← e] at e'
      rw [show (p.1, X.level + X.unit * 2) = X.point p.1 2 from rfl,
        slabFun_point_of_two_le le_rfl] at e'
      exact (mul_eq_zero.1 e').resolve_left X.side_ne_zero
    · exact .inr ⟨w, mem_sphere_zero_iff_norm.2 heq, hwp⟩
  obtain ⟨Y, hYl, hYu, hYc, hYf, -, hYeq, hYmem⟩ := hB.exists_piece hconn hs.flip hQ
    (by norm_num : (5 / 2 : ℝ) < 14 / 5) (by linarith) hfar
    ((isCompact_closedBall _ _).image c.chart.continuous)
    ((convex_closedBall _ _).isPreconnected.image _ c.chart.continuous.continuousOn) hmeet hDQ
  have hrel : ∀ p, Y.relHeight p = X.relHeight p := fun p => by simp [relHeight, hYl, hYu]
  have hpt : ∀ v t, Y.point v t = X.point v t := fun v t => by simp [point, hYl, hYu]
  have hYL : Y.IsLoop c.chart := hL.of_eqOn hYc hYf fun v hv =>
    hYeq v (.inl (image_mono sphere_subset_closedBall hv))
  have hYe : ∀ v ∈ c.chart '' ball 0 1, Y.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0 := fun v hv => by
    rw [sectionFun_eq_of_planeFun hYc hYf (hYeq v (.inl (image_mono ball_subset_closedBall hv)))]
    exact hempty v hv
  have hsphere : ∀ v, v ∈ c.chart '' closedBall 0 1 →
      X.sectionFun (1 / 100) (-(1 / 100)) v = 0 → v ∈ c.chart '' sphere 0 1 := by
    rintro _ ⟨w, hw, rfl⟩ h0
    exact ⟨w, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hw).lt_or_eq.resolve_left
      fun hlt => hempty _ ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩ h0), rfl⟩
  -- away from the column of the cap the ball is given by the model
  have hoff : ∀ p, |X.relHeight p| ≤ 7 / 2 →
      ¬(‖(c.map.symm p).1‖ ≤ 1 ∧ -2 ≤ (c.map.symm p).2) →
      (p ∈ B₁ ↔ Y.slabFun (3 / 2) (-(3 / 2)) p ≤ 0) := by
    intro p hp hcol
    rcases lt_or_ge |X.relHeight p| (14 / 5) with hlt | hge
    · exact hYmem p hlt
    set ζ := X.relHeight p with hζ
    obtain ⟨t, htt, hrange, hside⟩ : ∃ t : ℝ, |t| < 14 / 5 ∧
        (∀ u ∈ uIcc t ζ, |u| ≤ 7 / 2 ∧ (2 ≤ t ∧ 2 ≤ u ∨ t ≤ -2 ∧ u ≤ -2)) ∧
        ∀ u ∈ uIcc t ζ, 3 - 2 * σ ≤ u → u ≤ ζ := by
      obtain ⟨h1, h2⟩ := abs_le.1 hp
      rcases le_abs.1 hge with hg | hg
      · refine ⟨11 / 4, by norm_num, fun u hu => ?_, fun u hu _ => ?_⟩ <;>
          rw [uIcc_of_le (by linarith)] at hu
        · exact ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
            .inl ⟨by norm_num, by linarith [hu.1]⟩⟩
        · exact hu.2
      · refine ⟨-(11 / 4), by norm_num, fun u hu => ?_, fun u hu h => ?_⟩ <;>
          rw [uIcc_of_ge (by linarith)] at hu
        · exact ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
            .inr ⟨by norm_num, by linarith [hu.2]⟩⟩
        · linarith [hu.2]
    set S := X.point p.1 '' uIcc t ζ
    have hSc : IsPreconnected S := isPreconnected_point p.1 _ isPreconnected_uIcc
    have hpS : p ∈ S := ⟨ζ, right_mem_uIcc, X.point_relHeight p⟩
    have htS : X.point p.1 t ∈ S := mem_image_of_mem _ left_mem_uIcc
    -- the segment stays off the column
    have hcolS : ∀ w : ℂ × ℝ, ‖w.1‖ ≤ 1 → -2 ≤ w.2 → c.map w ∉ S := by
      rintro w hw1 hw2 ⟨u, hu, e⟩
      rw [hc.map_eq_point] at e
      have hu' : u = 3 + σ * w.2 := by simpa using congrArg X.relHeight e
      have hv : p.1 = c.chart w.1 := congrArg Prod.fst e
      have hle : u ≤ ζ := hside u hu (by nlinarith)
      refine hcol ⟨?_, ?_⟩
      · show ‖c.chart.symm p.1‖ ≤ 1
        rw [hv, c.chart.symm_apply_apply]
        exact hw1
      · rw [map_symm_snd hc.height_eq, le_div_iff₀ hsgn, ← hζ]
        nlinarith
    have hiff : p ∈ B₁ ↔ X.point p.1 t ∈ B₁ := by
      by_cases hd : Disjoint S (frontier B₁)
      · rcases hs.isBall₁.subset_interior_or_compl hSc hd with h | h
        · exact iff_of_true (interior_subset (h hpS)) (interior_subset (h htS))
        · exact iff_of_false (h hpS) (h htS)
      obtain ⟨q, hqS, hqf⟩ := not_disjoint_iff.1 hd
      have hqQ : q ∈ Q := by
        rcases (hs.frontier_eq₁ ▸ hqf : q ∈ Q ∪ c.map '' capAbove (-2)) with hq | ⟨w, hw, rfl⟩
        · exact hq
        · exact absurd hqS
            (hcolS w (Canon.Alexander.mem_capAbove_bounds hw).2 hw.1)
      obtain ⟨u₀, hu₀, rfl⟩ := hqS
      have h0 := (hB.mem_frontier_iff (p := X.point p.1 u₀) (by
        rw [relHeight_point]; exact (hrange u₀ hu₀).1.trans_lt hh)).1
          (hs.frontier_eq ▸ .inr hqQ)
      have hall : S ⊆ Q := by
        refine hs.flip.subset_upper hSc ?_ ?_ ⟨_, mem_image_of_mem _ hu₀, hqQ⟩
        · rintro _ ⟨u, hu, rfl⟩
          refine (hB.mem_frontier_iff (by
            rw [relHeight_point]; exact (hrange u hu).1.trans_lt hh)).2 ?_
          rw [← h0]
          refine X.slabFun_point_eq p.1 ?_
          rcases (hrange u hu).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases (hrange u₀ hu₀).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          exacts [.inl ⟨h2, h4⟩, by linarith, by linarith, .inr ⟨h2, h4⟩]
        · rw [Cut.wall_flip]
          refine disjoint_left.2 ?_
          rintro _ hS ⟨w, ⟨hw1, hw2⟩, rfl⟩
          simp only [Set.mem_preimage, Set.mem_Icc] at hw2
          exact hcolS w hw1.le (by linarith) hS
      have hin : ∀ q ∈ S, q ∈ B₁ := fun q hq =>
        hs.isBall₁.frontier_subset (hs.frontier_eq₁ ▸ .inl (hall hq))
      exact iff_of_true (hin p hpS) (hin _ htS)
    rw [hiff, hYmem _ (by rw [relHeight_point]; exact htt), ← hpt,
      Y.slabFun_point_eq p.1 (hrange ζ right_mem_uIcc).2, hpt, X.point_relHeight p]
  obtain ⟨hneg, hpos⟩ := hs.neck_cases
  refine ⟨Y, hYl, hYu, hYc, hYL, hYe, ⟨hs.isBall₁, by rw [hYl, hYu]; exact hc.height_eq,
    by rwa [hYu], by rw [hYu]; exact hσ.trans (by norm_num), fun w hw hw2 hwh => ?_,
    fun p hp hcol => hoff p (by rwa [hrel] at hp) hcol⟩⟩
  rw [hrel, hc.relHeight_map, ← hσdef] at hwh
  show c.map w ∈ B₁ ↔ Y.side * capGap w ≤ 0
  -- below the disc the ball holds the point over the centre when the side is positive
  have hbase : c.map (0, -5 / 2) ∈ B₁ ↔ 0 < Y.side := by
    rw [hoff _ ?_ ?_, hc.map_eq_point, ← hpt, slabFun_point_of_two_le]
    · obtain ⟨Λ, -, hΛ, hΛpos⟩ := exists_loop_quotient (c := c) hYL hYe
      have hneg' : Y.sectionFun (1 / 100) (-(1 / 100)) (c.chart ((0 : ℂ), (-5 / 2 : ℝ)).1) < 0 := by
        rw [hΛ, c.chart.symm_apply_apply]
        simpa using hΛpos (c.chart 0) ⟨0, by simp, rfl⟩
      rcases Y.side_ne_zero.lt_or_gt with hlt | hgt
      · exact iff_of_false (not_le.2 (mul_pos_of_neg_of_neg hlt hneg')) hlt.not_gt
      · exact iff_of_true (mul_neg_of_pos_of_neg hgt hneg').le hgt
    · nlinarith
    · rw [hc.relHeight_map, ← hσdef, abs_of_nonneg (by nlinarith)]
      nlinarith
    · rw [c.map.symm_apply_apply]
      norm_num
  have hnonneg : 0 < capGap w → (c.map w ∈ B₁ ↔ c.map (0, -5 / 2) ∉ B₁) := by
    intro hg
    rcases lt_or_ge w.2 5 with h5 | h5
    · exact hpos w ⟨mem_ball_zero_iff.2 (by linarith [hs.pos]), by linarith, h5⟩ hg
    -- above the neck the column carries no boundary
    have hcol : ∀ u ∈ Icc 2 w.2, c.map (w.1, u) ∉ frontier B₁ := by
      intro u hu hf
      rcases (hs.frontier_eq₁ ▸ hf : _ ∈ Q ∪ c.map '' capAbove (-2)) with hq | ⟨q, hq, e⟩
      · rcases le_or_gt u 5 with hu5 | hu5
        · obtain ⟨q, ⟨-, -, hq2⟩, e⟩ := hs.lower_inter_box.subset
            ⟨hq, _, Canon.Alexander.mem_cutBox hs.pos.le (p := (w.1, u)) hw (by linarith [hu.1])
              hu5, rfl⟩
          obtain rfl := c.map.injective e
          linarith [hu.1]
        -- otherwise it is over the loop, on the upper side
        have hζ : ∀ r ∈ Icc 3 u, 2 ≤ 3 + σ * r ∧ 3 + σ * r < h := fun r hr =>
          ⟨by nlinarith [hr.1], by nlinarith [hr.2, hu.2, (abs_le.1 hwh).2]⟩
        have hfr : ∀ r ∈ Icc 3 u, (c.map (w.1, r) ∈ frontier B ↔
            X.sectionFun (1 / 100) (-(1 / 100)) (c.chart w.1) = 0) := fun r hr => by
          obtain ⟨h2, hlt⟩ := hζ r hr
          rw [hc.map_eq_point, hB.mem_frontier_iff
            (by rw [relHeight_point, abs_of_nonneg (by linarith)]; exact hlt),
            slabFun_point_of_two_le h2, mul_eq_zero, or_iff_right X.side_ne_zero]
        have h3 : (3 : ℝ) ≤ u := by linarith
        have h0 := (hfr u (right_mem_Icc.2 h3)).1 (hs.frontier_eq ▸ .inr hq)
        have hnorm : ‖w.1‖ = 1 := by
          obtain ⟨z, hz, e⟩ := hsphere _ ⟨w.1, mem_closedBall_zero_iff.2 hw, rfl⟩ h0
          rw [← c.chart.injective e]
          exact mem_sphere_zero_iff_norm.1 hz
        refine disjoint_left.1 hs.disjoint (hs.subset_upper
          (isPreconnected_Icc.image (fun r => c.map (w.1, r))
            (c.map.continuous.comp (by fun_prop)).continuousOn) ?_ ?_
          ⟨_, mem_image_of_mem _ (left_mem_Icc.2 h3), ?_⟩ ⟨u, right_mem_Icc.2 h3, rfl⟩) hq
        · rintro _ ⟨r, hr, rfl⟩
          exact (hfr r hr).2 h0
        · refine disjoint_left.2 ?_
          rintro _ ⟨r, hr, rfl⟩ ⟨q, hq, e⟩
          obtain rfl := c.map.injective e
          linarith [hr.1, hq.2.2]
        · exact (hs.upper_inter_box.ge ⟨(w.1, (3 : ℝ)), ⟨hnorm, by norm_num, by norm_num⟩, rfl⟩).1
      · obtain rfl := c.map.injective e
        linarith [hu.1, (Canon.Alexander.mem_capAbove_bounds hq).1.2]
    have h2 : (w.1, (2 : ℝ)) ∈ neckRegion κ :=
      ⟨mem_ball_zero_iff.2 (by linarith [hs.pos]), by norm_num, by norm_num⟩
    have hg2 : 0 < capGap (w.1, (2 : ℝ)) := by
      have : capProfile ((2 : ℝ) + 2) < 0 := by
        rw [Canon.Alexander.capProfile_eq_mul]
        exact mul_neg_of_neg_of_pos (by norm_num) (Canon.Alexander.capFactor_pos _)
      simp only [capGap]
      linarith [sq_nonneg ‖w.1‖]
    rw [← hpos _ h2 hg2]
    rcases hs.isBall₁.subset_interior_or_compl
      (Y := (fun u => c.map (w.1, u)) '' Icc 2 w.2)
      (isPreconnected_Icc.image _ (c.map.continuous.comp (by fun_prop)).continuousOn)
      (disjoint_left.2 (by rintro _ ⟨u, hu, rfl⟩; exact hcol u hu)) with hin | hout
    · exact iff_of_true (interior_subset (hin ⟨w.2, right_mem_Icc.2 (by linarith), rfl⟩))
        (interior_subset (hin ⟨2, left_mem_Icc.2 (by linarith), rfl⟩))
    · exact iff_of_false (hout ⟨w.2, right_mem_Icc.2 (by linarith), rfl⟩)
        (hout ⟨2, left_mem_Icc.2 (by linarith), rfl⟩)
  rcases lt_trichotomy (capGap w) 0 with hg | hg | hg
  · have h5 : w.2 < 5 := not_le.1 fun h => hg.not_ge (capGap_nonneg (by linarith))
    rw [hneg w ⟨mem_ball_zero_iff.2 (by linarith [hs.pos]), by linarith, h5⟩ hg, hbase]
    exact ⟨fun h => (mul_neg_of_pos_of_neg h hg).le,
      fun h => (nonneg_of_mul_nonpos_left h hg).lt_of_ne' Y.side_ne_zero⟩
  · rw [hg, mul_zero]
    refine iff_of_true (hs.isBall₁.frontier_subset (hs.frontier_eq₁ ▸ .inr ⟨w, ⟨hw2, ?_⟩, rfl⟩))
      le_rfl
    rw [sub_neg_eq_add]
    exact sub_eq_zero.1 hg
  · rw [hnonneg hg, hbase, not_lt]
    exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg h hg.le,
      fun h => nonpos_of_mul_nonpos_left h hg⟩

end SaddlePair

end HandleCalculus.Gamma4

end

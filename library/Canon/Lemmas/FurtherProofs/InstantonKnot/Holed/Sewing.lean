/-
Sewn surfaces consist of two surfaces with a hole.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.ComplexFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Radius
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Ring
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined
import Canon.Lemmas.RiemannSurface.Sewing.Holomorphic

/-!
# Sewn surfaces as two surfaces with a hole

The conformal sewing of two Riemann surfaces along discs consists of two surfaces with a hole and of
a circle between them.

## Main result

* `FurtherProofs.InstantonKnot.isJoined_conformalSewing`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric BoundaryCoordinates

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} {d : BoundaryCoordinates Y n} {j : Fin n} {a ε : ℝ}

theorem HoledMetric.map_eq (S : HoledMetric c i a ε) (hε : ε * ε = 1) {t : ℝ} (ht : -2 < ε * t)
    (q : FlatTorus 1) :
    (S.map (t, q) : X) = (c.coord i).symm (ringPoint ε (a * holeRadius (ε * t), q)) := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
  rw [S.apply_eq t y ht, ringPoint_proj hε]
  push_cast
  rfl

theorem inv_ringPoint_neg (s : ℝ) (q : FlatTorus 1) :
    (ringPoint ε (-s, q))⁻¹ = ringPoint (-ε) (s, q) := by
  rw [ringPoint, ringPoint, ← Complex.exp_neg]
  refine congrArg Complex.exp ?_
  push_cast
  ring

theorem mem_discCompl (x : holedSurface c i) : (x : X) ∈ c.discCompl i := fun h =>
  x.2 (image_mono ball_subset_closedBall h)

omit [RiemannSurface X] in
theorem toRight_symm_eq {y : Y} (hy : y ∈ d.discCompl j) :
    (ConformalSewing.toRight (c := c) (i := i) (d := d) (j := j)).symm y =
      ConformalSewing.inr ⟨y, hy⟩ :=
  congrArg ConformalSewing.swap.symm (ConformalSewing.toLeftInv_of_mem hy)

/-- A point of the ring in the two coordinates. -/
theorem toLeft_symm_coord_symm {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ ≤ 1)
    (hd : w⁻¹ ∈ (d.coord j).target) :
    (ConformalSewing.toLeft (c := c) (i := i) (d := d) (j := j)).symm ((c.coord i).symm w) =
      (ConformalSewing.toRight (c := c) (i := i) (d := d) (j := j)).symm
        ((d.coord j).symm w⁻¹) := by
  have h2 : (d.coord j).symm w⁻¹ ∈ d.discCompl j :=
    (d.symm_mem_discCompl_iff j hd).2 (one_le_norm_sewingRule h0 h1)
  rw [toRight_symm_eq h2]
  have h3 : (ConformalSewing.inr ⟨_, h2⟩ : ConformalSewing c i d j) ∈
      ConformalSewing.toLeft.source :=
    ConformalSewing.inr_mem_toLeftSource_iff.2 ((d.coord j).map_target hd)
  refine Eq.trans (congrArg _ ?_) (ConformalSewing.toLeft.left_inv h3)
  rw [ConformalSewing.toLeft_apply_inr]
  simp only [(d.coord j).right_inv hd, sewingRule, inv_inv]

/-- **Two surfaces with a hole and a circle make up the sewn surface.** -/
theorem isJoined_conformalSewing {a : ℝ} (ha : 0 < a) (S : HoledMetric c i a 1)
    (S' : HoledMetric d j a (-1)) (hd : closedBall 0 (Real.exp (3 * a)) ⊆ (d.coord j).target) :
    ∃ γ : ℝ × FlatTorus 1 → ConformalSewing c i d j,
      IsJoined 𝓘(ℝ, ℂ) (M := ConformalSewing c i d j) (fun _ : Unit => S.toEnd (one_mul 1))
        (fun _ : Unit => S'.toEnd (by norm_num)) (fun _ => .refl (FlatTorus 1))
        (fun x => (ConformalSewing.toLeft (c := c) (i := i) (d := d) (j := j)).symm x)
        (fun y => (ConformalSewing.toRight (c := c) (i := i) (d := d) (j := j)).symm y)
        fun _ => γ := by
  let L : OpenPartialHomeomorph (ConformalSewing c i d j) X := ConformalSewing.toLeft
  let R : OpenPartialHomeomorph (ConformalSewing c i d j) Y := ConformalSewing.toRight
  let g (t : ℝ) : ℝ := a * (t / (1 + √(1 + t ^ 2)))
  have hg0 : g 0 = 0 := by simp [g]
  let γ (p : ℝ × FlatTorus 1) : ConformalSewing c i d j :=
    L.symm ((c.coord i).symm (ringPoint 1 (-g p.1, p.2)))
  have hL (x : holedSurface c i) :
      L.symm x = (ConformalSewing.inl ⟨x.1, mem_discCompl x⟩ : ConformalSewing c i d j) :=
    ConformalSewing.toLeftInv_of_mem (mem_discCompl x)
  have hR (y : holedSurface d j) :
      R.symm y = (ConformalSewing.inr ⟨y.1, mem_discCompl y⟩ : ConformalSewing c i d j) :=
    toRight_symm_eq (mem_discCompl y)
  -- the circle in the middle
  have h1 {w : ℂ} (hw : ‖w‖ = 1) : (c.coord i).symm w ∈ c.discCompl i :=
    (c.symm_mem_discCompl_iff i (c.mem_target_of_norm_le_one i hw.le)).2 hw.ge
  have hγ (q : FlatTorus 1) : ∃ w : ℂ, ∃ hw : ‖w‖ = 1, ringPoint 1 (0, q) = w ∧
      γ (0, q) = ConformalSewing.inl ⟨(c.coord i).symm w, h1 hw⟩ := by
    have h2 : ‖ringPoint 1 (0, q)‖ = 1 := by rw [norm_ringPoint, Real.exp_zero]
    refine ⟨_, h2, rfl, ?_⟩
    show L.symm ((c.coord i).symm (ringPoint 1 (-g 0, q))) = _
    rw [hg0, neg_zero]
    exact ConformalSewing.toLeftInv_of_mem (h1 h2)
  have hγ' {w : ℂ} (hw : ‖w‖ = 1) :
      ∃ q, γ (0, q) = ConformalSewing.inl ⟨(c.coord i).symm w, h1 hw⟩ := by
    obtain ⟨q, hq⟩ := exists_ringPoint_eq (one_mul 1) (norm_pos_iff.1 (hw ▸ one_pos))
    rw [hw, Real.log_one] at hq
    obtain ⟨w', hw', hq', h2⟩ := hγ q
    obtain rfl := hq'.symm.trans hq
    exact ⟨q, h2⟩
  refine ⟨γ, ⟨⟨fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ _ h => (h (Subsingleton.elim _ _)).elim, fun _ => rfl,
    fun _ => MetricFrame.isIdentification_refl_iff.2 rfl⟩, fun x => ?_, fun y => ?_,
    fun x x' h => ?_, fun y y' h => ?_, ?_, fun _ q => ?_, ?_, ?_, fun _ t q h0 h1 => ?_,
    fun _ t q h0 h1 => ?_⟩⟩
  · exact (isLocalDiffeomorph_subtype_val (holedSurface c i) x).comp _ _
      (isLocalDiffeomorphAt_real (e := L.symm) ConformalSewing.contMDiffOn_toLeft_symm
        ConformalSewing.contMDiffOn_toLeft
          (ConformalSewing.discCompl_subset_toLeftTarget (mem_discCompl x)))
  · exact (isLocalDiffeomorph_subtype_val (holedSurface d j) y).comp _ _
      (isLocalDiffeomorphAt_real (e := R.symm) ConformalSewing.contMDiffOn_toRight_symm
        ConformalSewing.contMDiffOn_toRight
          ⟨ConformalSewing.discCompl_subset_toLeftTarget (mem_discCompl y), mem_univ _⟩)
  · have h2 := ConformalSewing.inl_injective ((hL x).symm.trans (h.trans (hL x')))
    exact Subtype.ext (congrArg (fun x : c.discCompl i => x.1) h2)
  · have h2 := ConformalSewing.inr_injective ((hR y).symm.trans (h.trans (hR y')))
    exact Subtype.ext (congrArg (fun y : d.discCompl j => y.1) h2)
  · rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    obtain ⟨w, hw, hxw, -⟩ :=
      ConformalSewing.inl_eq_inr_iff.1 ((hL x).symm.trans (h.symm.trans (hR y)))
    exact x.2 ⟨w, mem_closedBall_zero_iff.2 hw.le, hxw.symm⟩
  · have h2 : ‖ringPoint 1 (-g 0, q)‖ = 1 := by
      rw [norm_ringPoint, hg0, neg_zero, Real.exp_zero]
    refine ((isLocalDiffeomorphAt_ringPoint_comp (one_mul 1) (g := fun t => -g t)
      (.of_forall fun t => (contDiff_const.mul contDiff_neckRadius).neg.contDiffAt)
      ((hasDerivAt_neckRadius.const_mul a).neg.deriv.trans_ne (by simp [ha.ne'])) q).comp _ _
        (isLocalDiffeomorphAt_real (e := (c.coord i).symm)
          (contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem i))
            (contMDiffOn_of_mem_maximalAtlas (c.coord_mem i))
              (c.mem_target_of_norm_le_one i h2.le))).comp _ _
      (isLocalDiffeomorphAt_real (e := L.symm) ConformalSewing.contMDiffOn_toLeft_symm
        ConformalSewing.contMDiffOn_toLeft (ConformalSewing.discCompl_subset_toLeftTarget (h1 h2)))
  · rintro ⟨⟨⟩, q⟩ ⟨⟨⟩, q'⟩ h
    obtain ⟨w, hw, rfl, h2⟩ := hγ q
    obtain ⟨w', hw', rfl, h3⟩ := hγ q'
    have h4 := congrArg Subtype.val (ConformalSewing.inl_injective (h2.symm.trans (h.trans h3)))
    have h5 := (c.coord i).symm.injOn (c.mem_target_of_norm_le_one i hw.le)
      (c.mem_target_of_norm_le_one i hw'.le) h4
    exact congrArg (Sigma.mk ()) (Prod.ext_iff.1 (injective_ringPoint (one_mul 1) h5)).2
  · refine subset_antisymm (fun z hz => ?_) (iUnion_subset fun _ => range_subset_iff.2 fun q => ?_)
    · rw [mem_compl_iff, mem_union, not_or] at hz
      -- a point off the two surfaces is on the circle
      have h2 {w : ℂ} (hw : ‖w‖ = 1) (h : z = ConformalSewing.inl ⟨(c.coord i).symm w, h1 hw⟩) :
          z ∈ ⋃ _ : Unit, range fun q => γ (0, q) := by
        obtain ⟨q, hq⟩ := hγ' hw
        exact mem_iUnion.2 ⟨(), q, hq.trans h.symm⟩
      obtain ⟨x | y, rfl⟩ := Quot.exists_rep z
      · have h3 : x.1 ∈ (c.coord i).symm '' closedBall 0 1 := by
          by_contra h
          exact hz.1 ⟨⟨x.1, h⟩, hL _⟩
        obtain ⟨w, hw, hwx⟩ := h3
        have h4 : 1 ≤ ‖w‖ := (c.symm_mem_discCompl_iff i (c.closedBall_subset i hw)).1 (hwx ▸ x.2)
        exact h2 (le_antisymm (mem_closedBall_zero_iff.1 hw) h4)
          (congrArg ConformalSewing.inl (Subtype.ext hwx.symm))
      · have h3 : y.1 ∈ (d.coord j).symm '' closedBall 0 1 := by
          by_contra h
          exact hz.2 ⟨⟨y.1, h⟩, hR _⟩
        obtain ⟨w, hw, hwy⟩ := h3
        have h4 : 1 ≤ ‖w‖ := (d.symm_mem_discCompl_iff j (d.closedBall_subset j hw)).1 (hwy ▸ y.2)
        have h5 := norm_sewingRule_of_norm_eq_one (le_antisymm (mem_closedBall_zero_iff.1 hw) h4)
        exact h2 h5 (ConformalSewing.inl_eq_inr_iff.2 ⟨_, h5, rfl, by
          rw [sewingRule_sewingRule, hwy]⟩).symm
    · obtain ⟨w, hw, -, h2⟩ := hγ q
      rw [mem_compl_iff, h2, mem_union, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx⟩
        have h3 := congrArg Subtype.val (ConformalSewing.inl_injective ((hL x).symm.trans hx))
        exact x.2 ⟨w, mem_closedBall_zero_iff.2 hw.le, h3.symm⟩
      · rintro ⟨y, hy⟩
        obtain ⟨w', hw', -, h3⟩ := ConformalSewing.inl_eq_inr_iff.1 (hy.symm.trans (hR y))
        exact y.2 ⟨_, mem_closedBall_zero_iff.2 (norm_sewingRule_of_norm_eq_one hw').le, h3.symm⟩
  · have h2 : 0 < 1 / t - 1 := sub_pos.2 (one_lt_one_div h0 h1)
    refine congrArg L.symm (Eq.trans ?_
      (S.map_eq (one_mul 1) (t := 1 * (1 / t - 1)) (by linarith) q).symm)
    show (c.coord i).symm (ringPoint 1 (-g (-1 * t), q)) = _
    have h3 : -g (-1 * t) = g t := by simp [g, neg_div]
    rw [h3, one_mul, one_mul, holeRadius_one_div_sub_one h0]
  · have h2 : 0 < 1 / t - 1 := sub_pos.2 (one_lt_one_div h0 h1)
    have h3 := S'.map_eq (by norm_num) (t := -1 * (1 / t - 1)) (by linarith) q
    rw [← mul_assoc, neg_mul_neg, one_mul, one_mul, holeRadius_one_div_sub_one h0] at h3
    have h4 := inv_ringPoint_neg (ε := 1) (g t) q
    refine Eq.trans ?_ (congrArg R.symm h3.symm)
    show L.symm ((c.coord i).symm (ringPoint 1 (-g (1 * t), q))) = _
    rw [one_mul]
    refine (toLeft_symm_coord_symm (ringPoint_ne_zero _) ?_ ?_).trans ?_
    · rw [norm_ringPoint, Real.exp_le_one_iff, neg_nonpos]
      positivity
    · rw [h4]
      refine hd (mem_closedBall_zero_iff.2 ?_)
      rw [norm_ringPoint, Real.exp_le_exp, mul_comm 3]
      exact mul_le_mul_of_nonneg_left ((holeRadius_one_div_sub_one h0).symm.trans_le
        (holeRadius_lt_three (by linarith)).le) ha.le
    · rw [h4]

end FurtherProofs.InstantonKnot

/-
Caps over plane curves cut the ball.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Basic
import Canon.Lemmas.SkeinStructure.Guts.LensBall

/-!
# Caps of the ball

Points of the closed unit ball of `ℝ³` are given by their projection to the plane and their height.
Over the cell of a Jordan curve in the open disc let a continuous function run strictly between the
lower and the upper hemisphere, except on the curve, where it touches the lower one.  Its graph cuts
the ball into two balls.

## Main definitions

* `FurtherTheory.TameDisc.planeHeight`: projection to the plane and height.
* `FurtherTheory.TameDisc.rad`: half the length of a vertical chord.

## Main results

* `FurtherTheory.TameDisc.isCut_cap`: the cut.
-/

open Set Metric Topology Jordan BallCut SkeinStructure.Guts

noncomputable section

namespace FurtherTheory.TameDisc

/-- Projection to the plane and height of a point of the ball. -/
def planeHeight (x : Ball) : ℂ × ℝ :=
  (⟨x.1 0, x.1 1⟩, x.1 2)

/-- Half the length of the vertical chord of the ball over a point of the disc. -/
def rad (z : ℂ) : ℝ := √(1 - ‖z‖ ^ 2)

theorem continuous_planeHeight : Continuous planeHeight := by
  have h : ∀ i, Continuous fun x : Ball => x.1 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  exact (Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))).prodMk (h 2)

theorem continuous_rad : Continuous rad := by unfold rad; fun_prop

theorem injective_planeHeight : Function.Injective planeHeight := fun x y h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  apply Subtype.ext
  ext i
  fin_cases i
  exacts [congrArg Complex.re h₁, congrArg Complex.im h₁, h₂]

theorem isEmbedding_planeHeight : IsEmbedding planeHeight :=
  have : CompactSpace Ball :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  (continuous_planeHeight.isClosedEmbedding injective_planeHeight).isEmbedding

theorem sq_norm_eq (x : Ball) :
    ‖x.1‖ ^ 2 = ‖(planeHeight x).1‖ ^ 2 + (planeHeight x).2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three, Complex.sq_norm, planeHeight, Complex.normSq_mk]
  simp [Real.norm_eq_abs]
  ring

theorem norm_fst_le (x : Ball) :
    ‖(planeHeight x).1‖ ≤ 1 := by
  have h := mem_closedBall_zero_iff.1 x.2
  nlinarith [sq_norm_eq x, norm_nonneg x.1, norm_nonneg (planeHeight x).1,
    sq_nonneg (planeHeight x).2]

theorem sq_rad {z : ℂ} (hz : ‖z‖ ≤ 1) : rad z ^ 2 = 1 - ‖z‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg z])

theorem rad_nonneg (z : ℂ) : 0 ≤ rad z := Real.sqrt_nonneg _

theorem rad_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < rad z :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])

theorem abs_snd_le (x : Ball) :
    |(planeHeight x).2| ≤ rad (planeHeight x).1 := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  nlinarith [sq_norm_eq x, norm_nonneg x.1, mem_closedBall_zero_iff.1 x.2]

theorem norm_eq_one_iff (x : Ball) :
    ‖x.1‖ = 1 ↔ (planeHeight x).2 = rad (planeHeight x).1 ∨
      (planeHeight x).2 = -rad (planeHeight x).1 := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, sq_rad (norm_fst_le x), ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    sq_norm_eq x]
  constructor <;> intro h <;> linarith

theorem mem_range_planeHeight {p : ℂ × ℝ} (h₁ : ‖p.1‖ ≤ 1) (h₂ : |p.2| ≤ rad p.1) :
    p ∈ range planeHeight := by
  refine ⟨⟨!₂[p.1.re, p.1.im, p.2], ?_⟩, Prod.ext (Complex.ext (by simp [planeHeight])
    (by simp [planeHeight])) (by simp [planeHeight])⟩
  have h := (sq_le_sq₀ (abs_nonneg _) (rad_nonneg _)).2 h₂
  rw [sq_abs, sq_rad h₁, Complex.sq_norm, Complex.normSq_apply] at h
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_three]
  simp [Real.norm_eq_abs]
  nlinarith

/-- A ball in the image of an embedding comes from a ball. -/
theorem isBallPair_preimage {E X Y : Type*} [NormedAddCommGroup E] [TopologicalSpace X]
    [TopologicalSpace Y] {c : X → Y} (hc : IsEmbedding c) {A T : Set Y} (h : IsBallPair E A T)
    (hA : A ⊆ range c) : IsBallPair E (c ⁻¹' A) (c ⁻¹' T) := by
  obtain ⟨a, ha⟩ := h
  have hr : range (c ∘ ((↑) : c ⁻¹' A → X)) = A := by
    rw [range_comp, Subtype.range_coe, image_preimage_eq_of_subset hA]
  let e : c ⁻¹' A ≃ₜ A :=
    (hc.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hr)
  exact ⟨e.trans a, fun x => ha (e x)⟩

/-- Only the part of the second set in the ball matters. -/
theorem isBallPair_congr {E X : Type*} [NormedAddCommGroup E] [TopologicalSpace X] {A T T' : Set X}
    (h : IsBallPair E A T) (hT : ∀ x ∈ A, x ∈ T' ↔ x ∈ T) : IsBallPair E A T' :=
  h.imp fun _ ha x => (hT x x.2).trans (ha x)

/-- The **cap** over the cell of a plane curve: the graph of a function above the lower
hemisphere. -/
def ballCap (J : Set ℂ) (φ : ℂ → ℝ) : Set Ball :=
  {x | (planeHeight x).1 ∈ cell J ∧ (planeHeight x).2 = φ (planeHeight x).1 - rad (planeHeight x).1}

/-- The cell of a curve in the open disc is there. -/
theorem cell_subset_ball {J : Set ℂ} (hJ : IsJordanCurve J) (hb : J ⊆ ball 0 1) :
    cell J ⊆ ball 0 1 := by
  obtain ⟨z, hz, hmax⟩ := hJ.isCompact.exists_isMaxOn hJ.nonempty continuous_norm.continuousOn
  have h : J ⊆ closedBall 0 ‖z‖ := fun w hw => mem_closedBall_zero_iff.2 (hmax hw)
  intro w hw
  by_contra hw1
  refine disjoint_left.1 (disjoint_cell_outside J) hw
    (compl_closedBall_subset_outside h fun hw' => hw1 ?_)
  exact mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hw').trans_lt (mem_ball_zero_iff.1 (hb hz)))

/-- The unit circle is a Jordan curve, with the closed disc for its cell. -/
theorem isJordanCurve_unitCircle :
    IsJordanCurve (sphere (0 : ℂ) 1) ∧ cell (sphere (0 : ℂ) 1) = closedBall 0 1 :=
  ⟨⟨_, continuous_subtype_val, Circle.coe_injective, range_coe_circle⟩, by
    rw [cell, inside_sphere one_pos, ball_union_sphere]⟩

/-- The closed disc without a cell is connected. -/
theorem isConnected_closedBall_sdiff_cell {J : Set ℂ} (hJ : IsJordanCurve J) (hb : J ⊆ ball 0 1) :
    IsConnected (closedBall (0 : ℂ) 1 \ cell J) := by
  have hc := cell_subset_ball hJ hb
  have hn : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => zero_lt_one.trans_le (le_max_left _ _)
  have himg : closedBall (0 : ℂ) 1 \ cell J = (fun z => (max 1 ‖z‖)⁻¹ • z) '' outside J := by
    ext w
    constructor
    · rintro ⟨hw, hwJ⟩
      refine ⟨w, ?_, by simp [max_eq_left (mem_closedBall_zero_iff.1 hw)]⟩
      exact (mem_inside_or_mem_outside fun h => hwJ (Or.inr h)).resolve_left fun h => hwJ (Or.inl h)
    · rintro ⟨z, hz, rfl⟩
      rcases le_total ‖z‖ 1 with h | h
      · simp only [max_eq_left h, inv_one, one_smul]
        exact ⟨mem_closedBall_zero_iff.2 h, fun h' =>
          disjoint_left.1 (disjoint_cell_outside J) h' hz⟩
      · have h1 : ‖(max 1 ‖z‖)⁻¹ • z‖ = 1 := by
          rw [max_eq_right h, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
        exact ⟨mem_closedBall_zero_iff.2 h1.le, fun h' => (mem_ball_zero_iff.1 (hc h')).ne h1⟩
  rw [himg]
  exact hJ.isConnected_outside.image _ (Continuous.continuousOn
    (((continuous_const.max continuous_norm).inv₀ fun z => (hn z).ne').smul continuous_id))

variable {J : Set ℂ} (hJ : IsJordanCurve J) (hb : J ⊆ ball 0 1) {φ : ℂ → ℝ} (hφ : Continuous φ)
  (h₀ : ∀ z ∉ inside J, φ z = 0) (h₁ : ∀ z ∈ inside J, 0 < φ z ∧ φ z < 2 * rad z)
include hJ hb hφ h₀ h₁

/-- **The cap cuts the ball.** -/
theorem isCut_cap : IsCut (EuclideanSpace ℝ (Fin 3)) ℂ
    {x : Ball | ‖x.1‖ = 1} (ballCap J φ)
    {x | (planeHeight x).1 ∈ cell J ∧
      (planeHeight x).2 ≤ φ (planeHeight x).1 - rad (planeHeight x).1}
    {x | φ (planeHeight x).1 - rad (planeHeight x).1 ≤ (planeHeight x).2} where
  cover := by
    refine eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun hx => ?_
    have hx' : (planeHeight x).2 < φ (planeHeight x).1 - rad (planeHeight x).1 := not_le.1 hx
    refine ⟨Or.inl (by_contra fun h => ?_), hx'.le⟩
    rw [h₀ _ h, zero_sub] at hx'
    exact hx'.not_ge (neg_le_of_abs_le (abs_snd_le x))
  inter := by
    ext x
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ge⟩⟩
  left := by
    have h := isBallPair_between hJ (f := fun z => -rad z) (g := fun z => φ z - rad z)
      continuous_rad.neg.continuousOn (hφ.sub continuous_rad).continuousOn
      (fun z hz => by rw [h₀ z fun h => disjoint_left.1 (disjoint_inside J) h hz, zero_sub])
      (fun z hz => by linarith [(h₁ z hz).1])
    have hc := cell_subset_ball hJ hb
    have hlt : ∀ z ∈ cell J, φ z - rad z < rad z := fun z hz => by
      rcases hz with hz | hz
      · linarith [(h₁ z hz).2]
      · rw [h₀ z fun h => disjoint_left.1 (disjoint_inside J) h hz]
        linarith [rad_pos (mem_ball_zero_iff.1 (hb hz))]
    have h2 := isBallPair_preimage isEmbedding_planeHeight h fun p hp =>
      mem_range_planeHeight (mem_ball_zero_iff.1 (hc hp.1)).le
        (abs_le.2 ⟨hp.2.1, (hp.2.2.trans_lt (hlt _ hp.1)).le⟩)
    have hA : {x | (planeHeight x).1 ∈ cell J ∧
        (planeHeight x).2 ≤ φ (planeHeight x).1 - rad (planeHeight x).1} = planeHeight ⁻¹'
          {p : ℂ × ℝ | p.1 ∈ cell J ∧ p.2 ∈ Icc (-rad p.1) (φ p.1 - rad p.1)} := by
      ext x
      exact ⟨fun h => ⟨h.1, neg_le_of_abs_le (abs_snd_le x), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [← hA] at h2
    refine isBallPair_congr h2 fun x hx => ?_
    constructor
    · rintro (hx1 | hx1)
      · refine Or.inl (((norm_eq_one_iff x).1 hx1).resolve_left fun h => ?_)
        exact (hx.2.trans_lt (hlt _ hx.1)).ne h
      · exact Or.inr hx1.2
    · rintro (hx1 | hx1)
      · exact Or.inl ((norm_eq_one_iff x).2 (Or.inr hx1))
      · exact Or.inr ⟨hx.1, hx1⟩
  right := by
    obtain ⟨hS, hScell⟩ := isJordanCurve_unitCircle
    have hc := cell_subset_ball hJ hb
    have hφ0 : ∀ z, ‖z‖ = 1 → φ z = 0 := fun z hz =>
      h₀ z fun h => (mem_ball_zero_iff.1 (hc (Or.inl h))).ne hz
    have hφr : ∀ z, φ z - rad z ≤ rad z ∧ -rad z ≤ φ z - rad z := fun z => by
      by_cases h : z ∈ inside J
      · constructor <;> linarith [h₁ z h]
      · constructor <;> linarith [h₀ z h, rad_nonneg z]
    have h := isBallPair_between hS (f := fun z => φ z - rad z) (g := rad)
      (hφ.sub continuous_rad).continuousOn continuous_rad.continuousOn
      (fun z hz => by
        have hz1 := mem_sphere_zero_iff_norm.1 hz
        rw [hφ0 z hz1, show rad z = 0 by simp [rad, hz1], sub_zero])
      (fun z hz => by
        rw [inside_sphere one_pos] at hz
        by_cases h : z ∈ inside J
        · linarith [(h₁ z h).2]
        · linarith [h₀ z h, rad_pos (mem_ball_zero_iff.1 hz)])
    rw [hScell] at h
    have h2 := isBallPair_preimage isEmbedding_planeHeight h fun p hp =>
      mem_range_planeHeight (mem_closedBall_zero_iff.1 hp.1)
        (abs_le.2 ⟨(hφr _).2.trans hp.2.1, hp.2.2⟩)
    have hB : {x | φ (planeHeight x).1 - rad (planeHeight x).1 ≤ (planeHeight x).2} =
        planeHeight ⁻¹' {p : ℂ × ℝ |
          p.1 ∈ closedBall 0 1 ∧ p.2 ∈ Icc (φ p.1 - rad p.1) (rad p.1)} := by
      ext x
      exact ⟨fun h => ⟨mem_closedBall_zero_iff.2 (norm_fst_le x), h, (abs_le.1 (abs_snd_le x)).2⟩,
        fun h => h.2.1⟩
    rw [← hB] at h2
    refine isBallPair_congr h2 fun x hx => ?_
    constructor
    · rintro (hx1 | hx1)
      · rcases (norm_eq_one_iff x).1 hx1 with h | h
        · exact Or.inr h
        · exact Or.inl (le_antisymm (h.le.trans (hφr _).2) hx)
      · exact Or.inl hx1.2
    · rintro (hx1 | hx1)
      · by_cases hz : (planeHeight x).1 ∈ cell J
        · exact Or.inr ⟨hz, hx1⟩
        · refine Or.inl ((norm_eq_one_iff x).2 (Or.inr ?_))
          rw [show (planeHeight x).2 = _ from hx1, h₀ _ fun h => hz (Or.inl h), zero_sub]
      · exact Or.inl ((norm_eq_one_iff x).2 (Or.inl hx1))
  disc := by
    obtain ⟨σ, hσc, hσi, hσr, hσJ⟩ := exists_disc_cell hJ
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hF : IsEmbedding fun w => (σ w, φ (σ w) - rad (σ w)) :=
      ((hσc.prodMk ((hφ.sub continuous_rad).comp hσc)).isClosedEmbedding
        fun v w h => hσi (Prod.ext_iff.1 h).1).isEmbedding
    have hr : range (fun w => (σ w, φ (σ w) - rad (σ w))) =
        {p : ℂ × ℝ | p.1 ∈ cell J ∧ p.2 = φ p.1 - rad p.1} := by
      ext p
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨hσr ▸ mem_range_self w, rfl⟩
      · rintro ⟨hp, hp2⟩
        obtain ⟨w, hw⟩ := hσr.symm ▸ hp
        exact ⟨w, Prod.ext hw (by rw [hp2, ← hw])⟩
    have h : IsBallPair ℂ {p : ℂ × ℝ | p.1 ∈ cell J ∧ p.2 = φ p.1 - rad p.1} {p | p.1 ∈ J} := by
      refine ⟨(Homeomorph.setCongr hr.symm).trans hF.toHomeomorph.symm, fun p => ?_⟩
      obtain ⟨w, hw⟩ := hF.toHomeomorph.surjective (Homeomorph.setCongr hr.symm p)
      rw [Homeomorph.trans_apply, ← hw, Homeomorph.symm_apply_apply, ← hσJ]
      have : p.1 = (σ w, φ (σ w) - rad (σ w)) := (congrArg Subtype.val hw).symm
      rw [mem_ofPred_eq, this]
    have h2 := isBallPair_preimage isEmbedding_planeHeight h fun p hp => by
      have hz := mem_ball_zero_iff.1 (cell_subset_ball hJ hb hp.1)
      refine mem_range_planeHeight hz.le ?_
      rw [hp.2, abs_le]
      by_cases h : p.1 ∈ inside J
      · constructor <;> linarith [h₁ _ h]
      · constructor <;> linarith [h₀ _ h, rad_nonneg p.1]
    refine isBallPair_congr h2 fun x hx => ?_
    constructor
    · intro hx1
      refine hx.1.resolve_left fun h => ?_
      rcases (norm_eq_one_iff x).1 hx1 with h3 | h3 <;> linarith [h₁ _ h, hx.2]
    · intro hx1
      refine (norm_eq_one_iff x).2 (Or.inr ?_)
      rw [hx.2, h₀ _ fun h => disjoint_left.1 (disjoint_inside J) h hx1, zero_sub]
  conn_left := by
    have himg : planeHeight '' (({x | (planeHeight x).1 ∈ cell J ∧
        (planeHeight x).2 ≤ φ (planeHeight x).1 - rad (planeHeight x).1} \ ballCap J φ) ∩
          {x | ‖x.1‖ = 1}) = (fun z => (z, -rad z)) '' inside J := by
      ext p
      constructor
      · rintro ⟨x, ⟨⟨⟨hx, hx2⟩, hxD⟩, hx1⟩, rfl⟩
        have hin : (planeHeight x).1 ∈ inside J := hx.resolve_right fun h => hxD ⟨hx, ?_⟩
        · refine ⟨_, hin, Prod.ext rfl (((norm_eq_one_iff x).1 hx1).resolve_left fun h => ?_).symm⟩
          linarith [h₁ _ hin]
        · refine hx2.antisymm ?_
          rw [h₀ _ fun h' => disjoint_left.1 (disjoint_inside J) h' h, zero_sub]
          exact neg_le_of_abs_le (abs_snd_le x)
      · rintro ⟨z, hz, rfl⟩
        have hz1 := mem_ball_zero_iff.1 (cell_subset_ball hJ hb (Or.inl hz))
        obtain ⟨x, hx⟩ := mem_range_planeHeight (p := (z, -rad z)) hz1.le
          (by rw [abs_neg, abs_of_nonneg (rad_nonneg z)])
        refine ⟨x, ⟨⟨⟨by rw [hx]; exact Or.inl hz, ?_⟩, fun h => ?_⟩, ?_⟩, hx⟩
        · rw [hx]
          linarith [h₁ z hz]
        · have := h.2
          rw [hx] at this
          linarith [h₁ z hz]
        · exact (norm_eq_one_iff x).2 (Or.inr (by rw [hx]))
    have hc := hJ.isConnected_inside.image (fun z => (z, -rad z))
      (continuous_id.prodMk continuous_rad.neg).continuousOn
    rw [← himg] at hc
    exact ⟨hc.nonempty.of_image,
      isEmbedding_planeHeight.isInducing.isPreconnected_image.1 hc.isPreconnected⟩
  conn_right := by
    have himg : planeHeight '' (({x | φ (planeHeight x).1 - rad (planeHeight x).1 ≤
        (planeHeight x).2} \ ballCap J φ) ∩ {x | ‖x.1‖ = 1}) =
          (fun z => (z, rad z)) '' closedBall 0 1 ∪
            (fun z => (z, -rad z)) '' (closedBall 0 1 \ cell J) := by
      ext p
      constructor
      · rintro ⟨x, ⟨⟨hx, hxD⟩, hx1⟩, rfl⟩
        have hz := mem_closedBall_zero_iff.2 (norm_fst_le x)
        rcases (norm_eq_one_iff x).1 hx1 with h | h
        · exact Or.inl ⟨_, hz, Prod.ext rfl h.symm⟩
        · refine Or.inr ⟨_, ⟨hz, fun hc => hxD ⟨hc, ?_⟩⟩, Prod.ext rfl h.symm⟩
          rw [h, h₀ _ fun h' => by linarith [h₁ _ h', show φ _ - rad _ ≤ _ from hx], zero_sub]
      · rintro (⟨z, hz, rfl⟩ | ⟨z, ⟨hz, hzJ⟩, rfl⟩)
        · obtain ⟨x, hx⟩ := mem_range_planeHeight (p := (z, rad z)) (mem_closedBall_zero_iff.1 hz)
            (abs_of_nonneg (rad_nonneg z)).le
          have hzφ : φ z - rad z ≤ rad z ∧ (z ∈ cell J → φ z - rad z ≠ rad z) := by
            by_cases h : z ∈ inside J
            · exact ⟨by linarith [h₁ z h], fun _ => by linarith [h₁ z h]⟩
            · refine ⟨by linarith [h₀ z h, rad_nonneg z], fun hc => ?_⟩
              linarith [h₀ z h, rad_pos (mem_ball_zero_iff.1 (cell_subset_ball hJ hb hc))]
          refine ⟨x, ⟨⟨?_, fun h => ?_⟩, (norm_eq_one_iff x).2 (Or.inl (by rw [hx]))⟩, hx⟩
          · rw [mem_ofPred_eq, hx]
            exact hzφ.1
          · rw [ballCap, mem_ofPred_eq, hx] at h
            exact hzφ.2 h.1 h.2.symm
        · obtain ⟨x, hx⟩ := mem_range_planeHeight (p := (z, -rad z)) (mem_closedBall_zero_iff.1 hz)
            (by rw [abs_neg, abs_of_nonneg (rad_nonneg z)])
          refine ⟨x, ⟨⟨?_, fun h => ?_⟩, (norm_eq_one_iff x).2 (Or.inr (by rw [hx]))⟩, hx⟩
          · rw [mem_ofPred_eq, hx, h₀ z fun h => hzJ (Or.inl h), zero_sub]
          · rw [ballCap, mem_ofPred_eq, hx] at h
            exact hzJ h.1
    have hc : IsConnected ((fun z : ℂ => (z, rad z)) '' closedBall 0 1 ∪
        (fun z => (z, -rad z)) '' (closedBall 0 1 \ cell J)) := by
      refine IsConnected.union ⟨(1, 0), ⟨1, by simp, by simp [rad]⟩, 1, ⟨by simp, fun h => ?_⟩,
        by simp [rad]⟩ (((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image _
          (continuous_id.prodMk continuous_rad).continuousOn)
        ((isConnected_closedBall_sdiff_cell hJ hb).image _
          (continuous_id.prodMk continuous_rad.neg).continuousOn)
      simpa using cell_subset_ball hJ hb h
    rw [← himg] at hc
    exact ⟨hc.nonempty.of_image,
      isEmbedding_planeHeight.isInducing.isPreconnected_image.1 hc.isPreconnected⟩

end FurtherTheory.TameDisc

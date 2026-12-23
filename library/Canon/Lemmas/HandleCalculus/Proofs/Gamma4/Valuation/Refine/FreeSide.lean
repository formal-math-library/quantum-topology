/-
The side of a cut of a star-like ball which misses the level of the star.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Levels
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Coordinates

/-!
# The free side of a cut

Let a star-like ball be cut, in standard coordinates, so that the lower side misses the level of
the star. Then the lower ball is a pocket: it lies below its cap, is a plain solid cylinder
through the box and has tangencies only with the inside above, apart from the top of the cap.
Both balls are star-like.

## Main definitions and results

* `HandleCalculus.Gamma4.IsPocket`
* `HandleCalculus.Gamma4.Cut.Sides.isPocket`
* `HandleCalculus.Gamma4.Cut.Sides.isStarAt_upper`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove capBelow capProfile cutBox)

/-- A ball below the cap above height `-2` which is a solid cylinder through the box and whose
other tangencies have the inside above. -/
structure IsPocket (B₁ : Set (ℂ × ℝ)) : Prop where
  isBall : IsBall B₁
  le_neg_one : ∀ p ∈ B₁, p.2 ≤ -1
  column : ∀ p ∈ B₁, -5 ≤ p.2 → ‖p.1‖ ^ 2 ≤ capProfile (p.2 + 2)
  solid : ∀ p : ℂ × ℝ, p.2 ∈ Icc (-5 : ℝ) (-1) → ‖p.1‖ ^ 2 ≤ capProfile (p.2 + 2) → p ∈ B₁
  isStarAt : IsStarAt B₁ (-5 / 2)

/-- A tangency on the axis with nothing above it is told by the membership above. -/
theorem mul_neg_iff_mem_above {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {z z' : ℝ} {τ : ℝ}
    (hτ : IsTangency (φ '' unitBall) ((0 : ℂ), z) τ) (hlt : z < z')
    (hoff : ∀ w ∈ Ioc z z', ((0 : ℂ), w) ∉ frontier (φ '' unitBall)) :
    τ < 0 ↔ ((0 : ℂ), z') ∈ φ '' unitBall := by
  obtain ⟨h0, -, hv⟩ := isTangency_image_iff.1 hτ
  have hFd : DifferentiableAt ℝ (ballFun φ) ((0 : ℂ), z) :=
    (contDiff_ballFun φ).differentiable (by simp) _
  set Y := (fun w : ℝ => ((0 : ℂ), w)) '' Ioc z z'
  have hY : IsPreconnected Y :=
    isPreconnected_Ioc.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hd : Disjoint Y (frontier (φ '' unitBall)) := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩
    exact hoff w hw
  have hmem : ∀ {s : ℝ}, 0 < s → s < z' - z →
      ((0 : ℂ), z) + s • ((0 : ℂ), (1 : ℝ)) ∈ Y := fun {s} h0 h1 =>
    ⟨z + s, ⟨by linarith, by linarith⟩, by ext <;> simp⟩
  rcases (isBall_image φ).subset_interior_or_compl hY hd with hs | hs
  · refine iff_of_true ?_ (interior_subset (hs ⟨z', right_mem_Ioc.2 hlt, rfl⟩))
    by_contra! hle
    have hpos : 0 < fderiv ℝ (ballFun φ) ((0 : ℂ), z) (0, 1) := pos_of_mul_pos_right hv hle
    obtain ⟨s, hs', hs0⟩ := ((eventually_neg_of_fderiv_neg (F := fun y => -ballFun φ y) hFd.neg
      (by simp [h0]) (by rw [fderiv_fun_neg]; simpa using hpos)).and
      (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
    have := interior_subset (hs (hmem hs0.1 hs0.2))
    rw [image_unitBall_eq] at this
    simp only [mem_ofPred_eq] at this
    linarith
  · refine iff_of_false (fun hneg => ?_) (hs ⟨z', right_mem_Ioc.2 hlt, rfl⟩)
    obtain ⟨s, hs', hs0⟩ := ((eventually_neg_of_fderiv_neg hFd h0
      (v := ((0 : ℂ), (1 : ℝ))) (by nlinarith)).and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
    exact hs (hmem hs0.1 hs0.2) (by rw [image_unitBall_eq]; exact hs'.le)

variable {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ z₀ : ℝ}

namespace Cut.Sides

/-- The facts about the boundaries in standard coordinates. -/
theorem standard_frontier (h : Cut.standard.Sides B B₁ B₂ κ P Q) :
    (frontier B = P ∪ cylinder (Icc (-2) 2) ∪ Q ∧ frontier B₁ = Q ∪ capAbove (-2) ∧
      frontier B₂ = P ∪ capBelow 2) ∧
    frontier B ∩ cutBox κ = cylinder (Icc (-5) 5) ∧
    P ∩ cutBox κ = cylinder (Icc 2 5) ∧ Q ∩ cutBox κ = cylinder (Icc (-5) (-2)) := by
  have hid : ∀ X : Set (ℂ × ℝ), Cut.standard.map '' X = X := fun X => by
    rw [image_congr fun p _ => Cut.standard_map p, image_id']
  exact ⟨⟨by simpa using h.frontier_eq, by simpa [hid] using h.frontier_eq₁,
    by simpa [hid] using h.frontier_eq₂⟩, by simpa using h.frontier_inter_box,
    by simpa using h.upper_inter_box, by simpa using h.lower_inter_box⟩

/-- A segment over a point of the disc, off the boundary, decides membership. -/
theorem mem_iff_of_axis (hB : IsBall B) {a b : ℝ} (hab : a ≤ b)
    (hoff : ∀ w ∈ Icc a b, ((0 : ℂ), w) ∉ frontier B) :
    ((0 : ℂ), a) ∈ B ↔ ((0 : ℂ), b) ∈ B := by
  have hY : IsPreconnected ((fun w : ℝ => ((0 : ℂ), w)) '' Icc a b) :=
    isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hd : Disjoint ((fun w : ℝ => ((0 : ℂ), w)) '' Icc a b) (frontier B) := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩
    exact hoff w hw
  rcases hB.subset_interior_or_compl hY hd with hs | hs
  · exact iff_of_true (interior_subset (hs ⟨a, left_mem_Icc.2 hab, rfl⟩))
      (interior_subset (hs ⟨b, right_mem_Icc.2 hab, rfl⟩))
  · exact iff_of_false (hs ⟨a, left_mem_Icc.2 hab, rfl⟩) (hs ⟨b, right_mem_Icc.2 hab, rfl⟩)

/-- The tangencies of the lower ball on the lower side are tangencies of the whole ball, with a
factor telling whether the axis is inside both, also after moving both balls alike. -/
theorem exists_transfer_lower (h : Cut.standard.Sides B B₁ B₂ κ P Q) :
    ∃ a a₁ : ℝ, a ≠ 0 ∧ a₁ ≠ 0 ∧ (0 < a ↔ ((0 : ℂ), (0 : ℝ)) ∈ B) ∧
      (0 < a₁ ↔ ((0 : ℂ), (-5 / 2 : ℝ)) ∈ B₁) ∧
      ∀ (L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (x : ℂ × ℝ) (τ : ℝ), x ∈ Q →
        (IsTangency (L '' B) (L x) (a / a₁ * τ) ↔ IsTangency (L '' B₁) (L x) τ) := by
  obtain ⟨⟨e, e₁, -⟩, hbox, -, hQb⟩ := h.standard_frontier
  obtain ⟨φ, -, rfl⟩ := id h.isBall
  obtain ⟨φ₁, -, rfl⟩ := id h.isBall₁
  have hκ := h.pos
  have hopen : IsOpen (ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5 : ℝ) (-2)) := isOpen_ball.prod isOpen_Ioo
  have hq : ((1 : ℂ), (-5 / 2 : ℝ)) ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5 : ℝ) (-2) :=
    ⟨by simp [hκ], by norm_num, by norm_num⟩
  have hwall : ∀ y ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5 : ℝ) (-2), wallFun y = 0 → y ∈ Q := by
    rintro y hy h0
    refine (hQb.symm.subset ⟨?_, hy.2.1.le, hy.2.2.le⟩).1
    rw [wallFun, sub_eq_zero] at h0
    exact (sq_eq_one_iff.1 h0).resolve_right fun h' => by linarith [norm_nonneg y.1]
  have hseg : ∀ (R : Set (ℂ × ℝ)) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
      ((s : ℂ), (-5 / 2 : ℝ)) ∈ cutBox κ := fun _ s hs =>
    Canon.Alexander.mem_cutBox hκ.le (by simp [abs_of_nonneg hs.1, hs.2.le]) (by norm_num)
      (by norm_num)
  have hnorm : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → ‖((s : ℂ))‖ ≠ 1 := fun {s} hs => by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2.ne
  obtain ⟨a, ha, ea, ha0⟩ := exists_wall_ratio (φ := φ) (w := -5 / 2)
    (eventually_of_mem (hopen.mem_nhds hq) fun y hy h0 => by
      have : y ∈ frontier (φ '' unitBall) := e ▸ Or.inr (hwall y hy h0)
      rwa [frontier_image_unitBall] at this)
    fun s hs hm => hnorm hs (hbox.subset ⟨hm, hseg Q s hs⟩).1
  obtain ⟨a₁, ha₁, ea₁, ha₁0⟩ := exists_wall_ratio (φ := φ₁) (w := -5 / 2)
    (eventually_of_mem (hopen.mem_nhds hq) fun y hy h0 => by
      have : y ∈ frontier (φ₁ '' unitBall) := e₁ ▸ Or.inl (hwall y hy h0)
      rwa [frontier_image_unitBall] at this)
    fun s hs hm => by
      rcases e₁.subset hm with hm | hm
      · exact hnorm hs (hQb.subset ⟨hm, hseg Q s hs⟩).1
      · linarith [(Canon.Alexander.mem_capAbove_bounds hm).1.1]
  refine ⟨a, a₁, ha, ha₁, ?_, ha₁0, fun L x τ hx => ?_⟩
  · rw [ha0, mem_iff_of_axis h.isBall (show (-5 / 2 : ℝ) ≤ 0 by norm_num) fun w hw hm => ?_]
    have := (hbox.subset ⟨hm, Canon.Alexander.mem_cutBox hκ.le (by simp)
      (by linarith [hw.1]) (by linarith [hw.2])⟩).1
    simp at this
  refine IsTangency.transfer h.isPreconnected_lower (fun y hy => e ▸ Or.inr hy)
    (fun y hy => e₁ ▸ Or.inl hy) ?_ (q := ((1 : ℂ), (-5 / 2 : ℝ)))
    (hwall _ hq (by simp [wallFun])) ?_ L hx
  · intro z hz
    set Z : Set (ℂ × ℝ) := P ∪ cylinder (Icc (-2) 2) ∪ capAbove (-2)
    have hcyl : IsClosed (cylinder (Icc (-2) 2)) := (isCompact_cylinder _ _).isClosed
    have hcap : IsClosed (capAbove (-2)) :=
      (isClosed_le continuous_const continuous_snd).inter (isClosed_eq
        (continuous_fst.norm.pow 2) (Canon.Alexander.contDiff_capProfile.continuous.comp
          (continuous_snd.sub continuous_const)))
    have hZ : IsClosed Z := (h.isCompact_upper.isClosed.union hcyl).union hcap
    have hgood : ∀ y ∈ Q, y ∉ Z → ∀ᶠ p in 𝓝 y, ballFun φ₁ p = 0 → ballFun φ p = 0 := by
      intro y _ hyZ
      filter_upwards [hZ.isOpen_compl.mem_nhds hyZ] with p hp hp0
      have hf : p ∈ frontier (φ₁ '' unitBall) := by rw [frontier_image_unitBall]; exact hp0
      have : p ∈ frontier (φ '' unitBall) :=
        e ▸ Or.inr ((e₁.subset hf).resolve_right fun hc => hp (Or.inr hc))
      rwa [frontier_image_unitBall] at this
    by_cases hzZ : z ∈ Z
    swap
    · exact subset_closure ⟨hz, hgood z hz hzZ⟩
    obtain ⟨hn, hw⟩ : ‖z.1‖ = 1 ∧ z.2 = -2 := by
      rcases hzZ with (hP | hc) | hc
      · exact absurd hz (disjoint_left.1 h.disjoint hP)
      · obtain ⟨h1, h2⟩ := hQb.subset ⟨hz, cylinder_subset_cutBox hκ.le
          (Icc_subset_Icc (by norm_num) (by norm_num)) hc⟩
        exact ⟨h1, le_antisymm h2.2 hc.2.1⟩
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capAbove_bounds hc
        obtain ⟨h3, h4⟩ := hQb.subset ⟨hz, Canon.Alexander.mem_cutBox hκ.le h2
          (by linarith [h1.1]) (by linarith [h1.2])⟩
        exact ⟨h3, le_antisymm h4.2 h1.1⟩
    refine mem_closure_of_tendsto (f := fun s : ℝ => (z.1, -2 - s)) (b := 𝓝[>] 0) ?_ ?_
    · exact ((continuous_const.prodMk (continuous_const.sub continuous_id)).tendsto' 0 z
        (Prod.ext rfl (by simp [hw]))).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    have hyQ : (z.1, -2 - s) ∈ Q :=
      (hQb.symm.subset (show ((z.1, -2 - s) : ℂ × ℝ) ∈ cylinder (Icc (-5) (-2)) from
        ⟨hn, by linarith [hs.2], by linarith [hs.1]⟩)).1
    refine ⟨hyQ, hgood _ hyQ ?_⟩
    rintro ((hP | hc) | hc)
    · exact disjoint_left.1 h.disjoint hP hyQ
    · linarith [show (-2 : ℝ) ≤ -2 - s from hc.2.1, hs.1]
    · linarith [show (-2 : ℝ) ≤ -2 - s from (Canon.Alexander.mem_capAbove_bounds hc).1.1, hs.1]
  · have h' : a₁ • fderiv ℝ (ballFun φ₁) ((1 : ℂ), (-5 / 2 : ℝ)) =
        a • fderiv ℝ (ballFun φ) ((1 : ℂ), (-5 / 2 : ℝ)) := ea₁.symm.trans ea
    rw [show a / a₁ = a₁⁻¹ * a from div_eq_inv_mul a a₁, mul_smul, ← h', inv_smul_smul₀ ha₁]

/-- Where the boundary of the lower ball follows the cap, tangencies are on the axis. -/
theorem fst_eq_zero_of_lower (h : Cut.standard.Sides B B₁ B₂ κ P Q) {x : ℂ × ℝ} {τ : ℝ}
    (hτ : IsTangency B₁ x τ) (hx : ‖x.1‖ ^ 2 = capProfile (x.2 + 2))
    (hw : x.2 ∈ Ioo (-5) 5) : x.1 = 0 := by
  obtain ⟨⟨-, e₁, -⟩, -, -, hQb⟩ := h.standard_frontier
  obtain ⟨φ₁, -, rfl⟩ := id h.isBall₁
  have hκ := h.pos
  refine fst_eq_zero_of_isTangency (k := fun w => capProfile (w + 2))
    (Canon.Alexander.contDiff_capProfile.comp (contDiff_id.add contDiff_const)) hτ hx ?_
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hw] with y hy h0
  replace h0 := sub_eq_zero.1 h0
  have : y ∈ frontier (φ₁ '' unitBall) := by
    rw [e₁]
    rcases le_or_gt y.2 (-2) with hy2 | hy2
    · rw [Canon.Alexander.capProfile_of_nonpos (by linarith)] at h0
      refine Or.inl (hQb.symm.subset ⟨?_, hy.1.le, hy2⟩).1
      exact (sq_eq_one_iff.1 h0).resolve_right fun h' => by linarith [norm_nonneg y.1]
    · exact Or.inr ⟨hy2.le, by rw [h0, sub_neg_eq_add]⟩
  rwa [frontier_image_unitBall] at this

variable (h : Cut.standard.Sides B B₁ B₂ κ P Q) (hB : IsStarAt B z₀) (hQz : ∀ p ∈ Q, p.2 ≠ z₀)
include h hB hQz

/-- The signs on the free side: the inside of the lower ball is above at its tangencies there,
and its lowest point says on which side of the level of the star the axis is inside. -/
theorem free_signs :
    ∃ a : ℝ, a ≠ 0 ∧ (0 < a ↔ ((0 : ℂ), (0 : ℝ)) ∈ B) ∧ ((-5 : ℝ) - z₀) * a < 0 ∧
      ((0 : ℂ), (-5 / 2 : ℝ)) ∈ B₁ ∧ (∀ p ∈ B₁, p.2 ≤ -1) ∧
      ∀ x τ, x ∈ Q → IsTangency B₁ x τ → τ < 0 := by
  obtain ⟨a, a₁, ha, ha₁, ha0, ha₁0, htrL⟩ := h.exists_transfer_lower
  have htr : ∀ x τ, x ∈ Q → IsTangency B₁ x τ → IsTangency B x (a / a₁ * τ) := fun x τ hx hτ => by
    simpa using (htrL (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) x τ hx).2 (by simpa using hτ)
  obtain ⟨⟨e, e₁, -⟩, hbox, -, hQb⟩ := h.standard_frontier
  have hκ := h.pos
  have hK := h.isBall₁.isCompact
  have hf : frontier B₁ ⊆ B₁ := h.isBall₁.frontier_subset
  have h15 : ((1 : ℂ), (-5 : ℝ)) ∈ Q := (hQb.symm.subset ⟨by simp, by norm_num⟩).1
  have h15B : ((1 : ℂ), (-5 : ℝ)) ∈ B₁ := hf (e₁.symm.subset (Or.inl h15))
  have hside : ∀ p ∈ Q, 0 < (p.2 - z₀) * ((-5 : ℝ) - z₀) := by
    intro p hp
    by_contra hle
    have hc := h.isPreconnected_lower.image Prod.snd continuous_snd.continuousOn
    have : z₀ ∈ Prod.snd '' Q := by
      refine hc.ordConnected.uIcc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ h15) ?_
      rw [mem_uIcc]
      rcases le_total p.2 z₀ with h' | h'
      · rcases lt_or_ge (-5 : ℝ) z₀ with h'' | h''
        · exfalso
          nlinarith [lt_of_le_of_ne h' (hQz p hp)]
        · exact Or.inl ⟨h', h''⟩
      · rcases lt_or_ge z₀ (-5 : ℝ) with h'' | h''
        · exfalso
          nlinarith [lt_of_le_of_ne h' (hQz p hp).symm]
        · exact Or.inr ⟨h'', h'⟩
    obtain ⟨q, hq, hq'⟩ := this
    exact hQz q hq hq'
  have hfront : ∀ {x τ}, IsTangency B₁ x τ → x ∈ Q ∪ capAbove (-2) := by
    intro x τ hτ
    obtain ⟨φ₁, himg, h0, -⟩ := hτ
    rw [← e₁, ← himg, frontier_image_unitBall]
    exact h0
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨_, h15B⟩
    continuous_snd.continuousOn
  obtain ⟨τm, hτm, hm'⟩ := exists_isTangency_of_ge h.isBall₁ hm
    (Eventually.of_forall fun y hy => hmin hy)
  have hmQ : m ∈ Q := (hfront hm').resolve_right fun hc => by
    have := hmin h15B
    simp only [mem_ofPred_eq] at this
    linarith [(Canon.Alexander.mem_capAbove_bounds hc).1.1]
  have hneg : ∀ x τ, x ∈ Q → IsTangency B₁ x τ → τ < 0 := by
    intro x τ hx hτ
    have h1 := hB.2 x _ (htr x τ hx hτ)
    have h2 := hB.2 m _ (htr m τm hmQ hm')
    have h3 := hside x hx
    have h4 := hside m hmQ
    set c := a / a₁
    set d := (-5 : ℝ) - z₀
    have hXM : 0 < (x.2 - z₀) * (m.2 - z₀) :=
      pos_of_mul_pos_left (b := d * d) (by linarith [_root_.mul_pos h3 h4]) (mul_self_nonneg d)
    have hcc : 0 < c * c * (τ * τm) :=
      pos_of_mul_pos_right (a := (x.2 - z₀) * (m.2 - z₀)) (by linarith [_root_.mul_pos h1 h2])
        hXM.le
    exact neg_of_mul_pos_left (pos_of_mul_pos_right hcc (mul_self_nonneg c)) hτm.le
  obtain ⟨M, hM, hmax⟩ := hK.exists_isMaxOn ⟨_, h15B⟩
    continuous_snd.continuousOn
  obtain ⟨τM, hτM, hM'⟩ := exists_isTangency_of_le h.isBall₁ hM
    (Eventually.of_forall fun y hy => hmax hy)
  have hMc : M ∈ capAbove (-2) :=
    (hfront hM').resolve_left fun hq => (hneg M τM hq hM').not_ge hτM.le
  obtain ⟨hM1, -⟩ := Canon.Alexander.mem_capAbove_bounds hMc
  have hM0 : M.1 = 0 := h.fst_eq_zero_of_lower hM' (by rw [hMc.2, sub_neg_eq_add])
    ⟨by linarith [hM1.1], by linarith [hM1.2]⟩
  have hM2 : M.2 = -1 := by
    have h0 := hMc.2
    rw [hM0, Canon.Alexander.capProfile_eq_mul] at h0
    simp only [norm_zero, zero_pow two_ne_zero, zero_eq_mul,
      (Canon.Alexander.capFactor_pos _).ne', or_false] at h0
    linarith
  have hmem : ((0 : ℂ), (-5 / 2 : ℝ)) ∈ B₁ := by
    obtain ⟨φ₁, -, rfl⟩ := id h.isBall₁
    obtain ⟨h0, -, hv⟩ := isTangency_image_iff.1 hM'
    rw [show M = ((0 : ℂ), (-1 : ℝ)) from Prod.ext hM0 hM2] at h0 hv
    obtain ⟨s, hs, hs0⟩ := ((eventually_neg_of_fderiv_neg
      ((contDiff_ballFun φ₁).differentiable (by simp) _) h0
      (v := ((0 : ℂ), (-1 : ℝ))) (by
        rw [show fderiv ℝ (ballFun φ₁) ((0 : ℂ), (-1 : ℝ)) ((0 : ℂ), (-1 : ℝ)) =
          -fderiv ℝ (ballFun φ₁) ((0 : ℂ), (-1 : ℝ)) ((0 : ℂ), (1 : ℝ)) by rw [← map_neg]; simp,
          neg_neg_iff_pos]
        exact pos_of_mul_pos_right hv hτM.le)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    have hin : ((0 : ℂ), -1 - s) ∈ φ₁ '' unitBall := by
      rw [image_unitBall_eq]
      have he : ((0 : ℂ), -1 - s) = ((0 : ℂ), (-1 : ℝ)) + s • ((0 : ℂ), (-1 : ℝ)) := by
        ext <;> simp [sub_eq_add_neg]
      rw [he]
      exact hs.le
    refine (mem_iff_of_axis h.isBall₁ (show (-5 / 2 : ℝ) ≤ -1 - s by linarith [hs0.2])
      fun w hw hw' => ?_).2 hin
    rcases e₁.subset hw' with hw' | hw'
    · have := (hQb.subset ⟨hw', Canon.Alexander.mem_cutBox hκ.le (by simp)
        (by linarith [hw.1]) (by linarith [hw.2, hs0.1])⟩).1
      simp at this
    · have h2 := hw'.2
      rw [Canon.Alexander.capProfile_eq_mul] at h2
      simp only [norm_zero, zero_pow two_ne_zero, zero_eq_mul,
        (Canon.Alexander.capFactor_pos _).ne', or_false] at h2
      linarith [hw.2, hs0.1]
  have hkey : 0 < (m.2 - z₀) * (a * (τm / a₁)) := by
    rw [show a * (τm / a₁) = a / a₁ * τm by ring]
    exact hB.2 m _ (htr m τm hmQ hm')
  refine ⟨a, ha, ha0, ?_, hmem, fun p hp => (hmax hp).trans hM2.le, hneg⟩
  have h4 := hside m hmQ
  have h5 : τm / a₁ < 0 := div_neg_of_neg_of_pos hτm (ha₁0.2 hmem)
  have h6 : (m.2 - z₀) * a < 0 :=
    neg_of_mul_pos_left (b := τm / a₁) (by linarith) h5.le
  by_contra hle
  linarith [mul_neg_of_pos_of_neg h4 h6,
    mul_nonneg (mul_self_nonneg (m.2 - z₀)) (not_lt.1 hle)]

/-- **The free side is a pocket.** -/
theorem isPocket : IsPocket B₁ := by
  obtain ⟨a, -, -, -, hmem, htop, hneg⟩ := h.free_signs hB hQz
  obtain ⟨⟨-, e₁, -⟩, -, -, hQb⟩ := h.standard_frontier
  have hκ := h.pos
  have hf : frontier B₁ ⊆ B₁ := h.isBall₁.frontier_subset
  have hout : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 + κ → -5 ≤ p.2 → capProfile (p.2 + 2) < ‖p.1‖ ^ 2 →
      p ∉ B₁ := by
    intro p h1 h2 h3 hp
    have hp1 := htop p hp
    have hY : IsPreconnected ((fun w : ℝ => (p.1, w)) '' Icc p.2 5) :=
      isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
    have hd : Disjoint ((fun w : ℝ => (p.1, w)) '' Icc p.2 5) (frontier B₁) := by
      rw [disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hm
      have hlt : capProfile (w + 2) < ‖p.1‖ ^ 2 :=
        lt_of_le_of_lt (Canon.Alexander.antitone_capProfile (by linarith [hw.1])) h3
      rcases e₁.subset hm with hm | hm
      · obtain ⟨h4, h5⟩ := hQb.subset ⟨hm, mem_closedBall_zero_iff.2 h1, by linarith [hw.1], hw.2⟩
        simp only at h4 h5
        rw [Canon.Alexander.capProfile_of_nonpos (by linarith [h5.2]), h4] at hlt
        norm_num at hlt
      · have := hm.2
        simp only [sub_neg_eq_add] at this
        linarith
    rcases h.isBall₁.subset_interior_or_compl hY hd with hs | hs
    · linarith [htop _ (interior_subset (hs ⟨5, ⟨by linarith, le_rfl⟩, rfl⟩))]
    · exact hs ⟨p.2, ⟨le_rfl, by linarith⟩, rfl⟩ hp
  have hcol : ∀ p ∈ B₁, -5 ≤ p.2 → ‖p.1‖ ^ 2 ≤ capProfile (p.2 + 2) := by
    intro p hp hp5
    by_contra! hlt
    rcases le_or_gt ‖p.1‖ (1 + κ) with h1 | h1
    · exact hout p h1 hp5 hlt hp
    set K := B₁ ∩ {q | -5 ≤ q.2 ∧ 1 + κ ≤ ‖q.1‖}
    have hK : IsCompact K := h.isBall₁.isCompact.inter_right
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_const continuous_fst.norm))
    obtain ⟨M, ⟨hM, hM5, hMκ⟩, hmax⟩ :=
      hK.exists_isMaxOn ⟨p, hp, hp5, h1.le⟩ continuous_snd.continuousOn
    obtain ⟨τ, hτ, hM'⟩ := exists_isTangency_of_le h.isBall₁ hM <| by
      filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show 1 < ‖M.1‖ by linarith)] with y hy hyB
      rcases lt_or_ge y.2 (-5) with h5 | h5
      · linarith
      rcases le_or_gt (1 + κ) ‖y.1‖ with hk | hk
      · exact hmax ⟨hyB, h5, hk⟩
      · exact absurd hyB (hout y hk.le h5 (by
          nlinarith [Canon.Alexander.capProfile_le_one (y.2 + 2), show (1 : ℝ) < ‖y.1‖ from hy]))
    obtain ⟨φ₁, himg, h0, -⟩ := id hM'
    have hMf : M ∈ frontier B₁ := by rw [← himg, frontier_image_unitBall]; exact h0
    rcases e₁.subset hMf with hq | hc
    · linarith [hneg M τ hq hM']
    · linarith [(Canon.Alexander.mem_capAbove_bounds hc).2]
  have hsolid : ∀ p : ℂ × ℝ, p.2 ∈ Icc (-5 : ℝ) (-1) →
      ‖p.1‖ ^ 2 ≤ capProfile (p.2 + 2) → p ∈ B₁ := by
    rintro ⟨u, w⟩ hw hu
    rcases hu.eq_or_lt with heq | hlt
    · refine hf (e₁.symm.subset ?_)
      rcases le_or_gt w (-2) with h2 | h2
      · rw [Canon.Alexander.capProfile_of_nonpos (by linarith)] at heq
        exact Or.inl (hQb.symm.subset
          ⟨(sq_eq_one_iff.1 heq).resolve_right fun h' => by linarith [norm_nonneg u], hw.1, h2⟩).1
      · exact Or.inr ⟨h2.le, by rw [heq, sub_neg_eq_add]⟩
    -- off the boundary down to the axis
    have hoff : ∀ q : ℂ × ℝ, q.2 ∈ Icc (-5 : ℝ) (-1) → ‖q.1‖ ^ 2 < capProfile (q.2 + 2) →
        q ∉ frontier B₁ := by
      intro q hq hlt hm
      rcases e₁.subset hm with hm | hm
      · have hn : ‖q.1‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1
          (hlt.le.trans (Canon.Alexander.capProfile_le_one _))
        obtain ⟨h1, h2⟩ :=
          hQb.subset ⟨hm, Canon.Alexander.mem_cutBox hκ.le hn hq.1 (by linarith [hq.2])⟩
        rw [h1, Canon.Alexander.capProfile_of_nonpos (by linarith [h2.2])] at hlt
        norm_num at hlt
      · rw [hm.2, sub_neg_eq_add] at hlt
        exact lt_irrefl _ hlt
    have hY : IsPreconnected ((fun s : ℝ => (s • u, w)) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (by fun_prop : Continuous _).continuousOn
    have hd : Disjoint ((fun s : ℝ => (s • u, w)) '' Icc (0 : ℝ) 1) (frontier B₁) := by
      rw [disjoint_left]
      rintro _ ⟨s, hs, rfl⟩
      refine hoff _ hw (lt_of_le_of_lt ?_ hlt)
      simp only [norm_smul, Real.norm_of_nonneg hs.1, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)
    have hax : ((0 : ℂ), w) ∈ B₁ := by
      have hpos : 0 < capProfile (w + 2) := lt_of_le_of_lt (sq_nonneg _) hlt
      rcases le_total w (-5 / 2) with hle | hle
      · refine (mem_iff_of_axis h.isBall₁ hle fun v hv => hoff _
          ⟨by linarith [hw.1, hv.1], by linarith [hv.2]⟩ ?_).2 hmem
        rw [Canon.Alexander.capProfile_of_nonpos (by linarith [hv.2])]
        simp
      · refine (mem_iff_of_axis h.isBall₁ hle fun v hv => hoff _
          ⟨by linarith [hv.1], by linarith [hv.2, hw.2]⟩ ?_).1 hmem
        simpa using hpos.trans_le
          (Canon.Alexander.antitone_capProfile (show v + 2 ≤ w + 2 by linarith [hv.2]))
    rcases h.isBall₁.subset_interior_or_compl hY hd with hs | hs
    · exact interior_subset (hs ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩)
    · exact absurd hax (hs ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩)
  refine ⟨h.isBall₁, htop, hcol, hsolid, ?_, fun x τ hτ => ?_⟩
  · have heq : frontier B₁ ∩ Prod.snd ⁻¹' {(-5 / 2 : ℝ)} = sphere (0 : ℂ) 1 ×ˢ {(-5 / 2 : ℝ)} := by
      ext y
      rw [e₁, mem_prod, mem_sphere_zero_iff_norm, mem_singleton_iff]
      constructor
      · rintro ⟨hy, hz⟩
        rw [mem_preimage, mem_singleton_iff] at hz
        refine ⟨?_, hz⟩
        rcases hy with hy | hy
        · have hb := hcol y (hf (e₁ ▸ Or.inl hy)) (by linarith)
          exact (hQb.subset ⟨hy, Canon.Alexander.mem_cutBox hκ.le ((sq_le_one_iff₀
            (norm_nonneg _)).1 (hb.trans (Canon.Alexander.capProfile_le_one _)))
            (by linarith) (by linarith)⟩).1
        · linarith [(Canon.Alexander.mem_capAbove_bounds hy).1.1]
      · rintro ⟨hn, hz⟩
        exact ⟨Or.inl (hQb.symm.subset ⟨hn, by rw [hz]; norm_num⟩).1, hz⟩
    rw [heq]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).prod
      isConnected_singleton
  · obtain ⟨φ₁, himg, h0, -⟩ := id hτ
    have hxf : x ∈ frontier B₁ := by rw [← himg, frontier_image_unitBall]; exact h0
    rcases lt_or_ge x.2 (-5) with hlt | hge
    · refine mul_pos_of_neg_of_neg (by linarith) (hneg x τ ?_ hτ)
      exact (e₁.subset hxf).resolve_right fun hc => by
        linarith [(Canon.Alexander.mem_capAbove_bounds hc).1.1]
    have hb := hcol x (hf hxf) hge
    have hx1 := htop x (hf hxf)
    rcases e₁.subset hxf with hq | hc
    · obtain ⟨h1, h2⟩ := hQb.subset ⟨hq, Canon.Alexander.mem_cutBox hκ.le ((sq_le_one_iff₀
        (norm_nonneg _)).1 (hb.trans (Canon.Alexander.capProfile_le_one _))) hge (by linarith)⟩
      rcases lt_or_ge x.2 (-5 / 2) with h' | h'
      · exact mul_pos_of_neg_of_neg (by linarith) (hneg x τ hq hτ)
      · have := h.fst_eq_zero_of_lower hτ
          (by rw [h1, Canon.Alexander.capProfile_of_nonpos (by linarith [h2.2]), one_pow])
          ⟨by linarith, by linarith⟩
        rw [this, norm_zero] at h1
        norm_num at h1
    · obtain ⟨h1, -⟩ := Canon.Alexander.mem_capAbove_bounds hc
      have hx0 : x.1 = 0 := h.fst_eq_zero_of_lower hτ (by rw [hc.2, sub_neg_eq_add])
        ⟨by linarith [h1.1], by linarith⟩
      have hx2 : x.2 = -1 := by
        have h0 := hc.2
        rw [hx0, Canon.Alexander.capProfile_eq_mul] at h0
        simp only [norm_zero, zero_pow two_ne_zero, zero_eq_mul,
          (Canon.Alexander.capFactor_pos _).ne', or_false] at h0
        linarith
      refine mul_pos (by linarith) ?_
      obtain ⟨τ', hτ', htg⟩ := exists_isTangency_of_le h.isBall₁ (hf hxf)
        (Eventually.of_forall fun y hy => by rw [hx2]; exact htop y hy)
      exact pos_of_mul_pos_left (hτ.mul_pos htg) hτ'.le

/-- **The other ball keeps the star.** -/
theorem isStarAt_upper (hz : z₀ ∉ Ioo (-5) 2) : IsStarAt B₂ z₀ := by
  obtain ⟨a, ha, ha0, hka, -⟩ := h.free_signs hB hQz
  obtain ⟨⟨e, -, e₂⟩, hbox, hPb, hQb⟩ := h.standard_frontier
  obtain ⟨φ, -, rfl⟩ := id h.isBall
  obtain ⟨φ₂, -, rfl⟩ := id h.isBall₂
  have hκ := h.pos
  have h5 : z₀ < -5 ∨ 2 ≤ z₀ := by
    by_contra! hcon
    rcases hcon.1.lt_or_eq with hlt | heq
    · exact hz ⟨hlt, hcon.2⟩
    · exact hQz ((1 : ℂ), (-5 : ℝ)) (hQb.symm.subset ⟨by simp, by norm_num⟩).1 heq
  have hopen : IsOpen (ball (0 : ℂ) (1 + κ) ×ˢ Ioo (2 : ℝ) 5) := isOpen_ball.prod isOpen_Ioo
  have hq : ((1 : ℂ), (5 / 2 : ℝ)) ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (2 : ℝ) 5 :=
    ⟨by simp [hκ], by norm_num, by norm_num⟩
  have hwall : ∀ y ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (2 : ℝ) 5, wallFun y = 0 → y ∈ P := by
    rintro y hy h0
    refine (hPb.symm.subset ⟨?_, hy.2.1.le, hy.2.2.le⟩).1
    rw [wallFun, sub_eq_zero] at h0
    exact (sq_eq_one_iff.1 h0).resolve_right fun h' => by linarith [norm_nonneg y.1]
  have hsegm : ∀ s ∈ Ico (0 : ℝ) 1, ((s : ℂ), (5 / 2 : ℝ)) ∈ cutBox κ := fun s hs =>
    Canon.Alexander.mem_cutBox hκ.le (by simp [abs_of_nonneg hs.1, hs.2.le]) (by norm_num)
      (by norm_num)
  have hnorm : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → ‖((s : ℂ))‖ ≠ 1 := fun {s} hs => by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2.ne
  obtain ⟨b, hb, eb, hb0⟩ := exists_wall_ratio (φ := φ) (w := 5 / 2)
    (eventually_of_mem (hopen.mem_nhds hq) fun y hy h0 => by
      have : y ∈ frontier (φ '' unitBall) := e ▸ Or.inl (Or.inl (hwall y hy h0))
      rwa [frontier_image_unitBall] at this)
    fun s hs hm => hnorm hs (hbox.subset ⟨hm, hsegm s hs⟩).1
  obtain ⟨b₂, hb₂, eb₂, hb₂0⟩ := exists_wall_ratio (φ := φ₂) (w := 5 / 2)
    (eventually_of_mem (hopen.mem_nhds hq) fun y hy h0 => by
      have : y ∈ frontier (φ₂ '' unitBall) := e₂ ▸ Or.inl (hwall y hy h0)
      rwa [frontier_image_unitBall] at this)
    fun s hs hm => by
      rcases e₂.subset hm with hm | hm
      · exact hnorm hs (hPb.subset ⟨hm, hsegm s hs⟩).1
      · linarith [(Canon.Alexander.mem_capBelow_bounds hm).1.2]
  -- the axis is inside the whole ball near the upper wall as near the neck
  have hab : 0 < b ↔ 0 < a := by
    rw [hb0, ha0, mem_iff_of_axis h.isBall (show (0 : ℝ) ≤ 5 / 2 by norm_num) fun w hw hm => ?_]
    have := (hbox.subset ⟨hm, Canon.Alexander.mem_cutBox hκ.le (by simp)
      (by linarith [hw.1]) (by linarith [hw.2])⟩).1
    simp at this
  have hkb : ((1 : ℝ) - z₀) * b < 0 := by
    rcases h5 with h5 | h5
    · have : ¬ 0 < a := fun hpos => by nlinarith
      exact mul_neg_of_pos_of_neg (by linarith) (lt_of_le_of_ne (not_lt.1 (mt hab.1 this)) hb)
    · have : 0 < a := by
        by_contra hle
        nlinarith [lt_of_le_of_ne (not_lt.1 hle) ha]
      exact mul_neg_of_neg_of_pos (by linarith) (hab.2 this)
  -- the tangencies of the upper ball
  have hall : ∀ x τ, IsTangency (φ₂ '' unitBall) x τ → 0 < (x.2 - z₀) * (b / b₂ * τ) := by
    intro x τ hτ
    obtain ⟨hx0, -, -⟩ := isTangency_image_iff.1 hτ
    have hxf : x ∈ frontier (φ₂ '' unitBall) := by rw [frontier_image_unitBall]; exact hx0
    rcases e₂.subset hxf with hx | hx
    · refine hB.2 x _ ?_
      have key := IsTangency.transfer (φ := φ) (ψ := φ₂) (x := x) (τ := τ) (ε := b / b₂)
        h.isPreconnected_upper (fun y hy => e ▸ Or.inl (Or.inl hy))
        (fun y hy => e₂ ▸ Or.inl hy) ?_ (q := ((1 : ℂ), (5 / 2 : ℝ)))
        (hwall _ hq (by simp [wallFun])) ?_ (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) hx
      · simpa using key.2 (by simpa using hτ)
      · intro z hz'
        set Z : Set (ℂ × ℝ) := Q ∪ cylinder (Icc (-2) 2) ∪ capBelow 2
        have hcyl : IsClosed (cylinder (Icc (-2) 2)) := (isCompact_cylinder _ _).isClosed
        have hcap : IsClosed (capBelow 2) :=
          (isClosed_le continuous_snd continuous_const).inter (isClosed_eq
            (continuous_fst.norm.pow 2) (Canon.Alexander.contDiff_capProfile.continuous.comp
              (continuous_const.sub continuous_snd)))
        have hZ : IsClosed Z := (h.isCompact_lower.isClosed.union hcyl).union hcap
        have hgood : ∀ y ∈ P, y ∉ Z → ∀ᶠ p in 𝓝 y, ballFun φ₂ p = 0 → ballFun φ p = 0 := by
          intro y _ hyZ
          filter_upwards [hZ.isOpen_compl.mem_nhds hyZ] with p hp hp0
          have hf : p ∈ frontier (φ₂ '' unitBall) := by rw [frontier_image_unitBall]; exact hp0
          have : p ∈ frontier (φ '' unitBall) :=
            e ▸ Or.inl (Or.inl ((e₂.subset hf).resolve_right fun hc => hp (Or.inr hc)))
          rwa [frontier_image_unitBall] at this
        by_cases hzZ : z ∈ Z
        swap
        · exact subset_closure ⟨hz', hgood z hz' hzZ⟩
        obtain ⟨hn, hw⟩ : ‖z.1‖ = 1 ∧ z.2 = 2 := by
          rcases hzZ with (hQ | hc) | hc
          · exact absurd hQ (disjoint_left.1 h.disjoint hz')
          · obtain ⟨h1, h2⟩ := hPb.subset ⟨hz', cylinder_subset_cutBox hκ.le
              (Icc_subset_Icc (by norm_num) (by norm_num)) hc⟩
            exact ⟨h1, le_antisymm hc.2.2 h2.1⟩
          · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hc
            obtain ⟨h3, h4⟩ := hPb.subset ⟨hz', Canon.Alexander.mem_cutBox hκ.le h2
              (by linarith [h1.1]) (by linarith [h1.2])⟩
            exact ⟨h3, le_antisymm h1.2 h4.1⟩
        refine mem_closure_of_tendsto (f := fun s : ℝ => (z.1, 2 + s)) (b := 𝓝[>] 0) ?_ ?_
        · exact ((continuous_const.prodMk (continuous_const.add continuous_id)).tendsto' 0 z
            (Prod.ext rfl (by simp [hw]))).mono_left nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
        have hyP : (z.1, 2 + s) ∈ P :=
          (hPb.symm.subset (show ((z.1, 2 + s) : ℂ × ℝ) ∈ cylinder (Icc 2 5) from
            ⟨hn, by linarith [hs.1], by linarith [hs.2]⟩)).1
        refine ⟨hyP, hgood _ hyP ?_⟩
        rintro ((hQ | hc) | hc)
        · exact disjoint_left.1 h.disjoint hyP hQ
        · linarith [show 2 + s ≤ (2 : ℝ) from hc.2.2, hs.1]
        · linarith [show 2 + s ≤ (2 : ℝ) from (Canon.Alexander.mem_capBelow_bounds hc).1.2, hs.1]
      · have h' : b₂ • fderiv ℝ (ballFun φ₂) ((1 : ℂ), (5 / 2 : ℝ)) =
            b • fderiv ℝ (ballFun φ) ((1 : ℂ), (5 / 2 : ℝ)) := eb₂.symm.trans eb
        rw [show b / b₂ = b₂⁻¹ * b from div_eq_inv_mul b b₂, mul_smul, ← h', inv_smul_smul₀ hb₂]
    · -- on the cap the only tangency is at height one
      obtain ⟨hx2, -⟩ := Canon.Alexander.mem_capBelow_bounds hx
      have hfst : x.1 = 0 := by
        refine fst_eq_zero_of_isTangency (k := fun w => capProfile (2 - w))
          (Canon.Alexander.contDiff_capProfile.comp (contDiff_const.sub contDiff_id)) hτ hx.2 ?_
        filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
          (show x.2 ∈ Ioo (-5 : ℝ) 5 from ⟨by linarith [hx2.1], by linarith [hx2.2]⟩)] with y hy h0
        replace h0 := sub_eq_zero.1 h0
        have : y ∈ frontier (φ₂ '' unitBall) := by
          rw [e₂]
          rcases le_or_gt y.2 2 with hy2 | hy2
          · exact Or.inr ⟨hy2, h0⟩
          · rw [Canon.Alexander.capProfile_of_nonpos (by linarith)] at h0
            refine Or.inl (hPb.symm.subset ⟨?_, hy2.le, hy.2.le⟩).1
            exact (sq_eq_one_iff.1 h0).resolve_right fun h' => by linarith [norm_nonneg y.1]
        rwa [frontier_image_unitBall] at this
      have hx1 : x.2 = 1 := by
        have h0 := hx.2
        rw [hfst, Canon.Alexander.capProfile_eq_mul] at h0
        simp only [norm_zero, zero_pow two_ne_zero, zero_eq_mul,
          (Canon.Alexander.capFactor_pos _).ne', or_false] at h0
        linarith
      have hiff : τ < 0 ↔ 0 < b₂ := by
        rw [hb₂0]
        refine mul_neg_iff_mem_above (z := 1)
          (by rw [← hx1, ← hfst]; exact hτ) (by norm_num) fun w hw hm => ?_
        rcases e₂.subset hm with hm | hm
        · have := (hPb.subset ⟨hm, Canon.Alexander.mem_cutBox hκ.le (by simp)
            (by linarith [hw.1]) (by linarith [hw.2])⟩).1
          simp at this
        · have h0 := hm.2
          rw [Canon.Alexander.capProfile_eq_mul] at h0
          simp only [norm_zero, zero_pow two_ne_zero, zero_eq_mul,
            (Canon.Alexander.capFactor_pos _).ne', or_false] at h0
          linarith [hw.1]
      have hτ0 : τ ≠ 0 := left_ne_zero_of_mul (isTangency_image_iff.1 hτ).2.2.ne'
      rw [hx1, show (1 - z₀) * (b / b₂ * τ) = ((1 - z₀) * b) * (τ / b₂) by ring]
      refine mul_pos_of_neg_of_neg hkb ?_
      rcases lt_or_gt_of_ne hb₂ with hn | hp
      · exact div_neg_of_pos_of_neg ((not_lt.1 (mt hiff.1 hn.not_gt)).lt_of_ne hτ0.symm) hn
      · exact div_neg_of_neg_of_pos (hiff.2 hp) hp
  refine ⟨?_, fun x τ hτ => ?_⟩
  · have heq : frontier (φ₂ '' unitBall) ∩ Prod.snd ⁻¹' {z₀} =
        frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {z₀} := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
      intro hy
      rw [e, e₂]
      constructor
      · rintro (hy' | hy')
        · exact Or.inl (Or.inl hy')
        · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hy'
          have hy2 : y.2 = 2 := by rcases h5 with h5 | h5 <;> linarith [h1.1, h1.2]
          have hn := hy'.2
          rw [hy2, sub_self, Canon.Alexander.capProfile_of_nonpos le_rfl] at hn
          exact Or.inl (Or.inl (hPb.symm.subset ⟨(sq_eq_one_iff.1 hn).resolve_right
            fun h' => by linarith [norm_nonneg y.1], by rw [hy2]; norm_num⟩).1)
      · rintro ((hy' | hy') | hy')
        · exact Or.inl hy'
        · obtain ⟨hn, h1, h2⟩ := hy'
          have hy2 : y.2 = 2 := by rcases h5 with h5 | h5 <;> linarith
          exact Or.inl (hPb.symm.subset ⟨hn, by rw [hy2]; norm_num⟩).1
        · exact absurd hy (hQz y hy')
    rw [heq]
    exact hB.1
  -- the highest and the lowest point give the sign of the factor
  have hK := h.isBall₂.isCompact
  have hne : (φ₂ '' unitBall).Nonempty :=
    ⟨_, mem_image_of_mem φ₂ (show (0 : ℂ × ℝ) ∈ unitBall by
      simp [unitBall, Canon.Alexander.sqNorm])⟩
  obtain ⟨M, hM, hmax⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨τM, hτM, hM'⟩ := exists_isTangency_of_le h.isBall₂ hM
    (Eventually.of_forall fun y hy => hmax hy)
  obtain ⟨τm, hτm, hm'⟩ := exists_isTangency_of_ge h.isBall₂ hm
    (Eventually.of_forall fun y hy => hmin hy)
  have hpos : 0 < b / b₂ := by
    by_contra hle
    have h1 := hall M τM hM'
    have h2 := hall m τm hm'
    have h3 : m.2 ≤ M.2 := hmin hM
    have h4 : M.2 - z₀ < 0 := by
      by_contra! hge
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hτM.le]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hle) hτm.le]
  refine pos_of_mul_pos_left (b := b / b₂) ?_ hpos.le
  calc (0 : ℝ) < (x.2 - z₀) * (b / b₂ * τ) := hall x τ hτ
    _ = (x.2 - z₀) * τ * (b / b₂) := by ring

end Cut.Sides

end HandleCalculus.Gamma4

end

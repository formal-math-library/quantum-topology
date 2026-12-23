/-
Germs of homeomorphisms of the plane that preserve the real line.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Straighten
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extending a germ that preserves the real line

An injective continuous map of a closed disc about the origin that keeps the real diameter real,
in its direction, and the two half discs on their sides extends to a homeomorphism of the plane
which preserves the real line and moves no point off a given larger disc.  On each side this is the
Schoenflies theorem for the half disc cut by a smaller half circle.

## Main results

* `Jordan.image_cell_eq`: an embedding of a closed Jordan domain maps it onto the closed domain
  of the image curve.
* `Jordan.exists_homeomorph_extend_lineGerm`: the extension.
-/

open Set Metric Topology
open scoped ComplexConjugate

namespace Jordan

/-- An embedding of a closed Jordan domain maps it onto the closed domain of the image curve. -/
theorem image_cell_eq {J : Set ℂ} (hJ : IsJordanCurve J) {f : ℂ → ℂ} (hf : ContinuousOn f (cell J))
    (hi : InjOn f (cell J)) : IsJordanCurve (f '' J) ∧ f '' cell J = cell (f '' J) := by
  have hJc : J ⊆ cell J := fun z hz => Or.inr hz
  have hJ' : IsJordanCurve (f '' J) := by
    obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
    exact ⟨f ∘ γ, hf.comp_continuous hγ fun t => hJc (mem_range_self t),
      fun a b h => hγi (hi (hJc (mem_range_self a)) (hJc (mem_range_self b)) h), range_comp f γ⟩
  refine ⟨hJ', ?_⟩
  have hU : IsOpen (f '' inside J) := Complex.isOpen_image_of_continuousOn_of_injOn
    hJ.isOpen_inside (hf.mono subset_union_left) (hi.mono subset_union_left)
  have hin : inside (f '' J) = f '' inside J := by
    refine hJ'.inside_eq_of_frontier_subset hU
      (hJ.isConnected_inside.image f (hf.mono subset_union_left))
      (((hJ.isCompact_cell.image_of_continuousOn hf).isBounded).subset
        (image_mono subset_union_left)) ?_ ?_
    · intro y hy
      rw [hU.frontier_eq] at hy
      obtain ⟨x, hx | hx, rfl⟩ := closure_minimal (image_mono subset_union_left)
        (hJ.isCompact_cell.image_of_continuousOn hf).isClosed hy.1
      · exact absurd (mem_image_of_mem f hx) hy.2
      · exact mem_image_of_mem f hx
    · rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
      rw [hi (Or.inr hy) (Or.inl hx) h] at hy
      exact disjoint_left.1 (disjoint_inside J) hx hy
  simp only [cell, image_union, hin]

/-- The closed upper half disc. -/
private def upperDisc (s : ℝ) : Set ℂ :=
  closedBall 0 s ∩ {z | 0 ≤ z.im}

private theorem mem_upperDisc {s : ℝ} {z : ℂ} : z ∈ upperDisc s ↔ ‖z‖ ≤ s ∧ 0 ≤ z.im := by
  simp [upperDisc]

private theorem ofReal_mem_upperDisc {s x : ℝ} : (x : ℂ) ∈ upperDisc s ↔ x ∈ Icc (-s) s := by
  simp [mem_upperDisc, abs_le]

/-- The upper half circle. -/
private def upperArc (s : ℝ) : Set ℂ :=
  {z | ‖z‖ = s ∧ 0 ≤ z.im}

private theorem isArc_upperArc {s : ℝ} (hs : 0 < s) :
    IsArc (upperArc s) ((-s : ℝ) : ℂ) ((s : ℝ) : ℂ) := by
  set γ : ℝ → ℂ := fun t => (s : ℂ) * Circle.exp (Real.pi * (1 - t)) with hγ
  have hc : Continuous γ := continuous_const.mul
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))
  have him : ∀ t, (γ t).im = s * Real.sin (Real.pi * (1 - t)) ∧
      (γ t).re = s * Real.cos (Real.pi * (1 - t)) := fun t => by
    constructor <;>
      simp only [hγ, Circle.coe_exp, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  refine ⟨γ, hc.continuousOn, fun a ha b hb h => ?_, ?_, ?_, ?_⟩
  · have hre := congrArg Complex.re h
    rw [(him a).2, (him b).2] at hre
    have h' := Real.injOn_cos
      ⟨by nlinarith [Real.pi_pos, ha.2], by nlinarith [Real.pi_pos, ha.1]⟩
      ⟨by nlinarith [Real.pi_pos, hb.2], by nlinarith [Real.pi_pos, hb.1]⟩
      (mul_left_cancel₀ hs.ne' hre)
    linarith [mul_left_cancel₀ Real.pi_pos.ne' h']
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨by simp [hγ, abs_of_pos hs, -Circle.coe_exp, Circle.norm_coe], ?_⟩
      rw [(him t).1]
      exact mul_nonneg hs.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos, ht.2]) (by nlinarith [Real.pi_pos, ht.1]))
    · rintro ⟨hz, hz'⟩
      have h0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hz'
      refine ⟨1 - z.arg / Real.pi, ⟨?_, ?_⟩, ?_⟩
      · have := Complex.arg_le_pi z
        rw [sub_nonneg, div_le_one Real.pi_pos]
        exact this
      · have := div_nonneg h0 Real.pi_pos.le
        linarith
      · simp only [hγ]
        rw [show Real.pi * (1 - (1 - z.arg / Real.pi)) = z.arg by
          field_simp; ring, ← hz, Circle.coe_exp]
        exact Complex.norm_mul_exp_arg_mul_I z
  · refine Complex.ext ?_ ?_ <;> simp [(him 0).1, (him 0).2]
  · refine Complex.ext ?_ ?_ <;> simp [(him 1).1, (him 1).2]

private theorem isArc_ofReal {a b : ℝ} (h : a < b) :
    IsArc (Complex.ofReal '' Icc a b) (a : ℂ) (b : ℂ) :=
  IsArc.of_Icc h Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn

private theorem cell_halfDisc {s : ℝ} (hs : 0 < s) :
    IsJordanCurve (Complex.ofReal '' Icc (-s) s ∪ upperArc s) ∧
      inside (Complex.ofReal '' Icc (-s) s ∪ upperArc s) = ball 0 s ∩ {z | 0 < z.im} ∧
      cell (Complex.ofReal '' Icc (-s) s ∪ upperArc s) = upperDisc s := by
  have hJ := (isArc_ofReal (show -s < s by linarith)).isJordanCurve_union
    (isArc_upperArc hs).symm (by
      ext z
      constructor
      · rintro ⟨⟨x, -, rfl⟩, hx, -⟩
        rw [Complex.norm_real, Real.norm_eq_abs] at hx
        rcases abs_choice x with h | h <;> rw [h] at hx
        · exact Or.inr (by simp [hx])
        · exact Or.inl (by simp [← hx])
      · rintro (rfl | rfl)
        · exact ⟨mem_image_of_mem _ (left_mem_Icc.2 (by linarith)), by simp [abs_of_pos hs],
            by simp⟩
        · exact ⟨mem_image_of_mem _ (right_mem_Icc.2 (by linarith)), by simp [abs_of_pos hs],
            by simp⟩)
  have hU : IsOpen (ball (0 : ℂ) s ∩ {z | 0 < z.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hin : inside (Complex.ofReal '' Icc (-s) s ∪ upperArc s) =
      ball 0 s ∩ {z | 0 < z.im} := by
    refine hJ.inside_eq_of_frontier_subset hU
      ⟨⟨(s / 2 : ℝ) * Complex.I, by simp [abs_of_pos hs, hs], by simp [hs]⟩,
        ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected⟩
      (isBounded_ball.subset inter_subset_left) ?_ ?_
    · intro z hz
      rw [hU.frontier_eq] at hz
      have hzK : ‖z‖ ≤ s ∧ 0 ≤ z.im := by
        have h := closure_inter_subset_inter_closure _ _ hz.1
        rw [closure_ball (0 : ℂ) hs.ne'] at h
        exact ⟨mem_closedBall_zero_iff.1 h.1,
          closure_lt_subset_le continuous_const Complex.continuous_im h.2⟩
      rcases hzK.2.eq_or_lt with h | h
      · refine Or.inl ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans hzK.1),
          Complex.ext (by simp) (by simp [← h])⟩
      · refine Or.inr ⟨hzK.1.antisymm (le_of_not_gt fun h' => hz.2 ⟨?_, h⟩), hzK.2⟩
        exact mem_ball_zero_iff.2 h'
    · rw [disjoint_left]
      rintro z hz (⟨x, -, rfl⟩ | hz')
      · simp at hz
      · exact (mem_ball_zero_iff.1 hz.1).ne hz'.1
  refine ⟨hJ, hin, ?_⟩
  ext z
  rw [cell, hin, mem_upperDisc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨x, hx, rfl⟩ | ⟨h1, h2⟩)
    · exact ⟨(mem_ball_zero_iff.1 h1).le, le_of_lt h2⟩
    · exact ⟨by simpa [abs_le] using hx, by simp⟩
    · exact ⟨h1.le, h2⟩
  · rintro ⟨h1, h2⟩
    rcases h2.eq_or_lt with h | h
    · exact Or.inr (Or.inl ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans h1),
        Complex.ext (by simp) (by simp [← h])⟩)
    rcases h1.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr ⟨h', h2⟩)
    · exact Or.inl ⟨mem_ball_zero_iff.2 h', h⟩

private theorem exists_extend_upper {G : ℂ → ℂ} {ψ : ℝ → ℝ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ContinuousOn G (upperDisc r)) (hi : InjOn G (upperDisc r))
    (hup : ∀ z ∈ upperDisc r, 0 < z.im → 0 < (G z).im) (hR : ∀ z ∈ upperDisc r, ‖G z‖ < R)
    (hψ : Continuous ψ) (hψm : StrictMonoOn ψ (Icc (-R) R)) (hψR : ψ R = R)
    (hψR' : ψ (-R) = -R) (hGψ : ∀ x ∈ Icc (-r) r, G x = ψ x) :
    ∃ H : ℂ → ℂ, ContinuousOn H (upperDisc R) ∧ InjOn H (upperDisc R) ∧
      H '' upperDisc R = upperDisc R ∧ EqOn H G (upperDisc r) ∧
      (∀ z ∈ upperDisc R, ‖z‖ = R → H z = z) ∧ ∀ x ∈ Icc (-R) R, H (x : ℂ) = ψ x := by
  classical
  obtain ⟨hJ, hJin, hJcell⟩ := cell_halfDisc (hr.trans hrR)
  obtain ⟨hJr, -, hJrcell⟩ := cell_halfDisc hr
  set J := Complex.ofReal '' Icc (-R) R ∪ upperArc R
  set J₁ := Complex.ofReal '' Icc (-r) r with hJ₁
  set J₂ := Complex.ofReal '' Icc (-R) (-r) ∪ upperArc R ∪ Complex.ofReal '' Icc r R with hJ₂
  have hrI : Icc (-r) r ⊆ Icc (-R) R := Icc_subset_Icc (by linarith) hrR.le
  have hJ₂arc : IsArc J₂ ((-r : ℝ) : ℂ) ((r : ℝ) : ℂ) := by
    refine ((isArc_ofReal (show -R < -r by linarith)).symm.union (isArc_upperArc (hr.trans hrR))
      ?_).union (isArc_ofReal hrR).symm ?_
    · ext z
      refine ⟨fun ⟨⟨x, hx, hxz⟩, hz, _⟩ => ?_, fun hz => ?_⟩
      · subst hxz
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hx.2])] at hz
        simp [← hz]
      · rw [mem_singleton_iff.1 hz]
        exact ⟨mem_image_of_mem _ (left_mem_Icc.2 (by linarith)),
          by simp [abs_of_pos (hr.trans hrR)], by simp⟩
    · ext z
      refine ⟨fun h => ?_, fun hz => ?_⟩
      · obtain ⟨h | h, x, hx, rfl⟩ := h
        · obtain ⟨y, hy, hxy⟩ := h
          rw [Complex.ofReal_inj] at hxy
          linarith [hy.2, hx.1, hxy]
        · have := h.1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hx.1])] at this
          simp [this]
      · rw [mem_singleton_iff.1 hz]
        exact ⟨Or.inr ⟨by simp [abs_of_pos (hr.trans hrR)], by simp⟩,
          mem_image_of_mem _ (right_mem_Icc.2 hrR.le)⟩
  have hcut : IsCut J J₁ J₂ (upperArc r) ((-r : ℝ) : ℂ) ((r : ℝ) : ℂ) := by
    refine ⟨hJ, isArc_ofReal (by linarith), hJ₂arc, ?_, ?_, isArc_upperArc hr, ?_⟩
    · ext z
      constructor
      · rintro (⟨x, hx, rfl⟩ | (⟨x, hx, rfl⟩ | h) | ⟨x, hx, rfl⟩)
        · exact Or.inl (mem_image_of_mem _ (hrI hx))
        · exact Or.inl (mem_image_of_mem _ ⟨hx.1, by linarith [hx.2]⟩)
        · exact Or.inr h
        · exact Or.inl (mem_image_of_mem _ ⟨by linarith [hx.1], hx.2⟩)
      · rintro (⟨x, hx, rfl⟩ | h)
        · rcases le_total x (-r) with h | h
          · exact Or.inr (Or.inl (Or.inl (mem_image_of_mem _ ⟨hx.1, h⟩)))
          rcases le_total x r with h' | h'
          · exact Or.inl (mem_image_of_mem _ ⟨h, h'⟩)
          · exact Or.inr (Or.inr (mem_image_of_mem _ ⟨h', hx.2⟩))
        · exact Or.inr (Or.inl (Or.inr h))
    · ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, (⟨y, hy, hxy⟩ | h) | ⟨y, hy, hxy⟩⟩
        · rw [Complex.ofReal_inj] at hxy
          exact Or.inl (by rw [show x = -r by linarith [hx.1, hy.2]])
        · have := h.1
          rw [Complex.norm_real, Real.norm_eq_abs] at this
          have := abs_le.2 hx
          linarith
        · rw [Complex.ofReal_inj] at hxy
          exact Or.inr (by rw [mem_singleton_iff, show x = r by linarith [hx.2, hy.1]])
      · rintro (rfl | rfl)
        · exact ⟨mem_image_of_mem _ (left_mem_Icc.2 (by linarith)), hJ₂arc.left_mem⟩
        · exact ⟨mem_image_of_mem _ (right_mem_Icc.2 (by linarith)), hJ₂arc.right_mem⟩
    · rintro z ⟨hz, hz'⟩
      rcases hz'.eq_or_lt with h | h
      · refine Or.inr ?_
        have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
        rw [hzr, Complex.norm_real, Real.norm_eq_abs] at hz
        rcases abs_choice z.re with e | e <;> rw [e] at hz
        · exact Or.inr (by rw [mem_singleton_iff, hzr, hz])
        · exact Or.inl (by rw [hzr, show z.re = -r by linarith])
      · exact Or.inl (hJin ▸ ⟨mem_ball_zero_iff.2 (hz ▸ hrR), h⟩)
  -- the map of the outer curve
  let h₀ : ℂ → ℂ := fun z => if z.im = 0 then (ψ z.re : ℂ) else z
  have h₀real : ∀ x : ℝ, h₀ x = ψ x := fun x => by simp [h₀]
  have h₀arc : ∀ z ∈ upperArc R, h₀ z = z := fun z hz => by
    by_cases h : z.im = 0
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      have hn := hz.1
      rw [hzr, Complex.norm_real, Real.norm_eq_abs] at hn
      rw [hzr, h₀real, Complex.ofReal_inj]
      rcases abs_choice z.re with e | e <;> rw [e] at hn
      · rw [hn, hψR]
      · rw [show z.re = -R by linarith, hψR']
    · simp [h₀, h]
  have hψI : ψ '' Icc (-R) R = Icc (-R) R := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hψR' ▸ hψm.monotoneOn (left_mem_Icc.2 (by linarith)) hx hx.1,
        hψR ▸ hψm.monotoneOn hx (right_mem_Icc.2 (by linarith)) hx.2⟩
    · exact intermediate_value_Icc (by linarith) hψ.continuousOn (by rwa [hψR', hψR])
  have h₀c : ContinuousOn h₀ J := by
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed
      (isArc_upperArc (hr.trans hrR)).isCompact.isClosed
    · exact (Complex.continuous_ofReal.comp (hψ.comp Complex.continuous_re)).continuousOn.congr
        fun z hz => by obtain ⟨x, -, rfl⟩ := hz; simp [h₀real]
    · exact continuousOn_id.congr h₀arc
  have h₀i : InjOn h₀ J := by
    have key : ∀ x ∈ Icc (-R) R, ∀ z ∈ upperArc R, (ψ x : ℂ) = z → (x : ℂ) = z := by
      intro x hx z hz e
      subst e
      rcases abs_choice (ψ x) with e | e <;>
        have hn := hz.1 <;> rw [Complex.norm_real, Real.norm_eq_abs, e] at hn
      · rw [hψm.injOn hx (right_mem_Icc.2 (by linarith)) (hn.trans hψR.symm), hψR]
      · rw [hψm.injOn hx (left_mem_Icc.2 (by linarith)) ((show ψ x = -R by linarith).trans
          hψR'.symm), hψR']
    rintro a (⟨x, hx, rfl⟩ | ha) b (⟨y, hy, rfl⟩ | hb) hab
    · rw [h₀real, h₀real, Complex.ofReal_inj] at hab
      rw [hψm.injOn hx hy hab]
    · rw [h₀real, h₀arc b hb] at hab
      exact key x hx b hb hab
    · rw [h₀real, h₀arc a ha] at hab
      exact (key y hy a ha hab.symm).symm
    · rwa [h₀arc a ha, h₀arc b hb] at hab
  have h₀J : h₀ '' J = J := by
    rw [image_union, (show EqOn h₀ id (upperArc R) from h₀arc).image_eq, image_id, image_image]
    simp only [h₀real]
    rw [← image_image Complex.ofReal ψ, hψI]
  have hLr : upperArc r ⊆ upperDisc r := fun z hz => mem_upperDisc.2 ⟨hz.1.le, hz.2⟩
  have hend : ∀ x ∈ Icc (-r) r, h₀ (x : ℂ) = G x := fun x hx => by rw [h₀real, hGψ x hx]
  have hm : -r ∈ Icc (-r) r := left_mem_Icc.2 (by linarith)
  have hp : r ∈ Icc (-r) r := right_mem_Icc.2 (by linarith)
  have hLim : ∀ z ∈ upperArc r, z = ((-r : ℝ) : ℂ) ∨ z = ((r : ℝ) : ℂ) ∨ 0 < z.im := fun z hz => by
    rcases hcut.subset hz with h | h | h
    · exact Or.inr (Or.inr (hJin ▸ h : z ∈ ball 0 R ∩ {z | 0 < z.im}).2)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hcut' : IsCut J (h₀ '' J₁) (h₀ '' J₂) (G '' upperArc r) (h₀ ((-r : ℝ) : ℂ))
      (h₀ ((r : ℝ) : ℂ)) := by
    refine ⟨hJ, hcut.left.image (h₀c.mono ?_) (h₀i.mono ?_),
      hcut.right.image (h₀c.mono ?_) (h₀i.mono ?_), ?_, ?_, ?_, ?_⟩
    iterate 2 exact hcut.union_eq ▸ subset_union_left
    iterate 2 exact hcut.union_eq ▸ subset_union_right
    · rw [← image_union, hcut.union_eq, h₀J]
    · rw [← h₀i.image_inter (hcut.union_eq ▸ subset_union_left)
        (hcut.union_eq ▸ subset_union_right), hcut.inter_eq, image_pair]
    · rw [hend _ hm, hend _ hp]
      exact hcut.arc.image (hG.mono hLr) (hi.mono hLr)
    · rintro _ ⟨z, hz, rfl⟩
      rcases hLim z hz with rfl | rfl | h
      · exact Or.inr (Or.inl (hend _ hm).symm)
      · exact Or.inr (Or.inr (hend _ hp).symm)
      · exact Or.inl (hJin ▸ ⟨mem_ball_zero_iff.2 (hR z (hLr hz)), hup z (hLr hz) h⟩)
  -- the outer cell, and the glued map
  obtain ⟨H₂, hH₂c, hH₂i, hH₂img, hH₂J, hH₂L⟩ := hcut.symm.exists_homeomorph_cell_left
    hcut'.symm h₀c h₀i rfl rfl rfl (hG.mono hLr) (hi.mono hLr) rfl (hend _ hm).symm
    (hend _ hp).symm
  have hcellr : cell (J₁ ∪ upperArc r) = upperDisc r := hJrcell
  have himg₁ : G '' cell (J₁ ∪ upperArc r) = cell (h₀ '' J₁ ∪ G '' upperArc r) := by
    rw [(image_cell_eq hJr (hJrcell ▸ hG) (hJrcell ▸ hi)).2, image_union]
    congr 2
    exact image_congr fun z hz => by obtain ⟨x, hx, rfl⟩ := hz; exact (hend x hx).symm
  obtain ⟨H, hHc, hHi, hHimg, hH₁, hH₂⟩ := hcut.exists_glue hcut' (hcellr ▸ hG) (hcellr ▸ hi)
    himg₁ hH₂c hH₂i hH₂img hH₂L.symm rfl
  rw [hJcell] at hHc hHi hHimg
  rw [hcellr] at hH₁
  have hHJ : ∀ z ∈ J, H z = h₀ z := fun z hz => by
    rw [← hcut.union_eq] at hz
    rcases hz with ⟨x, hx, rfl⟩ | hz
    · rw [hH₁ (ofReal_mem_upperDisc.2 hx), hend x hx]
    · exact (hH₂ (Or.inr (Or.inl hz))).trans (hH₂J hz)
  refine ⟨H, hHc, hHi, hHimg, hH₁, fun z hz hzn => ?_, fun x hx => ?_⟩
  · have hzA : z ∈ upperArc R := ⟨hzn, hz.2⟩
    rw [hHJ z (Or.inr hzA), h₀arc z hzA]
  · rw [hHJ _ (Or.inl (mem_image_of_mem _ hx)), h₀real]

/-- **A germ that preserves the real line extends.**  An injective continuous map of a closed
disc about the origin that keeps the real diameter real, in its direction, and the two sides, is
the restriction of a homeomorphism of the plane that preserves the real line and fixes every point
off a larger disc containing the image. -/
theorem exists_homeomorph_extend_lineGerm {G : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ContinuousOn G (closedBall 0 r)) (hi : InjOn G (closedBall 0 r))
    (hup : ∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → 0 < (G z).im)
    (hdown : ∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → (G z).im < 0)
    (hline : ∀ z ∈ closedBall (0 : ℂ) r, z.im = 0 → (G z).im = 0)
    (hR : MapsTo G (closedBall 0 r) (ball 0 R))
    (hdir : (G ((-r : ℝ) : ℂ)).re < (G ((r : ℝ) : ℂ)).re) :
    ∃ Φ : ℂ ≃ₜ ℂ, EqOn Φ G (closedBall 0 r) ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧
      ∀ z, (Φ z).im = 0 ↔ z.im = 0 := by
  classical
  set g : ℝ → ℝ := fun x => (G x).re with hg
  have hIm : ∀ {x : ℝ}, x ∈ Icc (-r) r → (x : ℂ) ∈ closedBall (0 : ℂ) r := fun hx => by
    simpa [abs_le] using hx
  have hgG : ∀ x ∈ Icc (-r) r, G x = (g x : ℂ) := fun x hx =>
    Complex.ext (by simp [hg]) (by simpa using hline _ (hIm hx) (Complex.ofReal_im x))
  have hgc : ContinuousOn g (Icc (-r) r) := Complex.continuous_re.comp_continuousOn
    (hG.comp Complex.continuous_ofReal.continuousOn fun x hx => hIm hx)
  have hgi : InjOn g (Icc (-r) r) := fun x hx y hy h =>
    Complex.ofReal_inj.1 (hi (hIm hx) (hIm hy) (by rw [hgG x hx, hgG y hy, h]))
  have hgm : StrictMonoOn g (Icc (-r) r) :=
    hgc.strictMonoOn_of_injOn_Icc (by linarith) hdir.le hgi
  have hgR : ∀ x ∈ Icc (-r) r, -R < g x ∧ g x < R := fun x hx =>
    abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 (hR (hIm hx))))
  obtain ⟨hm₁, hm₂⟩ := hgR _ (left_mem_Icc.2 (by linarith))
  obtain ⟨hp₁, hp₂⟩ := hgR _ (right_mem_Icc.2 (by linarith))
  set k₁ := (g (-r) + R) / (R - r) with hk₁
  set k₂ := (R - g r) / (R - r) with hk₂
  have hk₁0 : 0 < k₁ := div_pos (by linarith) (by linarith)
  have hk₂0 : 0 < k₂ := div_pos (by linarith) (by linarith)
  -- the map of the diameter of the large disc
  set ψ : ℝ → ℝ := fun x => g (max (-r) (min r x)) + k₁ * min (x + r) 0 + k₂ * max (x - r) 0
    with hψdef
  have hclamp : ∀ x : ℝ, max (-r) (min r x) ∈ Icc (-r) r := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψ : Continuous ψ :=
    ((hgc.comp_continuous (by fun_prop) hclamp).add (by fun_prop)).add (by fun_prop)
  have hψm : StrictMonoOn ψ (Icc (-R) R) := by
    intro x _ y _ hxy
    have h1 : g (max (-r) (min r x)) ≤ g (max (-r) (min r y)) :=
      hgm.monotoneOn (hclamp x) (hclamp y) (max_le_max le_rfl (min_le_min le_rfl hxy.le))
    have h2 : k₁ * min (x + r) 0 ≤ k₁ * min (y + r) 0 :=
      mul_le_mul_of_nonneg_left (min_le_min (by linarith) le_rfl) hk₁0.le
    have h3 : k₂ * max (x - r) 0 ≤ k₂ * max (y - r) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hk₂0.le
    rcases lt_or_ge x (-r) with hx | hx
    · have : k₁ * min (x + r) 0 < k₁ * min (y + r) 0 := mul_lt_mul_of_pos_left
        (lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_left _ _).trans_lt
          (by linarith))) hk₁0
      simp only [hψdef]
      linarith
    rcases lt_or_ge r y with hy | hy
    · have : k₂ * max (x - r) 0 < k₂ * max (y - r) 0 := mul_lt_mul_of_pos_left
        (max_lt (lt_max_of_lt_left (by linarith)) (lt_max_of_lt_left (by linarith))) hk₂0
      simp only [hψdef]
      linarith
    · have : g (max (-r) (min r x)) < g (max (-r) (min r y)) := hgm (hclamp x) (hclamp y) (by
        rw [min_eq_right (by linarith), min_eq_right hy, max_eq_right hx,
          max_eq_right (by linarith)]
        exact hxy)
      simp only [hψdef]
      linarith
  have hψR : ψ R = R := by
    simp only [hψdef, min_eq_left hrR.le, max_eq_right (show -r ≤ r by linarith),
      min_eq_right (show 0 ≤ R + r by linarith), max_eq_left (show 0 ≤ R - r by linarith),
      mul_zero, add_zero, hk₂, div_mul_cancel₀ _ (show R - r ≠ 0 by linarith)]
    ring
  have hψR' : ψ (-R) = -R := by
    simp only [hψdef, min_eq_right (show -R ≤ r by linarith), max_eq_left (show -R ≤ -r by linarith),
      min_eq_left (show -R + r ≤ 0 by linarith), max_eq_right (show -R - r ≤ 0 by linarith),
      mul_zero, add_zero, hk₁]
    have hne : R - r ≠ 0 := by linarith
    rw [show -R + r = -(R - r) by ring, mul_neg, div_mul_cancel₀ _ hne]
    ring
  have hψg : ∀ x ∈ Icc (-r) r, ψ x = g x := fun x hx => by
    simp only [hψdef, min_eq_right hx.2, max_eq_right hx.1,
      min_eq_right (show 0 ≤ x + r by linarith [hx.1]),
      max_eq_right (show x - r ≤ 0 by linarith [hx.2]), mul_zero, add_zero]
  have hK : upperDisc r ⊆ closedBall (0 : ℂ) r := inter_subset_left
  obtain ⟨H, hHc, hHi, hHimg, hHG, hHn, hHψ⟩ := exists_extend_upper hr hrR (hG.mono hK)
    (hi.mono hK) (fun z hz => hup z (hK hz)) (fun z hz => mem_ball_zero_iff.1 (hR (hK hz)))
    hψ hψm hψR hψR' fun x hx => by rw [hgG x hx, hψg x hx]
  have hconj : MapsTo conj (upperDisc r) (closedBall (0 : ℂ) r) := fun z hz => by
    simpa [mem_closedBall_zero_iff] using (mem_upperDisc.1 hz).1
  obtain ⟨H', hH'c, hH'i, hH'img, hH'G, hH'n, hH'ψ⟩ := exists_extend_upper
    (G := fun z => conj (G (conj z))) hr hrR
    (Complex.continuous_conj.comp_continuousOn (hG.comp Complex.continuous_conj.continuousOn hconj))
    (fun a ha b hb h => (starRingEnd ℂ).injective (hi (hconj ha) (hconj hb)
      ((starRingEnd ℂ).injective h)))
    (fun z hz h => by simpa using hdown _ (hconj hz) (by simpa using h))
    (fun z hz => by simpa using mem_ball_zero_iff.1 (hR (hconj hz)))
    hψ hψm hψR hψR' fun x hx => by
      rw [Complex.conj_ofReal, hgG x hx, Complex.conj_ofReal, hψg x hx]
  -- the points of the diameter are the only ones sent to the real line
  have hψI : ∀ y ∈ Icc (-R) R, ∃ x ∈ Icc (-R) R, ψ x = y := fun y hy =>
    intermediate_value_Icc (by linarith) hψ.continuousOn (by rwa [hψR', hψR])
  have hreal : ∀ {K : ℂ → ℂ}, InjOn K (upperDisc R) → K '' upperDisc R = upperDisc R →
      (∀ x ∈ Icc (-R) R, K (x : ℂ) = ψ x) →
      ∀ z ∈ upperDisc R, ((K z).im = 0 ↔ z.im = 0) := by
    intro K hKi hKimg hKψ z hz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hKz : K z ∈ upperDisc R := hKimg ▸ mem_image_of_mem K hz
      have hKr : K z = ((K z).re : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [hKr] at hKz
      obtain ⟨x, hx, he⟩ := hψI _ (ofReal_mem_upperDisc.1 hKz)
      rw [hKi hz (ofReal_mem_upperDisc.2 hx) (by rw [hKψ x hx, he, ← hKr])]
      simp
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [hzr, hKψ _ (ofReal_mem_upperDisc.1 (hzr ▸ hz))]
      simp
  have hHim : ∀ z ∈ upperDisc R, H z ∈ upperDisc R := fun z hz => hHimg ▸ mem_image_of_mem H hz
  have hH'im : ∀ z ∈ upperDisc R, H' z ∈ upperDisc R := fun z hz =>
    hH'img ▸ mem_image_of_mem H' hz
  let f : ℂ → ℂ := fun z =>
    if R ≤ ‖z‖ then z else if 0 ≤ z.im then H z else conj (H' (conj z))
  have hf1 : ∀ z, R ≤ ‖z‖ → f z = z := fun z h => if_pos h
  have hf2 : ∀ z ∈ upperDisc R, f z = H z := fun z hz => by
    by_cases h : R ≤ ‖z‖
    · rw [hf1 z h, hHn z hz ((mem_upperDisc.1 hz).1.antisymm h)]
    · simp [f, h, (mem_upperDisc.1 hz).2]
  have hf3 : ∀ z, conj z ∈ upperDisc R → f z = conj (H' (conj z)) := fun z hz => by
    obtain ⟨hn, hz'⟩ := mem_upperDisc.1 hz
    rw [Complex.norm_conj] at hn
    rw [Complex.conj_im, neg_nonneg] at hz'
    by_cases h : R ≤ ‖z‖
    · rw [hf1 z h, hH'n _ hz (by rw [Complex.norm_conj]; exact hn.antisymm h), Complex.conj_conj]
    by_cases h' : 0 ≤ z.im
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz'.antisymm h'])
      have hx : z.re ∈ Icc (-R) R := abs_le.1 ((Complex.abs_re_le_norm z).trans hn)
      rw [hzr, hf2 _ (ofReal_mem_upperDisc.2 hx), Complex.conj_ofReal, hHψ _ hx, hH'ψ _ hx,
        Complex.conj_ofReal]
    · simp [f, h, h']
  have hcase : ∀ z, R ≤ ‖z‖ ∨ (z ∈ upperDisc R) ∨ conj z ∈ upperDisc R := fun z => by
    rcases le_total R ‖z‖ with h | h
    · exact Or.inl h
    rcases le_total 0 z.im with h' | h'
    · exact Or.inr (Or.inl (mem_upperDisc.2 ⟨h, h'⟩))
    · exact Or.inr (Or.inr (mem_upperDisc.2 ⟨by simpa using h, by simpa using h'⟩))
  have hfc : Continuous f := by
    have hU : IsClosed (upperDisc R) :=
      isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)
    have h := ((continuousOn_id (s := {z : ℂ | R ≤ ‖z‖})).congr hf1).union_of_isClosed
      ((hHc.congr hf2).union_of_isClosed
        ((Complex.continuous_conj.comp_continuousOn (hH'c.comp Complex.continuous_conj.continuousOn
          fun z (hz : conj z ∈ upperDisc R) => hz)).congr fun z hz => hf3 z hz)
        hU (hU.preimage Complex.continuous_conj))
      (isClosed_le continuous_const continuous_norm)
      (hU.union (hU.preimage Complex.continuous_conj))
    refine continuousOn_univ.1 (h.mono fun z _ => ?_)
    exact hcase z
  have hsurj : Function.Surjective f := fun w => by
    rcases hcase w with h | h | h
    · exact ⟨w, hf1 w h⟩
    · rw [← hHimg] at h
      obtain ⟨z, hz, rfl⟩ := h
      exact ⟨z, hf2 z hz⟩
    · rw [← hH'img] at h
      obtain ⟨z, hz, hzw⟩ := h
      exact ⟨conj z, by rw [hf3 _ (by rwa [Complex.conj_conj]), Complex.conj_conj, hzw,
        Complex.conj_conj]⟩
  have hfim : ∀ z, (f z).im = 0 ↔ z.im = 0 := fun z => by
    rcases hcase z with h | h | h
    · rw [hf1 z h]
    · rw [hf2 z h, hreal hHi hHimg hHψ z h]
    · rw [hf3 z h, Complex.conj_im, neg_eq_zero, hreal hH'i hH'img hH'ψ _ h, Complex.conj_im,
        neg_eq_zero]
  have hfinj : Function.Injective f := by
    have key : ∀ a b, R ≤ ‖a‖ → f a = f b → a = b := by
      intro a b ha hab
      rw [hf1 a ha] at hab
      rcases hcase b with h | h | h
      · rw [hab, hf1 b h]
      · rw [hf2 b h] at hab
        have han : ‖a‖ = R := le_antisymm (hab ▸ (mem_upperDisc.1 (hHim b h)).1) ha
        have haU : a ∈ upperDisc R :=
          mem_upperDisc.2 ⟨han.le, hab ▸ (mem_upperDisc.1 (hHim b h)).2⟩
        exact hHi haU h (by rw [hHn a haU han, hab])
      · rw [hf3 b h] at hab
        have hca : conj a = H' (conj b) := by rw [hab, Complex.conj_conj]
        have hcU : conj a ∈ upperDisc R := hca ▸ hH'im _ h
        have han : ‖conj a‖ = R := by
          rw [Complex.norm_conj]
          exact le_antisymm (by simpa using (mem_upperDisc.1 hcU).1) ha
        exact (starRingEnd ℂ).injective (hH'i hcU h (by rw [hH'n _ hcU han, hca]))
    have key' : ∀ a b, a ∈ upperDisc R → conj b ∈ upperDisc R → f a = f b → a = b := by
      intro a b ha hb hab
      have h1 := (mem_upperDisc.1 (hHim a ha)).2
      have h2 := (mem_upperDisc.1 (hH'im _ hb)).2
      rw [← hf2 a ha] at h1
      have h0 : (f a).im = 0 := le_antisymm (by rw [hab, hf3 b hb, Complex.conj_im]; linarith) h1
      have ha0 := (hfim a).1 h0
      have hb0 := (hfim b).1 (hab ▸ h0)
      have hb' : b ∈ upperDisc R :=
        mem_upperDisc.2 ⟨by simpa using (mem_upperDisc.1 hb).1, hb0.ge⟩
      exact hHi ha hb' (by rw [← hf2 a ha, ← hf2 b hb', hab])
    intro a b hab
    rcases hcase a with ha | ha | ha <;> rcases hcase b with hb | hb | hb
    · exact key a b ha hab
    · exact key a b ha hab
    · exact key a b ha hab
    · exact (key b a hb hab.symm).symm
    · exact hHi ha hb (by rw [← hf2 a ha, ← hf2 b hb, hab])
    · exact key' a b ha hb hab
    · exact (key b a hb hab.symm).symm
    · exact (key' b a hb ha hab.symm).symm
    · rw [hf3 a ha, hf3 b hb] at hab
      exact (starRingEnd ℂ).injective (hH'i ha hb ((starRingEnd ℂ).injective hab))
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_bijective hfc ⟨hfinj, hsurj⟩
  refine ⟨Φ, fun z hz => ?_, fun z hz => by rw [hΦ, hf1 z hz], fun z => by rw [hΦ]; exact hfim z⟩
  have hn := mem_closedBall_zero_iff.1 hz
  rw [hΦ]
  rcases le_total 0 z.im with h | h
  · rw [hf2 z (mem_upperDisc.2 ⟨by linarith, h⟩), hHG (mem_upperDisc.2 ⟨hn, h⟩)]
  · have hc : conj z ∈ upperDisc r := mem_upperDisc.2 ⟨by simpa using hn, by simpa using h⟩
    rw [hf3 z (mem_upperDisc.2 ⟨by simp; linarith, by simpa using h⟩), hH'G hc,
      Complex.conj_conj, Complex.conj_conj]

end Jordan

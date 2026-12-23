/-
The height of a surface cut along strips.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.FurtherProofs.LightFloer.Bordism.OpenSurgery.Tube
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The height of a surface cut along strips

Strips cross the part of a closed surface where a height is positive, from the zero set to the zero
set.  The height is changed on the strips so that the new positive part is the old one less a gap
about the middle of every strip, and zero stays a regular value.

## Main definitions

* `FurtherProofs.ContactClass.IsPlaneStrips h e`: the strips `e i`, over the whole plane.

## Main results

* `FurtherProofs.ContactClass.IsPlaneStrips.exists_cutHeight`: the new height.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The disjoint strips `e i` cross the part of the surface `Y` where the height `h` is positive:
it is so exactly where the first coordinate is between `0` and `1`, and near these two values it is
a positive multiple of the distance from them. -/
structure IsPlaneStrips {Y κ : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (h : Y → ℝ) (e : κ → ℝ × ℝ → Y) : Prop where
  /-- The strips are local diffeomorphisms. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (e i)
  /-- They are injective and disjoint. -/
  eq_of_apply_eq : ∀ {i j p q}, e i p = e j q → i = j ∧ p = q
  /-- The height is positive between the ends. -/
  pos : ∀ i u, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < h (e i (s, u))
  /-- It is negative beyond them. -/
  neg : ∀ i u, ∀ s ∉ Icc (0 : ℝ) 1, h (e i (s, u)) < 0
  /-- Near the end `0` it is a multiple of the first coordinate. -/
  end_zero : ∀ i, ∃ k, 0 < k ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u, h (e i (s, u)) = k * s
  /-- Near the end `1` it is a multiple of the distance from it. -/
  end_one : ∀ i, ∃ k, 0 < k ∧ ∀ᶠ s in 𝓝 (1 : ℝ), ∀ u, h (e i (s, u)) = k * (1 - s)

/-- The width of the gap at a given height: the bump `exp (-1 / (1 - u ^ 2))` is at most `m` exactly
where `u` is at least `W m` in absolute value. -/
theorem exists_gapWidth : ∃ W : ℝ → ℝ, ContinuousOn W (Ico 0 (Real.exp (-1))) ∧
    ∀ m ∈ Ico 0 (Real.exp (-1)), 0 < W m ∧ W m ≤ 1 ∧
      (∀ u, expNegInvGlue (1 - u ^ 2) ≤ m ↔ W m ≤ |u|) ∧
      (0 < m → ∀ u, m ≤ expNegInvGlue (1 - u ^ 2) ↔ |u| ≤ W m) := by
  have hlog : ∀ {m}, 0 < m → m < Real.exp (-1) → Real.log m < -1 := fun h0 h1 =>
    (Real.log_lt_iff_lt_exp h0).2 h1
  refine ⟨fun m => √(1 + (Real.log m)⁻¹), fun m hm => ContinuousAt.continuousWithinAt ?_,
    fun m hm => ?_⟩
  · refine (continuousAt_const.add ?_).sqrt
    rcases hm.1.eq_or_lt with rfl | h0
    · rw [continuousAt_iff_punctured_nhds, Real.log_zero, inv_zero]
      exact Real.tendsto_log_nhdsNE_zero.inv_tendsto_atBot
    · exact (Real.continuousAt_log h0.ne').inv₀ (by linarith [hlog h0 hm.2])
  rcases hm.1.eq_or_lt with rfl | h0
  · refine ⟨by simp, by simp, fun u => ?_, fun h => absurd h (lt_irrefl _)⟩
    simp only [Real.log_zero, inv_zero, add_zero, Real.sqrt_one]
    rw [← one_le_sq_iff_one_le_abs, ← sub_nonpos (a := (1 : ℝ))]
    exact ⟨fun h => expNegInvGlue.zero_iff_nonpos.1 (le_antisymm h (expNegInvGlue.nonneg _)),
      fun h => (expNegInvGlue.zero_of_nonpos h).le⟩
  · have hl := hlog h0 hm.2
    have hi : (Real.log m)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    have hi' : -1 < (Real.log m)⁻¹ := by
      rw [← neg_lt_neg_iff, neg_neg, ← inv_neg]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have key : ∀ x : ℝ, 0 < x → (-x⁻¹ ≤ Real.log m ↔ x ≤ -(Real.log m)⁻¹) := fun x hx => by
      rw [neg_le, ← inv_neg, le_inv_comm₀ (by linarith) hx]
    have key' : ∀ x : ℝ, 0 < x → (Real.log m ≤ -x⁻¹ ↔ -(Real.log m)⁻¹ ≤ x) := fun x hx => by
      rw [le_neg, ← inv_neg, inv_le_comm₀ hx (by linarith)]
    refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_le_one.2 (by linarith), fun u => ?_,
      fun _ u => ?_⟩
    · rw [Real.sqrt_le_iff, sq_abs]
      rcases le_or_gt (1 - u ^ 2) 0 with h | h
      · rw [expNegInvGlue.zero_of_nonpos h]
        exact iff_of_true h0.le ⟨abs_nonneg u, by linarith⟩
      · rw [expNegInvGlue, if_neg h.not_ge, ← Real.le_log_iff_exp_le h0, key _ h]
        exact ⟨fun h => ⟨abs_nonneg u, by linarith⟩, fun h => by linarith [h.2]⟩
    · rw [Real.le_sqrt (abs_nonneg u) (by linarith), sq_abs]
      rcases le_or_gt (1 - u ^ 2) 0 with h | h
      · rw [expNegInvGlue.zero_of_nonpos h]
        exact iff_of_false h0.not_ge (by linarith)
      · rw [expNegInvGlue, if_neg h.not_ge, ← Real.log_le_iff_le_exp h0, key' _ h]
        constructor <;> intro h <;> linarith

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  {h : Y → ℝ} {e : κ → ℝ × ℝ → Y}

namespace IsPlaneStrips

/-- The height is zero at the ends. -/
theorem height_end (he : IsPlaneStrips h e) (i : κ) (u : ℝ) :
    h (e i (0, u)) = 0 ∧ h (e i (1, u)) = 0 := by
  obtain ⟨k, -, hk⟩ := he.end_zero i
  obtain ⟨l, -, hl⟩ := he.end_one i
  exact ⟨by simpa using hk.self_of_nhds u, by simpa using hl.self_of_nhds u⟩

/-- The height is positive exactly between the ends. -/
theorem height_pos_iff (he : IsPlaneStrips h e) (i : κ) (s u : ℝ) :
    0 < h (e i (s, u)) ↔ s ∈ Ioo 0 1 := by
  refine ⟨fun hp => ?_, he.pos i u s⟩
  have hs : s ∈ Icc (0 : ℝ) 1 := by_contra fun hs => hp.not_gt (he.neg i u s hs)
  refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
  · rintro rfl
    exact hp.ne' (he.height_end i u).1
  · rintro rfl
    exact hp.ne' (he.height_end i u).2

/-- The height is not negative exactly from end to end. -/
theorem height_nonneg_iff (he : IsPlaneStrips h e) (i : κ) (s u : ℝ) :
    0 ≤ h (e i (s, u)) ↔ s ∈ Icc 0 1 := by
  refine ⟨fun hp => by_contra fun hs => hp.not_gt (he.neg i u s hs), fun hs => ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact (he.height_end i u).1.ge
  rcases hs.2.eq_or_lt with rfl | hs1
  · exact (he.height_end i u).2.ge
  · exact (he.pos i u s ⟨hs0, hs1⟩).le

/-- **The height of a surface cut along strips.**  The new height is the old one off the strips; on
them it is positive where the second coordinate is more than a certain width in absolute value. -/
theorem exists_cutHeight [T2Space Y] [CompactSpace Y] [Fintype κ]
    (he : IsPlaneStrips h e) (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y)) :
    ∃ (H : Y → ℝ) (w : κ → ℝ → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ y, H y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H y)) ∧
      (∀ i, Continuous (w i)) ∧ (∀ i s, 0 < w i s ∧ w i s ≤ 1) ∧
      (∀ y, (∀ i p, e i p ≠ y) → H y = h y) ∧
      (∀ i s u, 0 ≤ H (e i (s, u)) ↔ s ∈ Icc 0 1 ∧ w i s ≤ |u|) ∧
      ∀ i s u, 0 < H (e i (s, u)) ↔ s ∈ Ioo 0 1 ∧ w i s < |u| := by
  classical
  obtain ⟨W, hWc, hW⟩ := exists_gapWidth
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 < C ∧ ∀ y, h y < C := by
    obtain ⟨C, hC⟩ := (isCompact_range hh.continuous).bddAbove
    exact ⟨max C 0 + 1, by positivity, fun y =>
      (hC (mem_range_self y)).trans_lt (by linarith [le_max_left C 0])⟩
  have hinj : ∀ i, Injective (e i) := fun i p q hpq => (he.eq_of_apply_eq hpq).2
  have hes : ∀ i, ContDiff ℝ ∞ fun p => h (e i p) := fun i =>
    (hh.comp (he.isLocalDiffeomorph i).contMDiff).contDiff
  -- the bumps
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 1 := fun s hs =>
    χ.one_of_mem_closedBall (by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by simp only [χ]; linarith [hs.1], by simp only [χ]; linarith [hs.2]⟩)
  set A := C * Real.exp 1 with hA
  have hA0 : 0 < A := mul_pos hC0 (Real.exp_pos 1)
  let ψ : ℝ → ℝ := fun u => A * expNegInvGlue (1 - u ^ 2)
  have hψ0 : ∀ u, 0 ≤ ψ u := fun u => mul_nonneg hA0.le (expNegInvGlue.nonneg _)
  let c : κ → ℝ × ℝ → ℝ := fun i p =>
    χ p.1 * (β p.2 * (h (e i (p.1, 0)) - h (e i p)) - ψ p.2)
  have hcs : ∀ i, ContDiff ℝ ∞ (c i) := fun i =>
    (χ.contDiff.comp contDiff_fst).mul (((β.contDiff.comp contDiff_snd).mul
      (((hes i).comp (contDiff_fst.prodMk contDiff_const)).sub (hes i))).sub
        (contDiff_const.mul
          (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_snd.pow 2)))))
  have hc0 : ∀ i, ∀ p ∉ (Icc (-1) 2 ×ˢ Icc (-2) 2 : Set (ℝ × ℝ)), c i p = 0 := fun i p hp => by
    by_cases h1 : p.1 ∈ Icc (-1 : ℝ) 2
    · have h2 : 2 < |p.2| := not_le.1 fun h => hp ⟨h1, abs_le.1 h⟩
      have hβ : β p.2 = 0 := β.zero_of_le_dist (by simpa [β] using h2.le)
      have hψ : ψ p.2 = 0 := by
        simp only [ψ]
        rw [expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs p.2]), mul_zero]
      simp only [c, hβ, hψ, zero_mul, sub_self, mul_zero]
    · have hχ0 : χ p.1 = 0 := χ.zero_of_le_dist (not_lt.1 fun h => h1 (by
        have h' := abs_lt.1 (show |p.1 - 1 / 2| < 1 from h)
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩))
      simp only [c, hχ0, zero_mul]
  let H : Y → ℝ := fun y => h y + ∑ i, extend (e i) (c i) 0 y
  have hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H := hh.add (contMDiff_finsetSum fun i _ =>
    Manifold.contMDiff_extend_zero (he.isLocalDiffeomorph i) (hinj i) (hcs i).contMDiff
      (isCompact_Icc.prod isCompact_Icc) (hc0 i))
  have hHe : ∀ i p, H (e i p) = h (e i p) + c i p := fun i p => by
    refine congrArg (h (e i p) + ·) ((Finset.sum_eq_single i (fun j _ hj => ?_) fun h =>
      absurd (Finset.mem_univ i) h).trans ((hinj i).extend_apply _ _ _))
    exact extend_apply' _ _ _ fun ⟨q, hq⟩ => hj (he.eq_of_apply_eq hq).1
  have hHoff : ∀ y, (∀ i p, e i p ≠ y) → H y = h y := fun y hy => by
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    exact extend_apply' _ _ _ fun ⟨q, hq⟩ => hy i q hq
  -- the width
  let m : κ → ℝ → ℝ := fun i s => h (e i (projIcc 0 1 zero_le_one s, 0)) / A
  have hm : ∀ i s, m i s ∈ Ico 0 (Real.exp (-1)) := fun i s => by
    refine ⟨div_nonneg ((he.height_nonneg_iff i _ 0).2 (projIcc 0 1 zero_le_one s).2) hA0.le, ?_⟩
    rw [div_lt_iff₀ hA0, hA, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact hC _
  have hmI : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, m i s = h (e i (s, 0)) / A := fun i s hs => by
    simp only [m, projIcc_of_mem zero_le_one hs]
  let w : κ → ℝ → ℝ := fun i s => W (m i s)
  have hw : ∀ i s, 0 < w i s ∧ w i s ≤ 1 := fun i s => ⟨(hW _ (hm i s)).1, (hW _ (hm i s)).2.1⟩
  have hwc : ∀ i, Continuous (w i) := fun i => hWc.comp_continuous
    (((hes i).continuous.comp ((continuous_subtype_val.comp continuous_projIcc).prodMk
      continuous_const)).div_const A) (hm i)
  have hHI : ∀ i u, ∀ s ∈ Icc (0 : ℝ) 1, H (e i (s, u)) =
      (1 - β u) * h (e i (s, u)) + β u * h (e i (s, 0)) - ψ u := fun i u s hs => by
    rw [hHe]
    simp only [c, hχ s hs]
    ring
  have hβ1 : ∀ u, |u| ≤ 1 → β u = 1 := fun u hu => β.one_of_mem_closedBall (by simpa [β] using hu)
  have hψ1 : ∀ u, 1 < |u| → ψ u = 0 := fun u hu => by
    simp only [ψ]
    rw [expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs u]), mul_zero]
  have hneg : ∀ i u, ∀ s ∉ Icc (0 : ℝ) 1, H (e i (s, u)) < 0 := fun i u s hs => by
    have h1 : (1 - χ s * β u) * h (e i (s, u)) + χ s * β u * h (e i (s, 0)) < 0 :=
      convex_Iio (𝕜 := ℝ) (0 : ℝ) (he.neg i u s hs) (he.neg i 0 s hs)
        (sub_nonneg.2 (mul_le_one₀ χ.le_one β.nonneg β.le_one)) (mul_nonneg χ.nonneg β.nonneg)
        (sub_add_cancel _ _)
    rw [hHe]
    simp only [c]
    linarith [mul_nonneg (χ.nonneg (x := s)) (hψ0 u)]
  have hsign : ∀ i s u, (0 ≤ H (e i (s, u)) ↔ s ∈ Icc 0 1 ∧ w i s ≤ |u|) ∧
      (0 < H (e i (s, u)) ↔ s ∈ Ioo 0 1 ∧ w i s < |u|) := fun i s u => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    swap
    · exact ⟨iff_of_false (hneg i u s hs).not_ge fun h => hs h.1,
        iff_of_false (hneg i u s hs).le.not_gt fun h => hs (Ioo_subset_Icc_self h.1)⟩
    have hends : s ∉ Ioo (0 : ℝ) 1 → ∀ u, h (e i (s, u)) = 0 := fun h u =>
      le_antisymm (not_lt.1 ((he.height_pos_iff i s u).not.2 h)) ((he.height_nonneg_iff i s u).2 hs)
    rcases le_or_gt |u| 1 with hu | hu
    · have hE : H (e i (s, u)) = A * (m i s - expNegInvGlue (1 - u ^ 2)) := by
        rw [hHI i u s hs, hβ1 u hu, hmI i s hs, mul_sub, mul_div_cancel₀ _ hA0.ne']
        ring
      rw [hE, mul_nonneg_iff_of_pos_left hA0, mul_pos_iff_of_pos_left hA0, sub_nonneg, sub_pos,
        (hW _ (hm i s)).2.2.1 u]
      refine ⟨(and_iff_right hs).symm, ?_⟩
      by_cases hso : s ∈ Ioo (0 : ℝ) 1
      · rw [and_iff_right hso, ← not_le, ← not_le, (hW _ (hm i s)).2.2.2 (by
          rw [hmI i s hs]
          exact div_pos (he.pos i 0 s hso) hA0) u]
      · rw [hmI i s hs, hends hso, zero_div]
        exact iff_of_false (expNegInvGlue.nonneg _).not_gt fun h => hso h.1
    · have hwu : w i s < |u| := (hw i s).2.trans_lt hu
      have hE : H (e i (s, u)) = (1 - β u) * h (e i (s, u)) + β u * h (e i (s, 0)) := by
        rw [hHI i u s hs, hψ1 u hu, sub_zero]
      by_cases hso : s ∈ Ioo (0 : ℝ) 1
      · have hpos : 0 < H (e i (s, u)) := hE ▸ convex_Ioi (𝕜 := ℝ) (0 : ℝ) (he.pos i u s hso)
          (he.pos i 0 s hso) (sub_nonneg.2 β.le_one) β.nonneg (sub_add_cancel _ _)
        exact ⟨iff_of_true hpos.le ⟨hs, hwu.le⟩, iff_of_true hpos ⟨hso, hwu⟩⟩
      · have hz : H (e i (s, u)) = 0 := by
          rw [hE, hends hso, hends hso, mul_zero, mul_zero, add_zero]
        rw [hz]
        exact ⟨iff_of_true le_rfl ⟨hs, hwu.le⟩, iff_of_false (lt_irrefl _) fun h => hso h.1⟩
  refine ⟨H, w, hH, fun y hy => ?_, hwc, hw, hHoff, fun i s u => (hsign i s u).1,
    fun i s u => (hsign i s u).2⟩
  by_cases hy' : ∃ i p, e i p = y
  swap
  · push Not at hy'
    have hK : IsCompact (⋃ i, e i '' (Icc (-1) 2 ×ˢ Icc (-2) 2)) := isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_Icc).image (he.isLocalDiffeomorph i).contMDiff.continuous
    have hEq : H =ᶠ[𝓝 y] h := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (x := y) (by simp [hy'])] with z hz
      refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
      by_cases hzi : ∃ q, e i q = z
      · obtain ⟨q, rfl⟩ := hzi
        rw [(hinj i).extend_apply]
        exact hc0 i q fun hq => hz (mem_iUnion.2 ⟨i, q, hq, rfl⟩)
      · exact extend_apply' _ _ _ hzi
    rw [hEq.mfderiv_eq]
    exact hreg y ((hHoff y hy').symm.trans hy)
  obtain ⟨i, ⟨s, u⟩, rfl⟩ := hy'
  obtain ⟨hs, hu⟩ := (hsign i s u).1.1 hy.ge
  have hcurve : ∀ {f : ℝ → ℝ × ℝ} {t d : ℝ}, ContDiff ℝ ∞ f → f t = (s, u) →
      HasDerivAt (fun r => H (e i (f r))) d t → d ≠ 0 →
        Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H (e i (s, u))) := fun {f t d} hf hft hd hd0 =>
    BordismB.surjective_mfderiv_of_hasDerivAt_comp' (c := fun r => e i (f r))
      ((hH _).mdifferentiableAt (by simp))
      ((((he.isLocalDiffeomorph i).contMDiff.comp hf.contMDiff) t).mdifferentiableAt (by simp))
      hd hd0 (congrArg (e i) hft)
  have hfix : ContDiff ℝ ∞ fun r : ℝ => (r, u) := contDiff_id.prodMk contDiff_const
  rcases hs.1.eq_or_lt with rfl | hs0
  · obtain ⟨k, hk0, hk⟩ := he.end_zero i
    have hψu : ψ u = 0 := by
      have := hHI i u 0 hs
      rw [hy, (he.height_end i u).1, (he.height_end i 0).1] at this
      linarith
    refine hcurve hfix rfl (HasDerivAt.congr_of_eventuallyEq
      ((hasDerivAt_id (0 : ℝ)).const_mul k) ?_) (by simpa using hk0.ne')
    filter_upwards [hk] with r hr
    rw [hHe]
    simp only [c, hr, hψu, sub_self, mul_zero, add_zero, id]
  rcases hs.2.eq_or_lt with rfl | hs1
  · obtain ⟨k, hk0, hk⟩ := he.end_one i
    have hψu : ψ u = 0 := by
      have := hHI i u 1 hs
      rw [hy, (he.height_end i u).2, (he.height_end i 0).2] at this
      linarith
    refine hcurve hfix rfl (HasDerivAt.congr_of_eventuallyEq
      (((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul k) ?_) (by simpa using hk0.ne')
    filter_upwards [hk] with r hr
    rw [hHe]
    simp only [c, hr, hψu, sub_self, mul_zero, add_zero, id]
  have hwu : |u| = w i s := le_antisymm (not_lt.1 fun h => hy.not_gt
    ((hsign i s u).2.2 ⟨⟨hs0, hs1⟩, h⟩)) hu
  have hu1 : |u| < 1 := by
    refine lt_of_le_of_ne (hwu.trans_le (hw i s).2) fun h => ?_
    have h2 := hHI i u s hs
    have h3 : ψ u = 0 := by
      simp only [ψ]
      rw [← sq_abs, h]
      simp
    rw [hy, hβ1 u h.le, h3] at h2
    linarith [he.pos i 0 s ⟨hs0, hs1⟩]
  have hu0 : u ≠ 0 := fun h => (hw i s).1.ne' (hwu.symm.trans (by rw [h, abs_zero]))
  have hE := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - u ^ 2)
  simp only [Polynomial.eval_one, one_mul] at hE
  have hd := (((hE.comp u ((hasDerivAt_pow 2 u).const_sub 1)).const_mul A).const_sub
    (h (e i (s, 0))))
  refine hcurve (f := fun r => (s, r)) (contDiff_const.prodMk contDiff_id) rfl
    (hd.congr_of_eventuallyEq ?_) ?_
  · filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hu1] with r hr
    rw [hHI i r s hs, hβ1 r (le_of_lt hr)]
    simp [ψ]
  · have hx : 0 < 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    simp [hA0.ne', hu0, hx.ne', (expNegInvGlue.pos_of_pos hx).ne']

end IsPlaneStrips

end FurtherProofs.ContactClass

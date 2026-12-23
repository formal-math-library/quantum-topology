/-
Stretched necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CylinderHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime

/-!
# Stretched necks

Let a neck, a cylinder `|σ| < 1`, cut a framed manifold in two parts.  The frame is stretched on
the neck along the time, so that the neck gets the length `2 T`, and on each of the parts so that it
gets an infinite end.  So the manifold has a long neck, and its halves do not depend on `T`.  The
slice of the neck and the parts need not be connected.

## Main definitions

* `FurtherProofs.PropertyP.neckFrame e σ T`: the frame with a neck of length `2 T`.
* `FurtherProofs.PropertyP.endFrame e σ`: the frame of a part, with an infinite end.

## Main results

* `FurtherProofs.PropertyP.IsCylinder.exists_end`: the end of a part.
* `FurtherProofs.PropertyP.IsCylinder.exists_isNeckHalf`: the part is a half of the stretched
  neck.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {P : Type*} [TopologicalSpace P] [ChartedSpace K P]
  {ι : Type*} [Fintype ι] {G : Type*} [Group G] [MulAction G M]
  {r : P → P → Prop} {a : G → P → P} {w : ι → P → ℝ × F}
  {e : ι → (x : M) → TangentSpace I x} {σ : M → ℝ} {Φ : ℝ × P → M}

/-- The frame for which a neck of length one gets the length `2 T`. -/
def neckFrame (e : ι → (x : M) → TangentSpace I x) (σ : M → ℝ) (T : ℝ) :
    ι → (x : M) → TangentSpace I x :=
  stretchFrame e σ fun t => (deriv (neckTime T) t)⁻¹

/-- The frame is changed in the middle of the neck only. -/
theorem neckFrame_eq_self (e : ι → (x : M) → TangentSpace I x) (T : ℝ) {x : M}
    (hx : 1 / 2 < |σ x|) (i : ι) : neckFrame e σ T i x = e i x := by
  refine stretchFrame_eq_self ?_ i
  rcases lt_abs.1 hx with h | h
  · rw [← deriv_neckTime_neg, deriv_neckTime_of_lt T (by linarith), inv_one]
  · rw [deriv_neckTime_of_lt T (by linarith), inv_one]

/-- The frame for which the part of a neck before the time `1 / 2` becomes an infinite end. -/
def endFrame (e : ι → (x : M) → TangentSpace I x) (σ : M → ℝ) : ι → (x : M) → TangentSpace I x :=
  stretchFrame e σ fun t => (deriv endTime t)⁻¹

/-- The frame is changed near the end only. -/
theorem endFrame_eq_self (e : ι → (x : M) → TangentSpace I x) {x : M} (hx : σ x < -1 / 2) (i : ι) :
    endFrame e σ i x = e i x :=
  stretchFrame_eq_self (by rw [deriv_endTime_of_lt hx, inv_one]) i

namespace IsCylinder

/-- A neck of length one is a cylinder of length `2 T` in the stretched frame. -/
theorem exists_isCylinder_neck (h : IsCylinder J r a w e σ Φ (Ioo (-1) 1))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) {T : ℝ}
    (hT : 1 / 2 ≤ T) :
    ∃ γ : ℝ → ℝ, (∀ t ∈ Ioo (-1 : ℝ) 1, γ (neckTime T t) = t) ∧
      IsCylinder J r a w (neckFrame e σ T) (fun x => neckTime T (σ x)) (fun q => Φ (γ q.1, q.2))
        (Ioo (-1 / 2 - T) (1 / 2 + T)) := by
  have hd : ∀ t, 0 < deriv (neckTime T) t := fun t => one_pos.trans_le (one_le_deriv_neckTime hT t)
  obtain ⟨b, hbs, hbt, hb, hb'⟩ := exists_smooth_inverse isOpen_Ioo (convex_Ioo (-1) 1)
    (contDiff_neckTime T).contDiffOn fun t _ => hd t
  refine ⟨b.symm, fun t ht => ?_, ?_⟩
  · rw [← hb]
    exact b.left_inv (by rwa [hbs])
  · rw [← image_neckTime hT, ← hbt]
    refine h.stretch isOpen_Ioo hσ hw (hb ▸ (contDiff_neckTime T).contDiffOn) hb' hbs
      (fun t _ => (inv_pos.2 (hd t)).ne') (fun t _ => ?_) (fun x _ => by rw [hb]) fun x hx => ?_
    · rw [inv_inv, hb]
      exact ((contDiff_neckTime T).differentiable (by simp) t).hasDerivAt
    · rw [hbt] at hx
      obtain ⟨t, ht, h1⟩ := hx
      rwa [← (strictMono_of_deriv_pos hd).injective h1]

/-- The part of a neck before the time `1 / 2` is an infinite cylinder in the stretched frame. -/
theorem exists_isCylinder_end (h : IsCylinder J r a w e σ Φ (Ioo (-1) (1 / 2)))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hσ1 : ∀ x, σ x < 1 / 2)
    (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) :
    ∃ γ : ℝ → ℝ, (∀ t ∈ Ioo (-1 : ℝ) (1 / 2), γ (endTime t) = t) ∧
      IsCylinder J r a w (endFrame e σ) (fun x => endTime (σ x)) (fun q => Φ (γ q.1, q.2))
        (Ioi (-1 / 2)) := by
  have hd : ∀ t < 1 / 2, 0 < deriv endTime t := fun t ht =>
    one_pos.trans_le (one_le_deriv_endTime ht)
  have hS : Ioo (-1 : ℝ) (1 / 2) ⊆ Iio (1 / 2) := fun t ht => ht.2
  obtain ⟨b, hbs, hbt, hb, hb'⟩ := exists_smooth_inverse isOpen_Ioo (convex_Ioo (-1) (1 / 2))
    (contDiffOn_endTime.mono hS) fun t ht => hd t ht.2
  refine ⟨b.symm, fun t ht => ?_, ?_⟩
  · rw [← hb]
    exact b.left_inv (by rwa [hbs])
  · rw [← image_endTime, ← hbt]
    refine h.stretch isOpen_Ioo hσ hw (by rw [hb, hbs]; exact contDiffOn_endTime.mono hS) hb' hbs
      (fun t ht => (inv_pos.2 (hd t ht.2)).ne') (fun t ht => ?_) (fun x _ => by rw [hb])
      fun x hx => ?_
    · rw [inv_inv, hb]
      exact ((contDiffOn_endTime.contDiffAt (isOpen_Iio.mem_nhds ht.2)).differentiableAt
        (by simp)).hasDerivAt
    · rw [hbt] at hx
      obtain ⟨t, ht, h1⟩ := hx
      have hm := strictMonoOn_of_deriv_pos (convex_Iio (1 / 2)) contDiffOn_endTime.continuousOn
        (by rw [interior_Iio]; exact fun t ht => hd t ht)
      rwa [← hm.injOn ht.2 (hσ1 x) h1]

end IsCylinder

/-- The new time in the stretched frame. -/
theorem IsNeckTimeFunction.stretch (hσ : IsNeckTimeFunction G e σ) {b : ℝ → ℝ}
    (hb : ∀ x, ContDiffAt ℝ ∞ b (σ x)) (hd : ∀ x, deriv b (σ x) ≠ 0)
    (h1 : ∀ x, deriv b (σ x) = 1 ∨ ∑ k, frameDeriv e k σ x * frameDeriv e k σ x = 1) :
    IsNeckTimeFunction G (stretchFrame e σ fun t => (deriv b t)⁻¹) fun x => b (σ x) where
  contMDiff x := (hb x).contMDiffAt.comp x (hσ.contMDiff x)
  smul g x := by rw [hσ.smul]
  abs_frameDeriv_le i x := by
    rw [frameDeriv_comp_real ((hb x).differentiableAt (by simp))
      (hσ.contMDiff.mdifferentiableAt (by simp)), frameDeriv_stretchFrame_self
        ((h1 x).imp_left fun h => by rw [h, inv_one]), ← mul_assoc, mul_inv_cancel₀ (hd x), one_mul]
    exact hσ.abs_frameDeriv_le i x

section Half

variable {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [MulAction G L]
  {e' : ι → (x : L) → TangentSpace I x} {j : OpenPartialHomeomorph L M}
  (hj : IsFrameIdentification e' e j) (hs : j.source = univ)
  (hg : ∀ (g : G) x, j (g • x) = g • j x)
include hj hs hg

variable (ht : j.target = {x | σ x < 1 / 2}) (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0))
include ht hw

/-- **The end of a half**: the part of a manifold on one side of the middle of a neck is a manifold
with an infinite cylinder. -/
theorem IsCylinder.exists_end (h : IsCylinder J r a w e σ Φ (Ioo (-1) 1))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    ∃ Φ' : ℝ × P → L, IsCylinder J r a w (endFrame e' fun x => σ (j x))
      (fun x => endTime (σ (j x))) Φ' (Ioi (-1 / 2)) ∧
        ∀ t ∈ Ioo (-1 : ℝ) (1 / 2), ∀ y, j (Φ' (endTime t, y)) = Φ (t, y) := by
  have h0 : IsCylinder J r a w e σ Φ (Ioo (-1) (1 / 2)) :=
    h.mono (Ioo_subset_Ioo_right (by norm_num))
  have hr : ∀ x, σ (j x) < 1 / 2 := fun x => ht.subset (j.map_source (by rw [hs]; exact mem_univ x))
  obtain ⟨γ, hγ, h1⟩ := (h0.comap hj hs hg fun x hx => ht.superset hx.2).exists_isCylinder_end
    (hσ.comp (contMDiffOn_univ.1 (hs ▸ hj.contMDiffOn))) hr hw
  refine ⟨_, h1, fun t ht' y => ?_⟩
  show j (j.symm (Φ (γ (endTime t), y))) = _
  rw [hγ t ht', j.right_inv (ht.superset ?_)]
  show σ (Φ (t, y)) < 1 / 2
  rw [h0.height t y ht']
  exact ht'.2

/-- **A half of a stretched neck**, with times which start later. -/
theorem IsCylinder.exists_isNeckHalf [Nonempty L] (h : IsCylinder J r a w e σ Φ (Ioo (-1) 1))
    (hσ : IsNeckTimeFunction G e σ) {Φ' : ℝ × P → L}
    (h' : IsCylinder J r a w (endFrame e' fun x => σ (j x)) (fun x => endTime (σ (j x))) Φ'
      (Ioi (-1 / 2)))
    (hΦ : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2), ∀ y, j (Φ' (endTime t, y)) = Φ (t, y)) {T S : ℝ}
    (hT : 0 < T) (hTS : T + 3 / 4 ≤ S) :
    ∃ i : OpenPartialHomeomorph L M,
      IsNeckHalf G (endFrame e' fun x => σ (j x)) (neckFrame e σ S) i
        (fun x => lateTime (endTime (σ (j x)))) (fun x => lateTime (neckTime S (σ x) + S) - T) T ∧
      (∀ x, σ (j x) < -1 / 2 → i x = j x) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, neckTime S t + S < 2 * T + 2 → ∀ y,
        i (Φ' (neckTime S t + S, y)) = Φ (t, y) := by
  have hS : 1 / 2 ≤ S := by linarith
  have hr : ∀ x, σ (j x) < 1 / 2 := fun x => ht.subset (j.map_source (by rw [hs]; exact mem_univ x))
  have : Nonempty M := ⟨j (Classical.arbitrary L)⟩
  obtain ⟨γ, hγ, h1⟩ := h.exists_isCylinder_neck hσ.contMDiff hw hS
  let l := j.restrOpen {x | σ (j x) < -1 / 2} (isOpen_lt (hσ.contMDiff.continuous.comp
    (contMDiffOn_univ.1 (hs ▸ hj.contMDiffOn)).continuous) continuous_const)
  have hl : l.source = {x | σ (j x) < -1 / 2} := by
    show j.source ∩ _ = _
    rw [hs, univ_inter]
  have hl1 : IsFrameIdentification (endFrame e' fun x => σ (j x)) (neckFrame e σ S) l := by
    refine ⟨hj.contMDiffOn.mono inter_subset_left, hj.contMDiffOn_symm.mono inter_subset_left,
      fun x hx i => ?_⟩
    rw [hl] at hx
    have h2 : deriv endTime (σ (j x)) = 1 := deriv_endTime_of_lt hx
    have h3 : deriv (neckTime S) (σ (j x)) = 1 := deriv_neckTime_of_lt S hx
    show mfderiv I I j x _ = neckFrame e σ S i (j x)
    rw [endFrame, neckFrame, stretchFrame_eq_self (by rw [h2, inv_one]),
      hj.mfderiv_eq x (by rw [hs]; exact mem_univ x), stretchFrame_eq_self (by rw [h3, inv_one])]
  have hls : l.source = {x | endTime (σ (j x)) < 0} := by
    rw [hl]
    exact Set.ext fun x => (endTime_neg_iff (hr x)).symm
  have hlt : l.target = {y | neckTime S (σ y) < -S} := by
    refine Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · have h3 := l.map_target hy
      rw [hl] at h3
      have h4 : σ (l (l.symm y)) < -1 / 2 := h3
      rw [l.right_inv hy] at h4
      exact (neckTime_lt_neg_iff hS).2 h4
    · have h3 : σ y < -1 / 2 := (neckTime_lt_neg_iff hS).1 hy
      have h4 : y ∈ j.target := ht.superset (show σ y < 1 / 2 by linarith)
      exact ⟨h4, show σ (j (j.symm y)) < -1 / 2 by rwa [j.right_inv h4]⟩
  obtain ⟨i, hi, his, hit, hit', hig, hi1, hi2⟩ := IsCylinder.exists_extension (b := -1 / 2)
    (c := 2 * T + 2 - S) (by norm_num) (by linarith)
    (h1.mono (Ioo_subset_Ioo_right (by linarith))) h'
    (fun g x => by rw [hg, hσ.smul]) hl1 hls hlt (fun x hx => by
      have h3 := (endTime_neg_iff (hr x)).1 hx
      show neckTime S (σ (j x)) = _
      rw [neckTime_of_le h3.le, endTime_of_le h3.le]) (fun g x _ => hg g x) fun t ht y => by
      have h3 : endTime (t - 1 / 2) = t := by rw [endTime_of_le (by linarith [ht.2])]; ring
      have h4 : neckTime S (t - 1 / 2) = t - S := by rw [neckTime_of_le (by linarith [ht.2])]; ring
      have h5 := hΦ (t - 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
      have h6 := hγ (t - 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [h3] at h5
      rw [h4] at h6
      show j (Φ' (t, y)) = Φ (γ (t - S), y)
      rw [h5, h6]
  rw [sub_add_cancel] at his hit' hig hi2
  have hT' : ∀ t, lateTime t < 2 * T ↔ t < 2 * T + 2 := fun t => lateTime_lt_iff (by linarith)
  refine ⟨i, ⟨hi, ?_, ?_, fun x hx => ?_, fun g x hx => hig g x ((hT' _).1 hx)⟩,
    fun x hx => hi1 x ((endTime_neg_iff (hr x)).2 hx), fun t ht ht' y => ?_⟩
  · simp only [his, hT']
  · ext x
    rw [hit]
    show neckTime S (σ x) < _ ↔ lateTime (neckTime S (σ x) + S) - T < T
    rw [sub_lt_iff_lt_add, ← two_mul, hT', lt_sub_iff_add_lt]
  · show lateTime (neckTime S (σ (i x)) + S) - T = _
    rw [hit' x ((hT' _).1 hx), sub_add_cancel]
  · have h3 : -1 / 2 - S < neckTime S t := by
      have h4 := strictMono_neckTime hS ht.1
      rw [neckTime_of_le (by norm_num)] at h4
      linarith
    rw [hi2 _ ⟨by linarith, ht'⟩]
    show Φ (γ (neckTime S t + S - S), y) = Φ (t, y)
    rw [add_sub_cancel_right, hγ t ht]

end Half

/-- Stretching does not depend on the direction of the time. -/
theorem neckFrame_neg (e : ι → (x : M) → TangentSpace I x) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (T : ℝ) :
    neckFrame e (fun x => -σ x) T = neckFrame e σ T := by
  have hd : ∀ k x, frameDeriv e k (fun x => -σ x) x = -frameDeriv e k σ x := fun k x => by
    have h1 := frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ)
      (hσ.mdifferentiableAt (x := x) (by simp))
    exact h1
  funext i x
  simp only [neckFrame, stretchFrame, frameGradient, hd, deriv_neckTime_neg, neg_smul,
    Finset.sum_neg_distrib, mul_neg, smul_neg, neg_neg]

namespace IsCylinder

theorem deriv_neckTime_eq_one_or (h : IsCylinder J r a w e σ Φ (Ioo (-1) 1))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) (T : ℝ) (x : M) :
    deriv (neckTime T) (σ x) = 1 ∨ ∑ k, frameDeriv e k σ x * frameDeriv e k σ x = 1 := by
  rcases lt_or_ge (σ x) (-1 / 2) with h1 | h1
  · exact Or.inl (deriv_neckTime_of_lt T h1)
  rcases lt_or_ge (1 / 2) (σ x) with h2 | h2
  · refine Or.inl ?_
    rw [← deriv_neckTime_neg]
    exact deriv_neckTime_of_lt T (by linarith)
  · exact Or.inr (h.sum_frameDeriv_time isOpen_Ioo hσ hw ⟨by linarith, by linarith⟩)

theorem deriv_endTime_eq_one_or (h : IsCylinder J r a w e σ Φ (Ioo (-1) (1 / 2)))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hσ1 : ∀ x, σ x < 1 / 2)
    (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) (x : M) :
    deriv endTime (σ x) = 1 ∨ ∑ k, frameDeriv e k σ x * frameDeriv e k σ x = 1 := by
  rcases lt_or_ge (σ x) (-1 / 2) with h1 | h1
  · exact Or.inl (deriv_endTime_of_lt h1)
  · exact Or.inr (h.sum_frameDeriv_time isOpen_Ioo hσ hw ⟨by linarith, hσ1 x⟩)

/-- The time on the stretched neck. -/
theorem isNeckTimeFunction_neck (h : IsCylinder J r a w e σ Φ (Ioo (-1) 1))
    (hσ : IsNeckTimeFunction G e σ) (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) {T : ℝ}
    (hT : 1 / 2 ≤ T) : IsNeckTimeFunction G (neckFrame e σ T) fun x => neckTime T (σ x) :=
  hσ.stretch (fun _ => (contDiff_neckTime T).contDiffAt)
    (fun _ => (one_pos.trans_le (one_le_deriv_neckTime hT _)).ne')
    (h.deriv_neckTime_eq_one_or hσ.contMDiff hw T)

/-- The time on the end of a half. -/
theorem isNeckTimeFunction_end (h : IsCylinder J r a w e σ Φ (Ioo (-1) (1 / 2)))
    (hσ : IsNeckTimeFunction G e σ) (hσ1 : ∀ x, σ x < 1 / 2)
    (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) :
    IsNeckTimeFunction G (endFrame e σ) fun x => endTime (σ x) :=
  hσ.stretch (fun x => contDiffOn_endTime.contDiffAt (isOpen_Iio.mem_nhds (hσ1 x)))
    (fun x => (one_pos.trans_le (one_le_deriv_endTime (hσ1 x))).ne')
    (h.deriv_endTime_eq_one_or hσ.contMDiff hσ1 hw)

variable [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
include he

/-- The stretched frame of a neck is a frame. -/
theorem isLocalFrameOn_neckFrame (h : IsCylinder J r a w e σ Φ (Ioo (-1) 1))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) {T : ℝ}
    (hT : 1 / 2 ≤ T) : IsLocalFrameOn I E ∞ (neckFrame e σ T) univ := by
  have hd : ∀ t, 0 < deriv (neckTime T) t := fun t => one_pos.trans_le (one_le_deriv_neckTime hT t)
  refine isLocalFrameOn_stretchFrame he hσ ?_ (fun x => inv_pos.2 (hd _)) fun x =>
    (h.deriv_neckTime_eq_one_or hσ hw T x).imp_left fun h1 => by rw [h1, inv_one]
  have h1 : ContDiff ℝ ∞ (deriv (neckTime T)) := ContDiff.deriv' (n := ∞) (contDiff_neckTime T)
  exact (h1.inv fun t => (hd t).ne').comp_contMDiff hσ

/-- The frame of a half is a frame. -/
theorem isLocalFrameOn_endFrame (h : IsCylinder J r a w e σ Φ (Ioo (-1) (1 / 2)))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hσ1 : ∀ x, σ x < 1 / 2)
    (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0)) : IsLocalFrameOn I E ∞ (endFrame e σ) univ := by
  have hd : ∀ t < 1 / 2, 0 < deriv endTime t := fun t ht =>
    one_pos.trans_le (one_le_deriv_endTime ht)
  refine isLocalFrameOn_stretchFrame he hσ (fun x => ?_) (fun x => inv_pos.2 (hd _ (hσ1 x)))
    fun x => (h.deriv_endTime_eq_one_or hσ hσ1 hw x).imp_left fun h1 => by rw [h1, inv_one]
  have h1 := contDiffOn_endTime.deriv_of_isOpen (m := ∞) isOpen_Iio (by simp)
  exact ((h1.inv fun t ht => (hd t ht).ne').contDiffAt
    (isOpen_Iio.mem_nhds (hσ1 x))).contMDiffAt.comp x (hσ x)

end IsCylinder

omit [Fintype ι] in
/-- The time on an open part of a manifold. -/
theorem IsNeckTimeFunction.comap {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [MulAction G L]
    {e' : ι → (x : L) → TangentSpace I x} {j : OpenPartialHomeomorph L M}
    (hσ : IsNeckTimeFunction G e σ) (hj : IsFrameIdentification e' e j) (hs : j.source = univ)
    (hg : ∀ (g : G) x, j (g • x) = g • j x) : IsNeckTimeFunction G e' fun x => σ (j x) where
  contMDiff := hσ.contMDiff.comp (contMDiffOn_univ.1 (hs ▸ hj.contMDiffOn))
  smul g x := by rw [hg, hσ.smul]
  abs_frameDeriv_le i x := by
    have h1 := hj.frameDeriv_comp (by rw [hs]; exact mem_univ x) i
      (hσ.contMDiff.mdifferentiableAt (x := j x) (by simp))
    exact (congrArg abs h1).trans_le (hσ.abs_frameDeriv_le i _)

end FurtherProofs.PropertyP

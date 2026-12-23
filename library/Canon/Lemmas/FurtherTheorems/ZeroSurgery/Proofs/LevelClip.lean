/-
The clipping of level functions between zero and the number of copies.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.Layers

/-!
# Clipped level functions

The clip is smooth and monotone, zero on negative numbers, `n` from `n` on and strictly increasing
between; it keeps the numbers in the middle.  So a clipped function has the levels `i` and a half of
the function for `0 ≤ i < n` and no others.

## Main results

* `FurtherTheorems.ZeroSurgery.levelClip_eq_half_iff`
* `FurtherTheorems.ZeroSurgery.areLevelsTransversal_levelClip`
-/

noncomputable section

open Set Topology Filter Canon Canon.Sutured Real
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

section Rectify

variable {s t : ℝ}

theorem contDiff_rectify : ContDiff ℝ ∞ rectify :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

theorem rectify_of_nonpos (ht : t ≤ 0) : rectify t = 0 := by
  rw [rectify, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem rectify_of_le (ht : 1 / 4 ≤ t) : rectify t = t := by
  rw [rectify, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem rectify_nonneg (t : ℝ) : 0 ≤ rectify t := by
  rcases le_total t 0 with h | h
  · rw [rectify_of_nonpos h]
  · exact mul_nonneg h (smoothTransition.nonneg _)

theorem rectify_le (ht : 0 ≤ t) : rectify t ≤ t :=
  mul_le_of_le_one_right ht (smoothTransition.le_one _)

theorem monotone_rectify : Monotone rectify := fun s t hst => by
  rcases le_total s 0 with h | h
  · rw [rectify_of_nonpos h]
    exact rectify_nonneg t
  · exact mul_le_mul hst (smoothTransition.monotone (by linarith)) (smoothTransition.nonneg _)
      (h.trans hst)

theorem rectify_natCast (n : ℕ) : rectify n = n := by
  rcases n.eq_zero_or_pos with rfl | h
  · simpa using rectify_of_nonpos le_rfl
  · exact rectify_of_le ((by norm_num : (1 / 4 : ℝ) ≤ 1).trans (by exact_mod_cast h))

theorem deriv_rectify_pos (ht : 0 < t) : 0 < deriv rectify t := by
  have hd : HasDerivAt (fun t : ℝ => smoothTransition (4 * t))
      (deriv (fun t : ℝ => smoothTransition (4 * t)) t) t :=
    ((smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.mul contDiff_id)).differentiable
      (by simp) t |>.hasDerivAt
  have hm : Monotone fun t : ℝ => smoothTransition (4 * t) := fun a b hab =>
    smoothTransition.monotone (by linarith)
  have h := (hasDerivAt_id t).mul hd
  rw [show rectify = id * fun t : ℝ => smoothTransition (4 * t) from rfl, h.deriv]
  have h1 : 0 < smoothTransition (4 * t) := smoothTransition.pos_of_pos (by linarith)
  have h2 := mul_nonneg ht.le (hm.deriv_nonneg (x := t))
  simp only [id, one_mul]
  linarith

end Rectify

variable {n : ℕ} {t : ℝ}

theorem contDiff_levelClip (n : ℕ) : ContDiff ℝ ∞ (levelClip n) :=
  contDiff_const.sub (contDiff_rectify.comp (contDiff_const.sub contDiff_rectify))

theorem monotone_levelClip (n : ℕ) : Monotone (levelClip n) := fun _ _ h =>
  sub_le_sub_left (monotone_rectify (sub_le_sub_left (monotone_rectify h) _)) _

theorem levelClip_of_nonpos (n : ℕ) (ht : t ≤ 0) : levelClip n t = 0 := by
  rw [levelClip, rectify_of_nonpos ht, sub_zero, rectify_natCast, sub_self]

theorem levelClip_of_le (ht : n ≤ t) : levelClip n t = n := by
  rw [levelClip, rectify_of_nonpos (sub_nonpos.2 ((rectify_natCast n).ge.trans
    (monotone_rectify ht))), sub_zero]

theorem levelClip_of_mem (ht : t ∈ Icc (1 / 4 : ℝ) (n - 1 / 4)) : levelClip n t = t := by
  rw [levelClip, rectify_of_le ht.1, rectify_of_le (by linarith [ht.2]), sub_sub_cancel]

theorem levelClip_mem_Icc (n : ℕ) (t : ℝ) : levelClip n t ∈ Icc (0 : ℝ) n :=
  ⟨(levelClip_of_nonpos n (min_le_right t 0)).ge.trans (monotone_levelClip n (min_le_left _ _)),
    sub_le_self _ (rectify_nonneg _)⟩

/-- The clip increases between zero and `n`. -/
theorem deriv_levelClip_pos (ht : t ∈ Ioo (0 : ℝ) n) : 0 < deriv (levelClip n) t := by
  have hd : ∀ t, HasDerivAt rectify (deriv rectify t) t := fun t =>
    (contDiff_rectify.differentiable (by simp) t).hasDerivAt
  have h := ((hd (n - rectify t)).comp t ((hd t).const_sub (n : ℝ))).const_sub (n : ℝ)
  rw [show levelClip n = fun t => (n : ℝ) - (rectify ∘ fun t => (n : ℝ) - rectify t) t from rfl,
    h.deriv]
  have h1 := deriv_rectify_pos ht.1
  have h2 := deriv_rectify_pos (t := n - rectify t) (by linarith [rectify_le ht.1.le, ht.2])
  nlinarith

theorem strictMonoOn_levelClip (n : ℕ) : StrictMonoOn (levelClip n) (Icc (0 : ℝ) n) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_levelClip n).continuous.continuousOn
    fun _ ht => deriv_levelClip_pos (by rwa [interior_Icc] at ht)

/-- The clip does not move a number past one that it keeps. -/
theorem levelClip_le_iff {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (n - 1 / 4)) :
    levelClip n t ≤ s ↔ t ≤ s := by
  have h := levelClip_of_mem hs
  refine ⟨fun ht => ?_, fun ht => h ▸ monotone_levelClip n ht⟩
  by_contra! hst
  rcases le_total t n with hn | hn
  · have := strictMonoOn_levelClip n ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [hs.1], hn⟩ hst
    linarith
  · rw [levelClip_of_le hn] at ht
    linarith [hs.2]

theorem le_levelClip_iff {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (n - 1 / 4)) :
    s ≤ levelClip n t ↔ s ≤ t := by
  have h := levelClip_of_mem hs
  refine ⟨fun ht => ?_, fun ht => h.ge.trans (monotone_levelClip n ht)⟩
  by_contra! hst
  rcases le_total 0 t with hn | hn
  · have := strictMonoOn_levelClip n ⟨hn, by linarith [hs.2]⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hst
    linarith
  · rw [levelClip_of_nonpos n hn] at ht
    linarith [hs.1]

/-- The clip keeps the levels at `i` and a half with `0 ≤ i < n` and has no others. -/
theorem levelClip_eq_half_iff {i : ℤ} :
    levelClip n t = i + 1 / 2 ↔ i ∈ Ico (0 : ℤ) n ∧ t = i + 1 / 2 := by
  have key : ∀ {i : ℤ}, i ∈ Ico (0 : ℤ) n → ((i : ℝ) + 1 / 2) ∈ Icc (1 / 4 : ℝ) (n - 1 / 4) :=
    fun {i} hi => by
      have h1 : (0 : ℝ) ≤ i := by exact_mod_cast hi.1
      have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi.2
      constructor <;> linarith
  refine ⟨fun h => ?_, fun h => by rw [h.2, levelClip_of_mem (key h.1)]⟩
  have hm := h ▸ levelClip_mem_Icc n t
  have hi : i ∈ Ico (0 : ℤ) n := by
    constructor
    · have : (-1 : ℝ) < i := by linarith [hm.1]
      have : (-1 : ℤ) < i := by exact_mod_cast this
      omega
    · have : (i : ℝ) < n := by linarith [hm.2]
      exact_mod_cast this
  refine ⟨hi, (strictMonoOn_levelClip n).injOn ?_
    ⟨by linarith [(key hi).1], by linarith [(key hi).2]⟩ (h.trans (levelClip_of_mem (key hi)).symm)⟩
  by_contra hn
  rcases not_and_or.1 hn with h' | h'
  · rw [levelClip_of_nonpos n (not_le.1 h').le] at h
    linarith [(key hi).1]
  · rw [levelClip_of_le (not_le.1 h').le] at h
    linarith [(key hi).2]

/-- At its levels a clipped function is locally the function. -/
theorem eventuallyEq_levelClip {X : Type*} [TopologicalSpace X] {U : X → ℝ} {x : X}
    (hU : ContinuousAt U x) {i : ℤ} (h : levelClip n (U x) = i + 1 / 2) :
    (fun y => levelClip n (U y)) =ᶠ[𝓝 x] U := by
  obtain ⟨hin, hUx⟩ := levelClip_eq_half_iff.1 h
  have h1 : (0 : ℝ) ≤ i := by exact_mod_cast hin.1
  have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hin.2
  filter_upwards [hU.eventually_mem (Icc_mem_nhds (a := (1 / 4 : ℝ)) (b := n - 1 / 4) (x := U x)
    (by linarith) (by linarith))] with y hy
  exact levelClip_of_mem hy

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {U : N → ℝ}

/-- The levels of a clipped function. -/
theorem levelSlice_levelClip (i : ℤ) : P.levelSlice (fun x => levelClip n (U x)) i =
    if i ∈ Finset.Ico (0 : ℤ) n then P.levelSlice U i else ∅ := by
  ext x
  simp only [Piece.levelSlice, mem_ofPred_eq, levelClip_eq_half_iff, ← Finset.coe_Ico,
    Finset.mem_coe]
  split_ifs with hi <;> simp [hi]

/-- The levels of a clipped function are transversal with those of the function. -/
theorem areLevelsTransversal_levelClip (h : P.AreLevelsTransversal U) (hU : Continuous U) :
    P.AreLevelsTransversal fun x => levelClip n (U x) := by
  intro x hx i hi
  have hev := eventuallyEq_levelClip hU.continuousAt hi
  obtain ⟨h1, h2⟩ := h x hx i (levelClip_eq_half_iff.1 hi).2
  refine ⟨by rwa [hev.mfderiv_eq], fun h0 => ?_⟩
  rw [(hev.prodMk (EventuallyEq.rfl (f := P.height))).mfderiv_eq]
  exact h2 h0

end FurtherTheorems.ZeroSurgery

end

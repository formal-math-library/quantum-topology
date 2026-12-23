/-
The Heegaard surface of the open book with trivial monodromy, cut along the circles of its diagram.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFun
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# The surface without the circles

The closed 3-manifold to which the disc with a cluster of holes spins is split by the surface of the
points whose last coordinate vanishes, the double of the disc with holes.  The circles of its
Heegaard diagram are the doubles of the vertical lines above or below the holes.  Without them the
surface is connected.

## Main results

* `FurtherProofs.KuperbergHennings.isPathConnected_slitPage`: the disc with holes without the
  vertical lines on one side of the holes.
* `FurtherProofs.KuperbergHennings.isConnected_surface_diff`: the surface without the circles.
-/

open Set Manifold Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} {σ : ℝ}

variable (n σ) in
/-- The page with holes about the slots, without the vertical lines above (for `σ = 1`) or below
(for `σ = -1`) the holes. -/
def slitPage : Set ℂ :=
  {q | discFun n (shrink n q) ≤ 0 ∧ ∀ k : Fin n, q.re = k.val → σ * q.im ≤ 0}

theorem mem_slitPage_iff {q : ℂ} : q ∈ slitPage n σ ↔
    q ∈ Metric.closedBall (expand n 0) (20 * (n + 1)) ∧ (∀ k : Fin n, 1 / 20 ≤ ‖q - k.val‖) ∧
      ∀ k : Fin n, q.re = k.val → σ * q.im ≤ 0 := by
  have h := norm_expand_sub (n := n) (shrink n q) 0
  rw [expand_shrink, sub_zero] at h
  rw [slitPage, mem_ofPred_eq, discFun_nonpos_iff, expand_shrink, Metric.mem_closedBall,
    dist_eq_norm, h, and_assoc, mul_le_iff_le_one_right (by positivity)]

/-- The box about the slots lies in the disc. -/
theorem mem_closedBall_of_box {q : ℂ} (h₁ : -1 ≤ q.re) (h₂ : q.re ≤ n - 1 / 2) (h₃ : |q.im| ≤ 1) :
    q ∈ Metric.closedBall (expand n 0) (20 * (n + 1)) := by
  have h := norm_sub_middle_lt h₁ h₂ h₃
  rw [Metric.mem_closedBall, dist_eq_norm, expand,
    show q - ((n - 1) / 2 + 20 * (n + 1) * (0 - 4 / 5)) =
      q - (n - 1) / 2 + ((16 * (n + 1) : ℝ) : ℂ) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

theorem joinedIn_of_convex {S C : Set ℂ} (hC : Convex ℝ C) (hCS : C ⊆ S) {p q : ℂ} (hp : p ∈ C)
    (hq : q ∈ C) : JoinedIn S p q :=
  ((hC.isPathConnected ⟨p, hp⟩).joinedIn p hp q hq).mono hCS

/-- **The page without the vertical lines on one side of the holes is connected.** -/
theorem isPathConnected_slitPage (hσ : |σ| = 1) : IsPathConnected (slitPage n σ) := by
  have hB : Convex ℝ (Metric.closedBall (expand n 0) (20 * (n + 1))) := convex_closedBall _ _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hσ' : ∀ t, |σ * t| = |t| := fun t => by rw [abs_mul, hσ, one_mul]
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hre : ∀ (q : ℂ) (k : Fin n), |q.re - k.val| ≤ ‖q - k.val‖ := fun q k => by
    simpa using Complex.abs_re_le_norm (q - k.val)
  have him : ∀ (q : ℂ) (k : Fin n), |q.im| ≤ ‖q - k.val‖ := fun q k => by
    simpa using Complex.abs_im_le_norm (q - k.val)
  have hline : ∀ (a b c : ℝ), Convex ℝ {q : ℂ | a * q.re + b * q.im ≤ c} := fun a b c =>
    convex_halfSpace_le ⟨fun p q => by simp; ring, fun r q => by simp; ring⟩ c
  let b : ℂ := ⟨-(1 / 2), -(σ / 10)⟩
  have hbox : ∀ x : ℝ, -1 ≤ x → x ≤ n - 1 / 2 →
      (⟨x, -(σ / 10)⟩ : ℂ) ∈ Metric.closedBall (expand n 0) (20 * (n + 1)) := fun x h1 h2 =>
    mem_closedBall_of_box h1 h2 (by
      rw [abs_neg, abs_div, hσ]
      norm_num [abs_of_pos])
  have hb : σ * -(σ / 10) = -(1 / 10) := by linear_combination (-1 / 10) * hσσ
  -- on the free side of the holes
  have hA : ∀ q ∈ Metric.closedBall (expand n 0) (20 * (n + 1)), σ * q.im ≤ -(1 / 20) →
      JoinedIn (slitPage n σ) b q := fun q hq hq' => by
    refine joinedIn_of_convex (hB.inter (hline 0 σ (-(1 / 20)))) (fun z hz => ?_)
      ⟨hbox _ (by norm_num) (by linarith), ?_⟩ ⟨hq, ?_⟩
    · have h1 : 0 * z.re + σ * z.im ≤ -(1 / 20) := hz.2
      rw [zero_mul, zero_add] at h1
      refine mem_slitPage_iff.2 ⟨hz.1, fun k => le_trans ?_ (him z k), fun k _ => by linarith⟩
      rw [← hσ' z.im]
      exact le_trans (by linarith) (neg_le_abs _)
    · change 0 * _ + σ * -(σ / 10) ≤ _
      linarith
    · change 0 * _ + σ * q.im ≤ _
      linarith
  have hA' : ∀ x : ℝ, -1 ≤ x → x ≤ n - 1 / 2 → JoinedIn (slitPage n σ) b ⟨x, -(σ / 10)⟩ :=
    fun x h1 h2 => hA _ (hbox x h1 h2) (by simp only; linarith)
  -- along the vertical lines beside the holes
  have hcol : ∀ q ∈ Metric.closedBall (expand n 0) (20 * (n + 1)), -1 ≤ q.re → q.re ≤ n - 1 / 2 →
      (∀ k : Fin n, 1 / 20 ≤ |q.re - k.val|) → JoinedIn (slitPage n σ) b q :=
    fun q hq h1 h2 hk => by
    refine (hA' q.re h1 h2).trans (joinedIn_of_convex
      ((hB.inter (convex_halfSpace_re_le q.re)).inter (convex_halfSpace_re_ge q.re))
      (fun z hz => ?_) ⟨⟨hbox _ h1 h2, le_refl q.re⟩, le_refl q.re⟩
      ⟨⟨hq, le_refl q.re⟩, le_refl q.re⟩)
    have h3 : z.re = q.re := le_antisymm hz.1.2 hz.2
    refine mem_slitPage_iff.2 ⟨hz.1.1, fun k => le_trans ?_ (hre z k), fun k h4 => ?_⟩
    · rw [h3]
      exact hk k
    · have h5 := hk k
      rw [← h3, h4, sub_self, abs_zero] at h5
      norm_num at h5
  -- beside all holes
  have hside : ∀ z ∈ Metric.closedBall (expand n 0) (20 * (n + 1)),
      (∀ k : Fin n, 1 / 20 ≤ |z.re - k.val|) → z ∈ slitPage n σ := fun z hz hk => by
    refine mem_slitPage_iff.2 ⟨hz, fun k => (hk k).trans (hre z k), fun k h4 => ?_⟩
    have h5 := hk k
    rw [h4, sub_self, abs_zero] at h5
    norm_num at h5
  have hk0 : ∀ k : Fin n, (0 : ℝ) ≤ k.val ∧ (k.val : ℝ) + 1 ≤ n := fun k =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast k.isLt⟩
  refine ⟨b, (hA' (-(1 / 2)) (by norm_num) (by linarith)).source_mem, fun {q} hq => ?_⟩
  obtain ⟨hq1, hq2, hq3⟩ := mem_slitPage_iff.1 hq
  rcases le_or_gt (σ * q.im) (-(1 / 20)) with h1 | h1
  · exact hA q hq1 h1
  rcases le_or_gt q.re (-(1 / 20)) with h2 | h2
  · refine joinedIn_of_convex (hB.inter (convex_halfSpace_re_le (-(1 / 20)))) (fun z hz => ?_)
      ⟨hbox _ (by norm_num) (by linarith), (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 20))⟩ ⟨hq1, h2⟩
    have h3 : z.re ≤ -(1 / 20) := hz.2
    exact hside z hz.1 fun k => le_trans (by linarith [(hk0 k).1]) (neg_le_abs _)
  rcases le_or_gt ((n : ℝ) - 19 / 20) q.re with h3 | h3
  · refine (hA' (n - 1 / 2) (by linarith) le_rfl).trans (joinedIn_of_convex
      (hB.inter (convex_halfSpace_re_ge ((n : ℝ) - 19 / 20))) (fun z hz => ?_)
      ⟨hbox _ (by linarith) le_rfl, (by linarith : (n - 19 / 20 : ℝ) ≤ n - 1 / 2)⟩ ⟨hq1, h3⟩)
    have h4 : (n : ℝ) - 19 / 20 ≤ z.re := hz.2
    exact hside z hz.1 fun k => le_trans (by linarith [(hk0 k).2]) (le_abs_self _)
  by_cases h4 : ∀ k : Fin n, 1 / 20 ≤ |q.re - k.val|
  · exact hcol q hq1 (by linarith) (by linarith) h4
  push Not at h4
  obtain ⟨k, h4⟩ := h4
  -- beside the line over the hole `k`
  have hj : ∀ x : ℝ, |x - k.val| ≤ 1 / 20 → ∀ j : Fin n, j ≠ k → 1 / 20 ≤ |x - j.val| :=
    fun x hx j hjk => by
    have h5 : (1 : ℝ) ≤ |(k.val : ℝ) - j.val| := by
      have h6 : (1 : ℤ) ≤ |(k.val : ℤ) - j.val| := Int.one_le_abs (sub_ne_zero.2 fun h =>
        hjk (Fin.ext (by exact_mod_cast h.symm)))
      exact_mod_cast h6
    have h6 := abs_sub_le (k.val : ℝ) x j.val
    rw [abs_sub_comm (k.val : ℝ) x] at h6
    linarith
  have hnear : ∀ z ∈ Metric.closedBall (expand n 0) (20 * (n + 1)), z.re ≠ k.val →
      |z.re - k.val| ≤ 1 / 20 → 1 / 20 ≤ ‖z - k.val‖ → z ∈ slitPage n σ := fun z hz h0 h5 h6 => by
    refine mem_slitPage_iff.2 ⟨hz, fun j => ?_, fun j h7 => ?_⟩ <;> by_cases hjk : j = k
    · exact hjk ▸ h6
    · exact (hj _ h5 j hjk).trans (hre z j)
    · exact absurd (hjk ▸ h7) h0
    · have h8 := hj _ h5 j hjk
      rw [h7, sub_self, abs_zero] at h8
      norm_num at h8
  have hsq : ∀ z : ℂ, ‖z - k.val‖ ^ 2 = (z.re - k.val) ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h0 : q.re ≠ k.val := fun h5 => by
    have h6 := hsq q
    rw [h5, sub_self, zero_pow two_ne_zero, zero_add, ← sq_abs q.im, ← hσ',
      abs_of_nonpos (hq3 k h5)] at h6
    nlinarith [hq2 k, hq3 k h5]
  obtain ⟨τ, hτ, hτq⟩ : ∃ τ : ℝ, |τ| = 1 ∧ τ * (q.re - k.val) = |q.re - k.val| := by
    rcases lt_or_gt_of_ne h0 with h5 | h5
    · exact ⟨-1, by simp, by rw [abs_of_neg (sub_neg.2 h5)]; ring⟩
    · exact ⟨1, by simp, by rw [abs_of_pos (sub_pos.2 h5), one_mul]⟩
  have hττ : τ * τ = 1 := by rw [← abs_mul_abs_self, hτ, one_mul]
  have hpos : 0 < |q.re - k.val| := abs_pos.2 (sub_ne_zero.2 h0)
  -- a convex set from `q` to the vertical line beside the hole
  have key : ∀ (y : ℝ) (C : Set ℂ), Convex ℝ C → |y| ≤ 1 / 20 → q ∈ C →
      (⟨k.val + τ / 20, y⟩ : ℂ) ∈ C → (∀ z ∈ C, |q.re - k.val| ≤ |z.re - k.val| →
        1 / 20 ≤ ‖z - k.val‖) → JoinedIn (slitPage n σ) b q := fun y C hC hy hqC heC h5 => by
    have h6 := abs_le.1 hτ.le
    have h7 := hk0 k
    have h8 : |(k.val + τ / 20 : ℝ) - k.val| = 1 / 20 := by
      rw [add_sub_cancel_left, abs_div, hτ]
      norm_num [abs_of_pos]
    have he : (⟨k.val + τ / 20, y⟩ : ℂ) ∈ Metric.closedBall (expand n 0) (20 * (n + 1)) :=
      mem_closedBall_of_box (by simp only; linarith) (by simp only; linarith)
        (hy.trans (by norm_num))
    refine (hcol _ he (by simp only; linarith) (by simp only; linarith) fun j => ?_).trans
      (joinedIn_of_convex (((hB.inter hC).inter
        (hline (-τ) 0 (-(τ * k.val) - |q.re - k.val|))).inter (hline τ 0 (τ * k.val + 1 / 20)))
        (fun z hz => ?_) ⟨⟨⟨he, heC⟩, ?_⟩, ?_⟩ ⟨⟨⟨hq1, hqC⟩, ?_⟩, ?_⟩)
    · by_cases hjk : j = k
      · exact hjk ▸ h8.ge
      · exact hj _ h8.le j hjk
    · have h9 : -τ * z.re + 0 * z.im ≤ -(τ * k.val) - |q.re - k.val| := hz.1.2
      have h10 : τ * z.re + 0 * z.im ≤ τ * k.val + 1 / 20 := hz.2
      have h11 : |z.re - k.val| = τ * (z.re - k.val) := by
        rw [← abs_of_pos (by linarith : 0 < τ * (z.re - k.val)), abs_mul, hτ, one_mul]
      refine hnear z hz.1.1.1 (fun h => ?_) (by linarith) (h5 z hz.1.1.2 (by linarith))
      rw [h, sub_self, abs_zero, mul_zero] at h11
      rw [h] at h9
      linarith
    · change -τ * (k.val + τ / 20) + 0 * y ≤ _
      linarith
    · change τ * (k.val + τ / 20) + 0 * y ≤ _
      linarith
    · change -τ * q.re + 0 * q.im ≤ _
      linarith
    · change τ * q.re + 0 * q.im ≤ _
      linarith
  rcases le_or_gt (1 / 20) (σ * q.im) with h5 | h5
  · refine key (σ / 20) _ (hline 0 (-σ) (-(1 / 20))) ?_ ?_ ?_ fun z hz _ => le_trans ?_ (him z k)
    · rw [abs_div, hσ]
      norm_num [abs_of_pos]
    · change 0 * q.re + -σ * q.im ≤ _
      linarith
    · change 0 * (k.val + τ / 20) + -σ * (σ / 20) ≤ _
      linarith
    · have h6 : 0 * z.re + -σ * z.im ≤ -(1 / 20) := hz
      rw [← hσ' z.im]
      exact le_trans (by linarith) (le_abs_self _)
  · refine key q.im _ ((convex_halfSpace_im_le q.im).inter (convex_halfSpace_im_ge q.im)) ?_
      ⟨le_refl q.im, le_refl q.im⟩ ⟨le_refl q.im, le_refl q.im⟩ fun z hz h6 => ?_
    · rw [← hσ']
      exact abs_le.2 ⟨by linarith, h5.le⟩
    · refine (hq2 k).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
      rw [hsq, hsq, show z.im = q.im from le_antisymm hz.1 hz.2]
      have := sq_le_sq.2 h6
      linarith

/-- The two sheets of the surface over the disc with holes. -/
def sheet (n : ℕ) (τ : ℝ) (q : ℂ) : Ambient :=
  (toPlane (shrink n q), !₂[τ * √(-discFun n (shrink n q)), 0])

theorem continuous_sheet (n : ℕ) (τ : ℝ) : Continuous (sheet n τ) := by
  have h := (contDiff_discFun n).continuous.comp (contDiff_shrink n).continuous
  refine (toPlane.continuous.comp (contDiff_shrink n).continuous).prodMk ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.mul h.neg.sqrt
  · exact continuous_const

/-- **The surface without the circles of the diagram is connected.** -/
theorem isConnected_surface_diff (hσ : |σ| = 1) :
    IsConnected {y : (isDefining_discFun n).Carrier | ((isDefining_discFun n).val y).2 1 = 0 ∧
      ∀ k : Fin n, ((isDefining_discFun n).val y).1 0 = (shrink n k.val).re →
        σ * ((isDefining_discFun n).val y).1 1 ≤ 0} := by
  have hN : (0 : ℝ) < 20 * (n + 1) := by positivity
  have hslit : ∀ q : ℂ, (∀ k : Fin n, q.re = k.val → σ * q.im ≤ 0) ↔
      ∀ k : Fin n, (shrink n q).re = (shrink n k.val).re → σ * (shrink n q).im ≤ 0 := fun q => by
    refine forall_congr' fun k => ?_
    rw [re_shrink, re_shrink, im_shrink, mul_div_assoc', div_le_iff₀ hN, zero_mul, add_right_inj,
      div_left_inj' hN.ne', sub_left_inj, Complex.natCast_re]
  have himage : (isDefining_discFun n).val '' {y | ((isDefining_discFun n).val y).2 1 = 0 ∧
      ∀ k : Fin n, ((isDefining_discFun n).val y).1 0 = (shrink n k.val).re →
        σ * ((isDefining_discFun n).val y).1 1 ≤ 0} =
      sheet n 1 '' slitPage n σ ∪ sheet n (-1) '' slitPage n σ := by
    ext ⟨p, v⟩
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, h3⟩
      have h4 := (isDefining_discFun n).spinFun_val y
      rw [h3] at h1 h2 h4
      simp only at h1 h2
      rw [spinFun, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h1] at h4
      simp only at h4
      have h5 : expand n (toPlane.symm p) ∈ slitPage n σ := by
        refine ⟨?_, (hslit _).2 ?_⟩ <;> rw [shrink_expand]
        · nlinarith
        · simpa [← toPlane_apply_zero, ← toPlane_apply_one] using h2
      have h6 : √(-discFun n (toPlane.symm p)) = |v 0| := by
        rw [← Real.sqrt_sq_eq_abs]
        congr 1
        linarith
      have h7 : ∀ τ : ℝ, τ * |v 0| = v 0 → sheet n τ (expand n (toPlane.symm p)) = (p, v) :=
        fun τ h8 => by
        refine Prod.ext (by simp [sheet]) (PiLp.ext fun i => ?_)
        fin_cases i
        · simp [sheet, h6, h8]
        · simp [sheet, h1]
      rcases le_total 0 (v 0) with h8 | h8
      · exact .inl ⟨_, h5, h7 1 (by rw [abs_of_nonneg h8, one_mul])⟩
      · exact .inr ⟨_, h5, h7 (-1) (by rw [abs_of_nonpos h8]; ring)⟩
    · have h : ∀ τ : ℝ, τ ^ 2 = 1 → ∀ q ∈ slitPage n σ, sheet n τ q ∈
          (isDefining_discFun n).val '' {y | ((isDefining_discFun n).val y).2 1 = 0 ∧
            ∀ k : Fin n, ((isDefining_discFun n).val y).1 0 = (shrink n k.val).re →
              σ * ((isDefining_discFun n).val y).1 1 ≤ 0} := fun τ hτ q hq => by
        have h1 : spinFun (fun p => discFun n (toPlane.symm p)) (sheet n τ q) = 0 := by
          rw [spinFun, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [sheet, mul_pow, hτ, Real.sq_sqrt (neg_nonneg.2 hq.1)]
        refine ⟨(isDefining_discFun n).point _ h1, ⟨by simp [sheet], ?_⟩, rfl⟩
        simpa [sheet] using (hslit q).1 hq.2
      rintro (⟨q, hq, h1⟩ | ⟨q, hq, h1⟩)
      · exact h1 ▸ h 1 (by norm_num) q hq
      · exact h1 ▸ h (-1) (by norm_num) q hq
  have hconn : IsConnected (sheet n 1 '' slitPage n σ ∪ sheet n (-1) '' slitPage n σ) := by
    have h := (isPathConnected_slitPage (n := n) hσ).isConnected
    have h0 : discFun n (-1) = 0 := by
      rw [discFun_of_far (by rw [← neg_add', norm_neg]; norm_num)]
      simp
    have h1 : expand n (-1) ∈ slitPage n σ := by
      refine ⟨?_, (hslit _).2 ?_⟩ <;> rw [shrink_expand]
      · exact h0.le
      · simp
    refine IsConnected.union ⟨sheet n 1 (expand n (-1)), ⟨_, h1, rfl⟩, _, h1, ?_⟩
      (h.image _ (continuous_sheet n 1).continuousOn)
      (h.image _ (continuous_sheet n (-1)).continuousOn)
    simp [sheet, h0]
  rw [← himage] at hconn
  exact ⟨image_nonempty.1 hconn.nonempty,
    (isDefining_discFun n).isEmbedding_val.isInducing.isPreconnected_image.1 hconn.isPreconnected⟩

end FurtherProofs.KuperbergHennings

end

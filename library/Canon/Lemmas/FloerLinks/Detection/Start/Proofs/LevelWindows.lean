/-
Lemmas only: a transverse level of a rounded interface has windows near the zeros on the interface.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignDirection
import Canon.Lemmas.FloerLinks.Detection.NearClass.WindowArcs
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.ZeroLink
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.InterfaceSet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The windows of a level of a rounded interface

Where a function cuts an interface, the link cut out by it on the level `15/16` of the rounded
outside lies near the zeros on the interface once the overlap is narrow.  In the window of such a
zero the share of the outside grows with the two signed offsets, so two points of the link differ
by opposite signs in them and by a bounded multiple of this along the third axis.  A link turned
positively round the gradients advances in the direction of the window.

## Main definitions

* `FloerLinks.Lattice.CurveWindow.shareAt`

## Main results

* `FloerLinks.Lattice.exists_level_windows`

This file contains lemmas and the helpers for them only.
-/

open Set Metric Filter Topology Grid.Cubical
open FloerLinks.Detection (outerFaces tripleDet tripleDet_eq)
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace FloerLinks.Lattice

/-- The step grows strictly where it is strictly between zero and one. -/
theorem step_lt_step {s t : ℝ} (h : s < t) (h₀ : 0 < step s) (h₁ : step s < 1) :
    step s < step t := by
  have hs : -1 / 4 < s ∧ s < 1 / 4 := ⟨by by_contra hn; exact h₀.ne' (step_of_le (not_lt.1 hn)),
    by by_contra hn; exact h₁.ne (step_of_ge (not_lt.1 hn))⟩
  have hmono : StrictMonoOn step (Icc (-1 / 4) (1 / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_step.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact deriv_step_pos hx.1 hx.2
  exact (hmono ⟨hs.1.le, hs.2.le⟩ ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩
    (lt_min h hs.2)).trans_le (monotone_step (min_le_left t (1 / 4)))

/-- A cut-off value is `15/16` just when the value is. -/
theorem mul_cutoff_eq_iff (s : ℝ) : s * cutoff s = 15 / 16 ↔ s = 15 / 16 := by
  rcases le_or_gt (7 / 8) s with h | h
  · rw [cutoff_of_ge h, mul_one]
  · refine ⟨fun e => ?_, fun e => by linarith⟩
    have h₀ : 0 ≤ cutoff s := Real.smoothTransition.nonneg _
    have h₁ : cutoff s ≤ 1 := Real.smoothTransition.le_one _
    exfalso
    nlinarith

namespace CornerShape

/-- The share grows with both shares. -/
theorem share_le_share (c : CornerShape) {A A' B B' : ℝ} (hA : 0 ≤ A) (hA' : A ≤ A') (h₁ : A' ≤ 1)
    (hB : 0 ≤ B) (hB' : B ≤ B') (h₂ : B' ≤ 1) : c.share A B ≤ c.share A' B' := by
  cases c
  · exact hA'
  · exact mul_le_mul hA' hB' hB (hA.trans hA')
  · show A + B - A * B ≤ A' + B' - A' * B'
    nlinarith [mul_nonneg (sub_nonneg.2 hA') (sub_nonneg.2 (hB'.trans h₂)),
      mul_nonneg (sub_nonneg.2 hB') (sub_nonneg.2 h₁)]

/-- At the level `15/16` the share of steps grows strictly with both coordinates. -/
theorem lt_share (c : CornerShape) {p p' q q' : ℝ} (hp : p < p')
    (hq : q < q' ∨ c = .straight) (h : c.share (step p) (step q) = 15 / 16) :
    15 / 16 < c.share (step p') (step q') := by
  have a₀ := step_nonneg p
  have a₁ := step_le_one p
  have b₀ := step_nonneg q
  have b₁ := step_le_one q
  have a' := monotone_step hp.le
  have a₂ := step_le_one p'
  have b₂ := step_le_one q'
  cases c
  · change step p = 15 / 16 at h
    change 15 / 16 < step p'
    rw [← h]
    exact step_lt_step hp (by linarith) (by linarith)
  · obtain hq : q < q' := hq.resolve_right (by simp)
    have b' := monotone_step hq.le
    change step p * step q = 15 / 16 at h
    change 15 / 16 < step p' * step q'
    rcases a₁.eq_or_lt with e | hlt
    · rw [e, one_mul] at h
      rw [show step p' = 1 by linarith, one_mul]
      linarith [step_lt_step hq (by linarith) (by linarith)]
    · have hA : 0 < step p := a₀.lt_of_ne fun e => by rw [← e, zero_mul] at h; linarith
      have hB : 0 < step q := b₀.lt_of_ne fun e => by rw [← e, mul_zero] at h; linarith
      nlinarith [mul_lt_mul_of_pos_right (step_lt_step hp hA hlt) hB,
        mul_le_mul_of_nonneg_left b' (a₀.trans a')]
  · obtain hq : q < q' := hq.resolve_right (by simp)
    have b' := monotone_step hq.le
    change step p + step q - step p * step q = 15 / 16 at h
    change 15 / 16 < step p' + step q' - step p' * step q'
    rcases a₀.eq_or_lt with e | hpos
    · rw [← e] at h a'
      have := step_lt_step hq (by linarith) (by linarith)
      nlinarith [mul_nonneg a' (sub_nonneg.2 b₂)]
    · have hA : step p < 1 := a₁.lt_of_ne fun e => by rw [e] at h; linarith
      have hB : step q < 1 := b₁.lt_of_ne fun e => by rw [e] at h; linarith
      nlinarith [mul_lt_mul_of_pos_right (step_lt_step hp hpos hA) (sub_pos.2 hB),
        mul_nonneg (sub_nonneg.2 a₂) (sub_nonneg.2 b')]

end CornerShape

/-- Different planes have different axes. -/
theorem axisIndex_ne {a b : Plane} (h : a ≠ b) : axisIndex a ≠ axisIndex b := by
  cases a <;> cases b <;> simp [axisIndex] at h ⊢

/-- A vector is no longer than the sum of its coordinates on three different axes. -/
theorem norm_le_axes {a b r : Plane} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) (x : Space) :
    ‖x‖ ≤ |x (axisIndex a)| + |x (axisIndex b)| + |x (axisIndex r)| := by
  refine (norm_le_sum_abs x).trans (le_of_eq ?_)
  cases a <;> cases b <;> cases r <;> simp at hab har hbr <;> simp [axisIndex] <;> ring

/-- The determinant with two of three axes. -/
theorem tripleDet_axes {a b r : Plane} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) (T : Space)
    (c d : ℝ) :
    tripleDet T (EuclideanSpace.single (axisIndex a) c) (EuclideanSpace.single (axisIndex r) d) =
        -(axisTurn a b * c * d * T (axisIndex b)) ∧
      tripleDet T (EuclideanSpace.single (axisIndex b) c) (EuclideanSpace.single (axisIndex r) d) =
        axisTurn a b * c * d * T (axisIndex a) := by
  rw [tripleDet_eq, tripleDet_eq]
  cases a <;> cases b <;> cases r <;> simp at hab har hbr <;>
    simp [axisTurn, axisIndex] <;> constructor <;> ring

/-- A function changing at a rate along an axis on a segment changes as much over it. -/
theorem mul_abs_le_abs_sub {g : Space → ℝ} (hg : Differentiable ℝ g) {σ m : ℝ} (hσ : |σ| = 1)
    {e y z : Space} {ρ t : ℝ} (he : ‖e‖ = 1) (hy : dist y z + |t| ≤ ρ)
    (hs : ∀ x, dist x z ≤ ρ → m ≤ σ * fderiv ℝ g x e) :
    (0 ≤ t → m * t ≤ σ * g (y + t • e) - σ * g y) ∧
      (t ≤ 0 → m * -t ≤ σ * g y - σ * g (y + t • e)) ∧
        m * |t| ≤ |g (y + t • e) - g y| := by
  have hd : ∀ s, HasDerivAt (fun s : ℝ => σ * g (y + s • e))
      (σ * fderiv ℝ g (y + s • e) e) s := fun s => by
    have hl : HasDerivAt (fun s : ℝ => y + s • e) e s := by
      simpa using ((hasDerivAt_id' s).smul_const e).const_add y
    exact ((hg _).hasFDerivAt.comp_hasDerivAt s hl).const_mul σ
  have key : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Icc a b, |s| ≤ |t|) →
      m * (b - a) ≤ σ * g (y + b • e) - σ * g (y + a • e) := fun a b hab hin => by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (fun s hs' => ?_)
      a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
    rw [(hd s).deriv]
    refine hs _ ?_
    have h₁ := hin s (interior_subset hs')
    have h₂ : dist (y + s • e) y = |s| := by simp [dist_eq_norm, norm_smul, he]
    linarith [dist_triangle (y + s • e) y z]
  have h₁ : 0 ≤ t → m * t ≤ σ * g (y + t • e) - σ * g y := fun ht => by
    simpa using key 0 t ht fun s hs' => by
      rw [abs_of_nonneg hs'.1, abs_of_nonneg ht]
      exact hs'.2
  have h₂ : t ≤ 0 → m * -t ≤ σ * g y - σ * g (y + t • e) := fun ht => by
    simpa using key t 0 ht fun s hs' => by
      rw [abs_of_nonpos hs'.2, abs_of_nonpos ht]
      linarith [hs'.1]
  refine ⟨h₁, h₂, ?_⟩
  have e₁ : |σ * g (y + t • e) - σ * g y| = |g (y + t • e) - g y| := by
    rw [← mul_sub, abs_mul, hσ, one_mul]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, ← e₁]
    exact (h₁ ht).trans (le_abs_self _)
  · rw [abs_of_nonpos ht, ← e₁, abs_sub_comm]
    exact (h₂ ht).trans (le_abs_self _)

namespace CurveWindow

variable {N : ℕ} {P : Finset Vertex} {g : Space → ℝ} {z : Space} {ρ m : ℝ}
  (w : CurveWindow N P g z ρ m)

/-- The offset from the corner on the first axis, growing towards the outside. -/
def offA (y : Space) : ℝ :=
  sideSgn w.sideA * (y (axisIndex w.axisA) * N - normalCoord w.axisA w.corner)

/-- The offset from the corner on the second axis, growing towards the outside. -/
def offB (y : Space) : ℝ :=
  sideSgn w.sideB * (y (axisIndex w.axisB) * N - normalCoord w.axisB w.corner)

/-- The share of the outside for an overlap. -/
def shareAt (κ : ℝ) (y : Space) : ℝ :=
  w.shape.share (step (w.offA y / κ)) (step (w.offB y / κ))

variable {κ : ℝ}

/-- The rounded outside in the window. -/
theorem overlapFun_eq_shareAt (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκ₂ : κ ≤ N * ρ) {y : Space}
    (hy : dist y z ≤ ρ) :
    overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ (latticeCoords N y) =
      w.shareAt κ y * cutoff (w.shareAt κ y) := by
  rw [w.overlap κ hκ hκ₁ hκ₂ y hy]
  simp only [sideWeight_eq_step, pointCoord_latticeCoords, ← mul_div_assoc]
  rfl

/-- The level in the window. -/
theorem overlapFun_eq_iff (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκ₂ : κ ≤ N * ρ) {y : Space}
    (hy : dist y z ≤ ρ) :
    overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ (latticeCoords N y) = 15 / 16 ↔
      w.shareAt κ y = 15 / 16 := by
  rw [w.overlapFun_eq_shareAt hκ hκ₁ hκ₂ hy, mul_cutoff_eq_iff]

/-- The share is smooth. -/
theorem contDiff_shareAt : ContDiff ℝ ∞ (w.shareAt κ) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun y : Space => y i := fun i => by fun_prop
  have hA : ContDiff ℝ ∞ fun y => step (w.offA y / κ) := by
    unfold offA
    exact contDiff_step.comp ((contDiff_const.mul
      (((hc _).mul contDiff_const).sub contDiff_const)).div_const κ)
  have hB : ContDiff ℝ ∞ fun y => step (w.offB y / κ) := by
    unfold offB
    exact contDiff_step.comp ((contDiff_const.mul
      (((hc _).mul contDiff_const).sub contDiff_const)).div_const κ)
  show ContDiff ℝ ∞ fun y => w.shape.share (step (w.offA y / κ)) (step (w.offB y / κ))
  cases w.shape
  exacts [hA, hA.mul hB, (hA.add hB).sub (hA.mul hB)]

/-- Moving a point moves the offsets. -/
theorem off_add_smul (y v : Space) (t : ℝ) :
    w.offA (y + t • v) = w.offA y + sideSgn w.sideA * N * v (axisIndex w.axisA) * t ∧
      w.offB (y + t • v) = w.offB y + sideSgn w.sideB * N * v (axisIndex w.axisB) * t := by
  simp only [offA, offB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

/-- The offsets of two points of the level are not both strictly of one sign. -/
theorem not_lt_of_level (hκ : 0 < κ) {y y' : Space} (hy : w.shareAt κ y = 15 / 16)
    (hy' : w.shareAt κ y' = 15 / 16) (hA : w.offA y < w.offA y') :
    ¬(w.offB y < w.offB y' ∨ w.shape = .straight) := fun hB => by
  have := w.shape.lt_share ((div_lt_div_iff_of_pos_right hκ).2 hA)
    (hB.imp_left (div_lt_div_iff_of_pos_right hκ).2) hy
  exact this.ne hy'.symm

/-- The component along the direction. -/
theorem inner_direction (x : Space) :
    ⟪x, w.direction⟫_ℝ = sideSgn w.rising * axisTurn w.axisA w.axisB / 2 *
      ((if w.shape = .straight then 0 else sideSgn w.sideB) * x (axisIndex w.axisA) -
        sideSgn w.sideA * x (axisIndex w.axisB)) := by
  simp only [direction, inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial]

/-- The factor of the direction has modulus a half. -/
theorem abs_factor : |sideSgn w.rising * axisTurn w.axisA w.axisB / 2| = 1 / 2 := by
  unfold sideSgn axisTurn
  split_ifs <;> norm_num

/-- The direction is short. -/
theorem norm_direction_le : ‖w.direction‖ ≤ 1 := by
  have hs : ∀ b, |sideSgn b| = 1 := fun b => by cases b <;> simp [sideSgn]
  have hn : ∀ i : Fin 3, ‖(EuclideanSpace.single i (1 : ℝ) : Space)‖ = 1 := fun i => by simp
  rw [direction, norm_smul, Real.norm_eq_abs, w.abs_factor]
  have := norm_sub_le ((if w.shape = .straight then 0 else sideSgn w.sideB) •
      EuclideanSpace.single (axisIndex w.axisA) (1 : ℝ))
    (sideSgn w.sideA • EuclideanSpace.single (axisIndex w.axisB) (1 : ℝ))
  rw [norm_smul, norm_smul, hn, hn, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    hs] at this
  have h₁ : |(if w.shape = .straight then 0 else sideSgn w.sideB)| ≤ 1 := by
    split_ifs
    · simp
    · exact (hs _).le
  linarith

/-- Two points of the level differ along the two axes by twice their difference in direction. -/
theorem abs_add_abs_le (hN : 0 < N) (hκ : 0 < κ) {y y' : Space} (hy : w.shareAt κ y = 15 / 16)
    (hy' : w.shareAt κ y' = 15 / 16) :
    |(y' - y) (axisIndex w.axisA)| + |(y' - y) (axisIndex w.axisB)| ≤
      2 * |⟪y' - y, w.direction⟫_ℝ| := by
  set dA := (y' - y) (axisIndex w.axisA)
  set dB := (y' - y) (axisIndex w.axisB)
  set a := sideSgn w.sideA * dA
  set b := sideSgn w.sideB * dB
  have hs : ∀ s : Bool, ∀ x : ℝ, |sideSgn s * x| = |x| := fun s x => by
    cases s <;> simp [sideSgn]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ea : w.offA y' - w.offA y = N * a := by
    simp only [a, dA, offA, PiLp.sub_apply]
    ring
  have eb : w.offB y' - w.offB y = N * b := by
    simp only [b, dB, offB, PiLp.sub_apply]
    ring
  have hpos : 0 < a → ¬(0 < b ∨ w.shape = .straight) := fun ha hb =>
    w.not_lt_of_level hκ hy hy' (by nlinarith) (hb.imp_left fun h => by nlinarith)
  have hneg : a < 0 → ¬(b < 0 ∨ w.shape = .straight) := fun ha hb =>
    w.not_lt_of_level hκ hy' hy (by nlinarith) (hb.imp_left fun h => by nlinarith)
  rw [w.inner_direction, abs_mul, w.abs_factor, ← hs w.sideA dA, ← hs w.sideB dB]
  by_cases hstr : w.shape = .straight
  · have ha : a = 0 := le_antisymm (not_lt.1 fun h => hpos h (.inr hstr))
      (not_lt.1 fun h => hneg h (.inr hstr))
    change |a| + |b| ≤ _
    have e₁ := hs w.sideA dB
    have e₂ := hs w.sideB dB
    rw [ha, abs_zero, if_pos hstr, zero_mul, zero_sub, abs_neg]
    change (0 : ℝ) + |sideSgn w.sideB * dB| ≤ 2 * (1 / 2 * |sideSgn w.sideA * dB|)
    linarith
  · have e : |sideSgn w.sideB * dA - sideSgn w.sideA * dB| = |a - b| := by
      rw [← hs w.sideA (sideSgn w.sideB * dA - sideSgn w.sideA * dB),
        ← hs w.sideB (sideSgn w.sideA * (_ - _))]
      congr 1
      simp only [a, b]
      linear_combination sideSgn w.sideA * dA * sideSgn_mul_self w.sideB -
        sideSgn w.sideB * dB * sideSgn_mul_self w.sideA
    rw [if_neg hstr, e]
    change |a| + |b| ≤ _
    have := le_abs_self (a - b)
    have := neg_abs_le (a - b)
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have hb : 0 ≤ b := not_lt.1 fun h => hneg ha (.inl h)
      rw [abs_of_neg ha, abs_of_nonneg hb]
      linarith
    · rw [ha, abs_zero, zero_sub, abs_neg]
      linarith
    · have hb : b ≤ 0 := not_lt.1 fun h => hpos ha (.inl h)
      rw [abs_of_pos ha, abs_of_nonpos hb]
      linarith

/-- Near a point of the level the rounded outside is the share. -/
theorem eventually_eq_shareAt (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκ₂ : κ ≤ N * ρ) {y : Space}
    (hy : dist y z < ρ) (hlev : w.shareAt κ y = 15 / 16) :
    (fun x => overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ (latticeCoords N x)) =ᶠ[𝓝 y]
      w.shareAt κ := by
  filter_upwards [(continuous_id'.dist continuous_const).continuousAt.eventually_lt
      continuousAt_const hy,
    continuousAt_const.eventually_lt w.contDiff_shareAt.continuous.continuousAt
      (show (7 / 8 : ℝ) < w.shareAt κ y by rw [hlev]; norm_num)] with x hx hx'
  rw [w.overlapFun_eq_shareAt hκ hκ₁ hκ₂ hx.le, cutoff_of_ge hx'.le, mul_one]

/-- The differential of the share along a line. -/
theorem hasDerivAt_shareAt_line (y v : Space) :
    HasDerivAt (fun t : ℝ => w.shareAt κ (y + t • v)) (fderiv ℝ (w.shareAt κ) y v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  exact HasFDerivAt.comp_hasDerivAt_of_eq 0
    ((w.contDiff_shareAt.differentiable (by simp) y).hasFDerivAt) hl (by simp)

/-- The share grows towards the outside and does not change along the third axis. -/
theorem fderiv_shareAt (hκ : 0 < κ) (y : Space) :
    0 ≤ fderiv ℝ (w.shareAt κ) y
        (EuclideanSpace.single (axisIndex w.axisA) (sideSgn w.sideA)) ∧
      0 ≤ fderiv ℝ (w.shareAt κ) y
        (EuclideanSpace.single (axisIndex w.axisB) (sideSgn w.sideB)) ∧
      fderiv ℝ (w.shareAt κ) y (EuclideanSpace.single (axisIndex w.axisR) 1) = 0 ∧
      (w.shape = .straight →
        fderiv ℝ (w.shareAt κ) y (EuclideanSpace.single (axisIndex w.axisB) 1) = 0) := by
  have hAB := axisIndex_ne w.ne_ab
  have hAR := axisIndex_ne w.ne_ar
  have hBR := axisIndex_ne w.ne_br
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmono : ∀ v : Space, (∀ s t : ℝ, s ≤ t → w.offA (y + s • v) ≤ w.offA (y + t • v)) →
      (∀ s t : ℝ, s ≤ t → w.offB (y + s • v) ≤ w.offB (y + t • v)) →
      0 ≤ fderiv ℝ (w.shareAt κ) y v := fun v h₁ h₂ => by
    rw [← (w.hasDerivAt_shareAt_line y v).deriv]
    exact Monotone.deriv_nonneg fun s t hst => w.shape.share_le_share (step_nonneg _)
      (monotone_step (div_le_div_of_nonneg_right (h₁ s t hst) hκ.le)) (step_le_one _)
      (step_nonneg _) (monotone_step (div_le_div_of_nonneg_right (h₂ s t hst) hκ.le))
      (step_le_one _)
  refine ⟨hmono _ (fun s t hst => ?_) (fun s t hst => ?_),
    hmono _ (fun s t hst => ?_) (fun s t hst => ?_), ?_, fun hstr => ?_⟩
  · rw [(w.off_add_smul y _ s).1, (w.off_add_smul y _ t).1]
    simp only [PiLp.single_apply, if_true]
    rw [mul_right_comm (sideSgn w.sideA), sideSgn_mul_self, one_mul]
    nlinarith
  · rw [(w.off_add_smul y _ s).2, (w.off_add_smul y _ t).2]
    simp [hAB.symm]
  · rw [(w.off_add_smul y _ s).1, (w.off_add_smul y _ t).1]
    simp [hAB]
  · rw [(w.off_add_smul y _ s).2, (w.off_add_smul y _ t).2]
    simp only [PiLp.single_apply, if_true]
    rw [mul_right_comm (sideSgn w.sideB), sideSgn_mul_self, one_mul]
    nlinarith
  · rw [← (w.hasDerivAt_shareAt_line y _).deriv]
    have e : (fun t : ℝ => w.shareAt κ (y + t • EuclideanSpace.single (axisIndex w.axisR) 1)) =
        fun _ => w.shareAt κ y := funext fun t => by
      rw [shareAt, (w.off_add_smul y _ t).1, (w.off_add_smul y _ t).2]
      simp [hAR, hBR, shareAt]
    rw [e, deriv_const]
  · rw [← (w.hasDerivAt_shareAt_line y _).deriv]
    have e : (fun t : ℝ => w.shareAt κ (y + t • EuclideanSpace.single (axisIndex w.axisB) 1)) =
        fun _ => w.shareAt κ y := funext fun t => by
      rw [shareAt, (w.off_add_smul y _ t).1]
      simp [hAB, shareAt, hstr, CornerShape.share]
    rw [e, deriv_const]

/-- In a straight window the share changes across the interface. -/
theorem fderiv_shareAt_axisA_ne (hN : 0 < N) (hκ : 0 < κ) (hstr : w.shape = .straight)
    {y : Space} (hlev : w.shareAt κ y = 15 / 16) :
    fderiv ℝ (w.shareAt κ) y (EuclideanSpace.single (axisIndex w.axisA) 1) ≠ 0 := by
  have hline : HasDerivAt
      (fun t : ℝ => w.shareAt κ (y + t • EuclideanSpace.single (axisIndex w.axisA) 1))
      (deriv step (w.offA y / κ) * (sideSgn w.sideA * N / κ)) 0 := by
    have hin : HasDerivAt (fun t : ℝ => (w.offA y + sideSgn w.sideA * N * t) / κ)
        (sideSgn w.sideA * N / κ) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (sideSgn w.sideA * N)).const_add
        (w.offA y)).div_const κ
    have h := (HasDerivAt.comp (0 : ℝ)
      ((contDiff_step.differentiable (by simp)) _).hasDerivAt hin)
    simp only [mul_zero, add_zero] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [shareAt, hstr, CornerShape.share, Function.comp_apply, (w.off_add_smul y _ t).1,
      PiLp.single_apply, if_true, mul_one]
  rw [(w.hasDerivAt_shareAt_line y _).unique hline]
  simp only [shareAt, hstr, CornerShape.share] at hlev
  have h₁ : -1 / 4 < w.offA y / κ := by
    by_contra hn
    rw [step_of_le (not_lt.1 hn)] at hlev
    linarith
  have h₂ : w.offA y / κ < 1 / 4 := by
    by_contra hn
    rw [step_of_ge (not_lt.1 hn)] at hlev
    linarith
  refine mul_ne_zero (deriv_step_pos h₁ h₂).ne' (div_ne_zero (mul_ne_zero ?_ ?_) hκ.ne')
  · cases w.sideA <;> simp [sideSgn]
  · exact Nat.cast_ne_zero.2 hN.ne'

/-- Points of the level that are zeros are apart by a bounded multiple of their difference in the
direction. -/
theorem norm_sub_le_direction (hN : 0 < N) (hg : Differentiable ℝ g) (hm : 0 < m) {G : ℝ}
    (hG₀ : 0 ≤ G) (hG : ∀ x, dist x z ≤ ρ → ‖fderiv ℝ g x‖ ≤ G) (hκ : 0 < κ) {y y' : Space}
    (hy : dist y z ≤ ρ / 4) (hy' : dist y' z ≤ ρ / 4) (hlev : w.shareAt κ y = 15 / 16)
    (hlev' : w.shareAt κ y' = 15 / 16) (hgy : g y = 0) (hgy' : g y' = 0) :
    ‖y' - y‖ ≤ 2 * (1 + G / m) * |⟪y' - y, w.direction⟫_ℝ| := by
  set e : Space := EuclideanSpace.single (axisIndex w.axisR) 1
  set dR := (y' - y) (axisIndex w.axisR)
  have he : ‖e‖ = 1 := by simp [e]
  have hdR : |dR| ≤ ρ / 2 := by
    refine (PiLp.norm_apply_le (p := 2) (y' - y) (axisIndex w.axisR)).trans ?_
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y' y z]
  have hσ : |sideSgn w.rising| = 1 := by cases w.rising <;> simp [sideSgn]
  have hslope := (mul_abs_le_abs_sub hg hσ he (show dist y z + |dR| ≤ ρ by
    linarith [dist_nonneg (x := y) (y := z)]) w.slope).2.2
  have hball : y + dR • e ∈ closedBall z ρ := by
    rw [mem_closedBall]
    have : dist (y + dR • e) y = |dR| := by simp [dist_eq_norm, norm_smul, he]
    linarith [dist_triangle (y + dR • e) y z, dist_nonneg (x := y) (y := z)]
  have hmvt : |g (y + dR • e) - g y'| ≤ G * ‖y + dR • e - y'‖ :=
    (convex_closedBall z ρ).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hg x)
      (fun x hx => hG x hx) (mem_closedBall.2 (by linarith [dist_nonneg (x := y') (y := z)])) hball
  have hAR := axisIndex_ne w.ne_ar
  have hBR := axisIndex_ne w.ne_br
  have hcross : ‖y + dR • e - y'‖ ≤
      |(y' - y) (axisIndex w.axisA)| + |(y' - y) (axisIndex w.axisB)| := by
    refine (norm_le_axes w.ne_ab w.ne_ar w.ne_br _).trans (le_of_eq ?_)
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, dR,
      PiLp.single_apply, if_true, hAR, hBR, if_false, mul_zero, add_zero, mul_one]
    rw [add_sub_cancel, sub_self, abs_zero, add_zero, abs_sub_comm (y (axisIndex w.axisA)),
      abs_sub_comm (y (axisIndex w.axisB))]
  rw [hgy] at hslope
  rw [hgy'] at hmvt
  set X := |(y' - y) (axisIndex w.axisA)| + |(y' - y) (axisIndex w.axisB)|
  have h₁ : |dR| ≤ G / m * X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left hcross hG₀]
  have h₂ := norm_le_axes w.ne_ab w.ne_ar w.ne_br (y' - y)
  have h₃ := mul_le_mul_of_nonneg_left (w.abs_add_abs_le hN hκ hlev hlev')
    (show 0 ≤ 1 + G / m by positivity)
  change ‖y' - y‖ ≤ X + |dR| at h₂
  change (1 + G / m) * X ≤ _ at h₃
  linarith

/-- A tangent turned positively round the two gradients advances in the direction. -/
theorem inner_direction_pos (hN : 0 < N) (hm : 0 < m) (hκ : 0 < κ) {y T : Space}
    (hy : dist y z ≤ ρ) (hlev : w.shareAt κ y = 15 / 16) (hT : T ≠ 0)
    (hgT : fderiv ℝ g y T = 0) (hsT : fderiv ℝ (w.shareAt κ) y T = 0)
    (hturn : ∀ u v, 0 < tripleDet T u v →
      0 < fderiv ℝ (w.shareAt κ) y u * fderiv ℝ g y v -
        fderiv ℝ (w.shareAt κ) y v * fderiv ℝ g y u) :
    0 < ⟪T, w.direction⟫_ℝ := by
  obtain ⟨hA, hB, hR, hstr⟩ := w.fderiv_shareAt hκ y
  set eR : Space := EuclideanSpace.single (axisIndex w.axisR) (sideSgn w.rising)
  have eR' : eR = sideSgn w.rising • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ) := by
    ext i
    simp [eR, PiLp.single_apply]
  have hR' : fderiv ℝ (w.shareAt κ) y eR = 0 := by rw [eR', map_smul, hR, smul_zero]
  have hg' : m ≤ fderiv ℝ g y eR := by
    rw [eR', map_smul, smul_eq_mul]
    exact w.slope y hy
  have key : ∀ v, 0 ≤ fderiv ℝ (w.shareAt κ) y v → 0 ≤ tripleDet T v eR := fun v hv => by
    by_contra hn
    have hneg : tripleDet T (-v) eR = -tripleDet T v eR := by
      rw [tripleDet_eq, tripleDet_eq]
      simp only [PiLp.neg_apply]
      ring
    have := hturn (-v) eR (by rw [hneg]; linarith [not_le.1 hn])
    rw [hR', zero_mul, sub_zero, map_neg, neg_mul] at this
    nlinarith
  have kA := key _ hA
  have kB := key _ hB
  rw [(tripleDet_axes w.ne_ab w.ne_ar w.ne_br T _ _).1] at kA
  rw [(tripleDet_axes w.ne_ab w.ne_ar w.ne_br T _ _).2] at kB
  rw [w.inner_direction]
  set τ := axisTurn w.axisA w.axisB
  set σ := sideSgn w.rising
  set tA := T (axisIndex w.axisA)
  set tB := T (axisIndex w.axisB)
  have hτ : τ ≠ 0 := by simp only [τ, axisTurn]; split_ifs <;> norm_num
  have hσ : σ ≠ 0 := by simp only [σ, sideSgn]; split_ifs <;> norm_num
  have hsA : sideSgn w.sideA ≠ 0 := by cases w.sideA <;> simp [sideSgn]
  have hsB : sideSgn w.sideB ≠ 0 := by cases w.sideB <;> simp [sideSgn]
  refine lt_of_le_of_ne ?_ fun h0 => hT ?_
  · split_ifs
    · nlinarith
    · nlinarith
  have hsplit : T = tA • EuclideanSpace.single (axisIndex w.axisA) (1 : ℝ) +
      tB • EuclideanSpace.single (axisIndex w.axisB) (1 : ℝ) +
      T (axisIndex w.axisR) • EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ) := by
    have hAB := axisIndex_ne w.ne_ab
    have hAR := axisIndex_ne w.ne_ar
    have hBR := axisIndex_ne w.ne_br
    ext i
    have : i = axisIndex w.axisA ∨ i = axisIndex w.axisB ∨ i = axisIndex w.axisR := by
      revert hAB hAR hBR
      generalize axisIndex w.axisA = a
      generalize axisIndex w.axisB = b
      generalize axisIndex w.axisR = r
      omega
    rcases this with rfl | rfl | rfl <;>
      simp [tA, tB, hAB, hAR, hBR, hAB.symm, hAR.symm, hBR.symm]
  have hzero : tA = 0 ∧ tB = 0 := by
    by_cases hs : w.shape = .straight
    · rw [if_pos hs, zero_mul, zero_sub] at h0
      have htB : tB = 0 := by
        have : σ * τ * sideSgn w.sideA * tB = 0 := by linarith
        simpa [hσ, hτ, hsA] using this
      refine ⟨?_, htB⟩
      have := hsT
      rw [hsplit] at this
      simp only [map_add, map_smul, htB, hR, zero_smul, smul_eq_mul, mul_zero,
        add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (w.fderiv_shareAt_axisA_ne hN hκ hs hlev)
    · rw [if_neg hs] at h0
      have e₁ : σ * τ * sideSgn w.sideA * tB = 0 := by nlinarith
      have e₂ : σ * τ * sideSgn w.sideB * tA = 0 := by nlinarith
      exact ⟨by simpa [hσ, hτ, hsB] using e₂, by simpa [hσ, hτ, hsA] using e₁⟩
  have hR0 : T (axisIndex w.axisR) = 0 := by
    have := hgT
    rw [hsplit] at this
    simp only [map_smul, hzero.1, hzero.2, zero_smul, zero_add, smul_eq_mul] at this
    refine (mul_eq_zero.1 this).resolve_right fun e => ?_
    have hs := w.slope y hy
    rw [e, mul_zero] at hs
    linarith
  rw [hsplit, hzero.1, hzero.2, hR0]
  simp

/-- A window has a zero on the level within a bounded multiple of the overlap of its middle. -/
theorem exists_level_near (hN : 0 < N) (hg : Differentiable ℝ g) (hm : 0 < m) (hgz : g z = 0)
    {G : ℝ} (hG₀ : 0 ≤ G) (hG : ∀ x, dist x z ≤ ρ → ‖fderiv ℝ g x‖ ≤ G) (hκ : 0 < κ)
    (hκ₂ : κ * (1 + G / m) ≤ N * ρ) :
    ∃ y, dist y z ≤ κ * (1 + G / m) / N ∧ w.shareAt κ y = 15 / 16 ∧ g y = 0 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hAB := axisIndex_ne w.ne_ab
  set D : Space := EuclideanSpace.single (axisIndex w.axisA) (sideSgn w.sideA) +
    EuclideanSpace.single (axisIndex w.axisB) (sideSgn w.sideB)
  have hD : ∀ t, w.offA (z + t • D) = w.offA z + N * t ∧
      w.offB (z + t • D) = w.offB z + N * t := fun t => by
    rw [(w.off_add_smul z D t).1, (w.off_add_smul z D t).2]
    simp only [D, PiLp.add_apply, PiLp.single_apply, if_true, hAB, hAB.symm, if_false,
      add_zero, zero_add]
    constructor
    · linear_combination N * t * sideSgn_mul_self w.sideA
    · linear_combination N * t * sideSgn_mul_self w.sideB
  set t₀ := κ / (2 * N)
  have ht₀ : 0 < t₀ := by positivity
  have hedge : w.shape.OnEdge (w.offA z) (w.offB z) := by
    simpa only [offA, offB, pointCoord_latticeCoords] using w.onEdge
  have hends : w.shareAt κ (z + (-t₀) • D) = 0 ∧ w.shareAt κ (z + t₀ • D) = 1 := by
    simp only [shareAt, (hD _).1, (hD _).2]
    have e : N * t₀ = κ / 2 := by simp only [t₀]; field_simp
    have lo : ∀ p, p ≤ 0 → step ((p + N * -t₀) / κ) = 0 := fun p hp =>
      step_of_le (by rw [div_le_iff₀ hκ]; linarith)
    have hi : ∀ p, 0 ≤ p → step ((p + N * t₀) / κ) = 1 := fun p hp =>
      step_of_ge (by rw [le_div_iff₀ hκ]; linarith)
    revert hedge
    cases w.shape <;> simp only [CornerShape.share, CornerShape.OnEdge]
    · intro h
      exact ⟨lo _ h.le, hi _ h.ge⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [lo _ h.le, hi _ h.ge, hi _ h']
        simp
      · rw [lo _ h.le, hi _ h.ge, hi _ h']
        simp
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [lo _ h.le, lo _ h', hi _ h.ge]
        simp
      · rw [lo _ h.le, lo _ h', hi _ h.ge]
        simp
  obtain ⟨t, ht, hlev⟩ := intermediate_value_Icc (show -t₀ ≤ t₀ by linarith)
    ((w.contDiff_shareAt (κ := κ)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (show (15 / 16 : ℝ) ∈ Icc (w.shareAt κ (z + (-t₀) • D)) (w.shareAt κ (z + t₀ • D)) by
      rw [hends.1, hends.2]; norm_num)
  set y₁ := z + t • D
  change w.shareAt κ y₁ = 15 / 16 at hlev
  have h₁ : dist y₁ z ≤ κ / N := by
    have hn : ∀ i (b : Bool), ‖(EuclideanSpace.single i (sideSgn b) : Space)‖ = 1 := fun i b => by
      cases b <;> simp [sideSgn]
    have : ‖D‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hn, hn]; norm_num)
    rw [dist_eq_norm, show y₁ - z = t • D by simp [y₁], norm_smul, Real.norm_eq_abs,
      show κ / N = t₀ * 2 by simp only [t₀]; field_simp]
    exact mul_le_mul (abs_le.2 ht) this (norm_nonneg _) ht₀.le
  set e : Space := EuclideanSpace.single (axisIndex w.axisR) 1
  have he : ‖e‖ = 1 := by simp [e]
  set T₀ := G / m * (κ / N)
  have hT₀ : 0 ≤ T₀ := by positivity
  have hsum : κ / N + T₀ = κ * (1 + G / m) / N := by simp only [T₀]; ring
  have hρ : κ * (1 + G / m) / N ≤ ρ := by rw [div_le_iff₀ hN']; linarith
  have hgy₁ : |g y₁| ≤ G * (κ / N) := by
    have := (convex_closedBall z ρ).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hg x)
      (fun x hx => hG x hx) (mem_closedBall_self (by linarith [dist_nonneg (x := y₁) (y := z)]))
      (mem_closedBall.2 (show dist y₁ z ≤ ρ by linarith))
    rw [hgz, sub_zero, ← dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left h₁ hG₀)
  have hσ : |sideSgn w.rising| = 1 := by cases w.rising <;> simp [sideSgn]
  have hup := (mul_abs_le_abs_sub hg hσ he (show dist y₁ z + |T₀| ≤ ρ by
    rw [abs_of_nonneg hT₀]; linarith) w.slope).1 hT₀
  have hdn := (mul_abs_le_abs_sub hg hσ he (show dist y₁ z + |-T₀| ≤ ρ by
    rw [abs_neg, abs_of_nonneg hT₀]; linarith) w.slope).2.1 (by linarith)
  have hmT : m * T₀ = G * (κ / N) := by simp only [T₀]; field_simp
  have hgy : |sideSgn w.rising * g y₁| ≤ G * (κ / N) := by rwa [abs_mul, hσ, one_mul]
  obtain ⟨t', ht', hzero⟩ := intermediate_value_Icc (show -T₀ ≤ T₀ by linarith)
    (continuous_const.mul (hg.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn
    (show (0 : ℝ) ∈ Icc (sideSgn w.rising * g (y₁ + (-T₀) • e))
        (sideSgn w.rising * g (y₁ + T₀ • e)) by
      obtain ⟨l₁, l₂⟩ := abs_le.1 hgy
      rw [neg_neg] at hdn
      exact ⟨by linarith, by linarith⟩)
  refine ⟨y₁ + t' • e, ?_, ?_, ?_⟩
  · have h₂ : dist (y₁ + t' • e) y₁ ≤ T₀ := by
      simpa [dist_eq_norm, norm_smul, he] using abs_le.2 ht'
    linarith [dist_triangle (y₁ + t' • e) y₁ z]
  · rw [shareAt, (w.off_add_smul y₁ e t').1, (w.off_add_smul y₁ e t').2] at *
    simpa [e, PiLp.single_apply, axisIndex_ne w.ne_ar, axisIndex_ne w.ne_br, shareAt]
      using hlev
  · exact (mul_eq_zero.1 hzero).resolve_left fun h0 => by simp [h0] at hσ

end CurveWindow

variable {N : ℕ} {P : Finset Vertex} {g : Space → ℝ}

/-- **The level link has windows near the zeros on the interface.**  For a narrow overlap each
point of a link cut out by the function on the level of the rounded outside, and turned positively
round the two gradients, is near a zero on the interface, the link advances and is steep in the
windows of these zeros, and it comes near every zero. -/
theorem exists_level_windows (h : IsSignedInterface N P g) {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (hwin : ∀ z ∈ interfaceSet N P, g z = 0 → Nonempty (CurveWindow N P g z ρ m)) :
    ∃ C R, 0 < R ∧ 4 * R ≤ ρ ∧ ∀ η, 0 < η → ∃ k₀, 0 < k₀ ∧ ∀ k, 0 < k → k ≤ k₀ →
      ∀ {l : ℕ} (L : Knot.Link 𝓘(ℝ, Space) Space l),
        (⋃ i, range (L i)) = {y | overlapFun k ↑(outerFaces P) (↑P : Set Vertex)ᶜ
          (latticeCoords N y) = 15 / 16 ∧ g y = 0} →
        (∀ i t u v, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, u, v] →
          0 < fderiv ℝ (fun y => overlapFun k ↑(outerFaces P) (↑P : Set Vertex)ᶜ
              (latticeCoords N y)) (L i t) u * fderiv ℝ g (L i t) v -
            fderiv ℝ (fun y => overlapFun k ↑(outerFaces P) (↑P : Set Vertex)ᶜ
              (latticeCoords N y)) (L i t) v * fderiv ℝ g (L i t) u) →
        ∃ (z : Fin l → ℝ → Space) (w : ∀ i s, CurveWindow N P g (z i s) ρ m),
          (∀ i s, z i s ∈ interfaceSet N P ∧ g (z i s) = 0 ∧ dist (L i s) (z i s) ≤ η) ∧
          L.HasWindows (fun i s => (w i s).direction) C R ∧
          ∀ y ∈ interfaceSet N P, g y = 0 → ∃ i t, dist (L i t) y ≤ η := by
  have hN := h.pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hg : Differentiable ℝ g := h.contDiff.differentiable (by simp)
  obtain ⟨G, hG⟩ := ((isCompact_interfaceSet (P := P) hN).cthickening (r := ρ))
    |>.exists_bound_of_continuousOn (h.contDiff.continuous_fderiv (by simp)).continuousOn
  set G₀ := max G 0
  have hGz : ∀ z ∈ interfaceSet N P, ∀ x, dist x z ≤ ρ → ‖fderiv ℝ g x‖ ≤ G₀ :=
    fun z hz x hx => (hG x (mem_cthickening_of_dist_le x z _ _ hz hx)).trans (le_max_left _ _)
  set F := 1 + G₀ / m
  have hF : 1 ≤ F := le_add_of_nonneg_right (div_nonneg (le_max_right _ _) hm.le)
  refine ⟨2 * F, ρ / 8, by linarith, by linarith, fun η hη => ?_⟩
  set η' := min η (ρ / 8)
  have hη' : 0 < η' := lt_min hη (by linarith)
  obtain ⟨δ, hδ, hnear⟩ := exists_zero_mem_interfaceSet_near (P := P) hN h.contDiff.continuous hη'
  refine ⟨min (min 1 (N * δ)) (N * η' / F),
    lt_min (lt_min one_pos (by positivity)) (by positivity), fun k hk hk₀ l L hrange hturn => ?_⟩
  obtain ⟨hk₁₂, hk₃⟩ := le_min_iff.1 hk₀
  obtain ⟨hk₁, hk₂⟩ := le_min_iff.1 hk₁₂
  rw [le_div_iff₀ (by linarith)] at hk₃
  have hηρ : η' ≤ ρ / 8 := min_le_right _ _
  have hkρ : k * F ≤ N * ρ := hk₃.trans (mul_le_mul_of_nonneg_left (by linarith) hN'.le)
  have hkρ' : k ≤ N * ρ := le_trans (le_mul_of_one_le_right hk.le hF) hkρ
  have hon : ∀ i t, overlapFun k ↑(outerFaces P) (↑P : Set Vertex)ᶜ (latticeCoords N (L i t)) =
      15 / 16 ∧ g (L i t) = 0 := fun i t =>
    show L i t ∈ {y | overlapFun k ↑(outerFaces P) (↑P : Set Vertex)ᶜ (latticeCoords N y) =
      15 / 16 ∧ g y = 0} from hrange ▸ mem_iUnion.2 ⟨i, t, rfl⟩
  have hz : ∀ i t, ∃ z ∈ interfaceSet N P, g z = 0 ∧ dist (L i t) z < η' := fun i t => by
    obtain ⟨x, hx, hxd⟩ := exists_mem_interfaceSet_near hN h.twoSided hk hk₁ (hon i t).1
    refine hnear _ (hon i t).2 ⟨x, hx, hxd.trans ?_⟩
    rw [div_le_iff₀ hN']
    linarith
  choose z hzmem hzg hzd using hz
  set w := fun i s => (hwin _ (hzmem i s) (hzg i s)).some
  have hball : ∀ i s j τ, ‖L j τ - L i s‖ ≤ ρ / 8 → dist (L j τ) (z i s) ≤ ρ / 4 :=
    fun i s j τ hj => by
      rw [← dist_eq_norm] at hj
      linarith [dist_triangle (L j τ) (L i s) (z i s), hzd i s]
  have hlev : ∀ i s j τ, ‖L j τ - L i s‖ ≤ ρ / 8 → (w i s).shareAt k (L j τ) = 15 / 16 :=
    fun i s j τ hj => ((w i s).overlapFun_eq_iff hk hk₁ hkρ'
      (by linarith [hball i s j τ hj])).1 (hon j τ).1
  refine ⟨z, w, fun i s => ⟨hzmem i s, hzg i s, (hzd i s).le.trans (min_le_left _ _)⟩,
    ⟨by linarith, by linarith, fun i s => (w i s).norm_direction_le, fun i s j τ hj => ?_,
      fun i s j τ j' τ' hj hj' => ?_⟩, fun y hy hgy => ?_⟩
  · have hd : dist (L j τ) (z i s) < ρ := by linarith [hball i s j τ hj]
    have hev := (w i s).eventually_eq_shareAt hk hk₁ hkρ' hd (hlev i s j τ hj)
    have hLd : HasDerivAt (L j) (deriv (L j) τ) τ :=
      ((L.contDiff j).differentiable (by simp) τ).hasDerivAt
    have hconst : ∀ {f : Space → ℝ} {c : ℝ}, DifferentiableAt ℝ f (L j τ) →
        (∀ t, f (L j t) = c) → fderiv ℝ f (L j τ) (deriv (L j) τ) = 0 := fun {f c} hf he => by
      have hd' := hf.hasFDerivAt.comp_hasDerivAt τ hLd
      rw [show f ∘ L j = fun _ => c from funext he] at hd'
      exact hd'.unique (hasDerivAt_const τ c)
    refine (w i s).inner_direction_pos hN hm hk hd.le (hlev i s j τ hj) ?_
      (hconst (hg _) fun t => (hon j t).2) ?_ ?_
    · intro h0
      refine L.mfderiv_ne_zero j τ ?_
      rw [mfderiv_eq_fderiv]
      refine ContinuousLinearMap.ext_ring ?_
      rw [fderiv_apply_one_eq_deriv, h0]
      rfl
    · rw [← hev.fderiv_eq]
      exact hconst ((((w i s).contDiff_shareAt.differentiable (by simp)) _).congr_of_eventuallyEq
        hev) fun t => (hon j t).1
    · intro u v huv
      have := hturn j τ u v huv
      rwa [hev.fderiv_eq] at this
  · have := (w i s).norm_sub_le_direction hN hg hm (le_max_right G 0)
      (hGz _ (hzmem i s)) hk (hball i s j' τ' hj') (hball i s j τ hj) (hlev i s j' τ' hj')
      (hlev i s j τ hj) (hon j' τ').2 (hon j τ).2
    exact this
  · obtain ⟨w⟩ := hwin y hy hgy
    obtain ⟨x, hx, hxlev, hxg⟩ := w.exists_level_near hN hg hm hgy (le_max_right G 0)
      (hGz y hy) hk hkρ
    have hkη : k * F / N ≤ η' := by rw [div_le_iff₀ hN']; linarith
    have : x ∈ ⋃ i, range (L i) := by
      rw [hrange]
      exact ⟨(w.overlapFun_eq_iff hk hk₁ hkρ' (by linarith)).2 hxlev, hxg⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 this
    exact ⟨i, t, hx.trans (hkη.trans (min_le_left _ _))⟩

end FloerLinks.Lattice

end

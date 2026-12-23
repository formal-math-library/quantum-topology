/-
The side of the second curve in the sweep from one window to the next.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductSameWindow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSweep

/-!
# The falling side of the sweep

In the parameters of the sweep from the window `v` the first curve is the axis and the second one
is the translate `c` less the descents in the two windows, whose total is `m` turns between them.
It falls, crosses the axis only at the height of the first corner of the next window and is within
the translate from there to the middle of the sweep.

## Main definitions

* `KnotFloer.SurgeryFormula.nextLevel`: the side.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_nextLevel_spec`: the crossing and the range.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.nextLevel_window`: the side in the strands of a window.
* `KnotFloer.SurgeryFormula.mem_slotShifts`: differences of strands are those of slots.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The height in the window of the start of the sweep. -/
def sweepHeight (δ₀ x₁ τ : ℝ) : ℝ :=
  -(sweepLine δ₀ x₁ τ - x₁) / δ₀

/-- The side of the second curve. -/
def nextLevel (δ₀ x₁ : ℝ) (m a : ℕ) (c τ : ℝ) : ℝ :=
  c + m * (2 * π) - twistDescent m a (sweepHeight δ₀ x₁ τ) -
    twistDescent m a (sweepHeight δ₀ x₁ τ + 2 * π / δ₀)

/-- The shifts between slots, up to periods. -/
def slotShifts (q : ℕ) (ε : ℝ) : Set ℝ :=
  range fun i : ℤ × ℤ × ℤ => slotLevel q ε i.1 - slotLevel q ε i.2.1 + i.2.2 * (2 * π)

/-- There are countably many shifts. -/
theorem countable_slotShifts (q : ℕ) (ε : ℝ) : (slotShifts q ε).Countable :=
  countable_range _

/-- **A difference of two strands is one of slots**, if it is small inside the turn zone. -/
theorem mem_slotShifts {q : ℕ} {n : ℤ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    {u θ : ℝ} {i j l : ℤ} (he : u = turnLevel q n ε j θ - turnLevel q n ε i θ + l * (2 * π))
    (hzone : 5 / 8 < θ → θ < 3 / 4 → ∃ k : ℤ, |u - k * (2 * π)| < ε) :
    u ∈ slotShifts q ε := by
  rcases le_or_gt θ (5 / 8) with h | h
  · exact ⟨(j, i, l), by rw [he, turnLevel_of_le h, turnLevel_of_le h]⟩
  rcases le_or_gt (3 / 4) θ with h' | h'
  · exact ⟨(j - n, i - n, l), by rw [he, turnLevel_of_ge h', turnLevel_of_ge h']⟩
  obtain ⟨k, hk⟩ := hzone h h'
  refine ⟨(0, 0, k), ?_⟩
  by_contra hne
  refine turnLevel_add_ne (n := n) hq hε hεq (fun h0 => hne ?_) hk (j + (l - k) * q) i θ ?_
  · simp only
    linarith
  · rw [turnLevel_add_mul hq, he]
    push_cast
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- The descent is between `0` and `m` turns. -/
theorem twistDescent_mem (ha : a < m) (θ : ℝ) : twistDescent m a θ ∈ Icc 0 ((m : ℝ) * (2 * π)) :=
  ⟨(twistDescent_of_le (min_le_right θ _)).symm.trans_le
      (monotone_twistDescent ha (min_le_left θ (-(1 / 2)))),
    (monotone_twistDescent ha (le_max_left θ (1 / 2))).trans_eq
      (twistDescent_of_ge (le_max_right θ _))⟩

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (x₁ : ℝ)

include D

/-- The two windows are far apart. -/
theorem six_le_period : 6 ≤ 2 * π / δ₀ :=
  (le_div_iff₀ D.first.frame.pos).2 (by nlinarith [D.first.frame.le_one, Real.pi_gt_three])

/-- In the first half of the sweep the second descent is over. -/
theorem nextLevel_of_le {τ : ℝ} (h : -(1 / 2) ≤ τ) :
    nextLevel δ₀ x₁ m a c τ = c - twistDescent m a (sweepHeight δ₀ x₁ τ) := by
  have hδ := D.first.frame.pos
  have h6 := D.six_le_period
  have hl : sweepLine δ₀ x₁ τ = x₁ - δ₀ * sweepSquash τ := by
    rw [sweepLine, (sweepPush_spec D.first.frame.le_one).2.2.2.1 τ h, add_zero]
  have hθ : sweepHeight δ₀ x₁ τ = sweepSquash τ := by
    rw [sweepHeight, hl]
    field_simp
    ring
  rw [nextLevel, twistDescent_of_ge (θ := sweepHeight δ₀ x₁ τ + 2 * π / δ₀)]
  · ring
  · rw [hθ]
    linarith [(sweepSquash_spec.2.2.1 τ).1]

/-- The heights increase along the sweep. -/
theorem strictMono_sweepHeight : StrictMono (sweepHeight δ₀ x₁) := fun x y h => by
  have hδ := D.first.frame.pos
  have := (sweepLine_spec (x₁ := x₁) hδ D.first.frame.le_one).2.1 h
  exact div_lt_div_of_pos_right (by linarith) hδ

/-- The side is smooth and falls. -/
theorem nextLevel_contDiff_antitone :
    ContDiff ℝ 1 (nextLevel δ₀ x₁ m a c) ∧ Antitone (nextLevel δ₀ x₁ m a c) := by
  have hl := (sweepLine_spec (x₁ := x₁) D.first.frame.pos D.first.frame.le_one).1
  have hh : ContDiff ℝ ∞ (sweepHeight δ₀ x₁) := (hl.sub contDiff_const).neg.div_const δ₀
  have hW := contDiff_twistDescent (m := m) (a := a)
  refine ⟨(((contDiff_const.sub (hW.comp hh)).sub
    (hW.comp (hh.add contDiff_const)))).of_le (by exact_mod_cast le_top), fun x y h => ?_⟩
  have h1 := (D.strictMono_sweepHeight x₁).monotone h
  simp only [nextLevel]
  linarith [monotone_twistDescent D.turns_lt h1,
    monotone_twistDescent D.turns_lt (add_le_add_left h1 (2 * π / δ₀))]

/-- **The crossing with the axis and the range before the middle.** -/
theorem exists_nextLevel_spec [RiemannSurface S] :
    ∃ τc ∈ Ioo (-1 : ℝ) 0,
      sweepLine δ₀ x₁ τc = x₁ + 2 * π - δ₀ * cornerHeight m a c ∧
      (∀ τ, nextLevel δ₀ x₁ m a c τ = 0 ↔ τ = τc) ∧
      deriv (nextLevel δ₀ x₁ m a c) τc < 0 ∧
      ∀ τ ∈ Icc τc 0, nextLevel δ₀ x₁ m a c τ ≤ 0 ∧
        (τ < -(1 / 2) → c ≤ nextLevel δ₀ x₁ m a c τ) := by
  have hδ := D.first.frame.pos
  have hδ1 := D.first.frame.le_one
  have hπ := Real.pi_gt_three
  have h6 := D.six_le_period
  have ha := D.turns_lt
  obtain ⟨hlc, hlanti, hld, hl0, hl1, -, -⟩ := sweepLine_spec (x₁ := x₁) hδ hδ1
  obtain ⟨hh, hW⟩ : cornerHeight m a c ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ _ := D.cornerHeight_spec
  set h₀ := cornerHeight m a c
  obtain ⟨τc, hτc, hline⟩ := intermediate_value_Ioo' (show (-1 : ℝ) ≤ 0 by norm_num)
    hlc.continuous.continuousOn (show x₁ + 2 * π - δ₀ * h₀ ∈ Ioo _ _ from
      ⟨by rw [hl0]; nlinarith [hh.2], lt_of_lt_of_le (by nlinarith [hh.1]) hl1⟩)
  have hθc : sweepHeight δ₀ x₁ τc + 2 * π / δ₀ = h₀ := by
    rw [sweepHeight, hline]
    field_simp
    ring
  have hlow : twistDescent m a (sweepHeight δ₀ x₁ τc) = 0 :=
    twistDescent_of_le (by linarith [hh.2])
  have hzero : nextLevel δ₀ x₁ m a c τc = 0 := by
    rw [nextLevel, hlow, hθc, hW]
    ring
  obtain ⟨hC1, hanti⟩ := D.nextLevel_contDiff_antitone x₁
  refine ⟨τc, hτc, hline, fun τ => ⟨fun h => ?_, fun h => h ▸ hzero⟩, ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine (D.strictMono_sweepHeight x₁).injective (add_right_cancel (b := 2 * π / δ₀) ?_)
    rw [hθc]
    rw [nextLevel] at h
    have hv := twistDescent_mem ha (sweepHeight δ₀ x₁ τ)
    rcases le_total (1 / 2) (sweepHeight δ₀ x₁ τ + 2 * π / δ₀) with h' | h'
    · rw [twistDescent_of_ge h'] at h
      linarith [hv.1, D.neg]
    · rw [twistDescent_of_le (θ := sweepHeight δ₀ x₁ τ) (by linarith)] at h
      refine ((D.cornerLevel_spec 0).2.2.1 _).1 ?_
      simp only [descentLevel, slotLevel_add_mul D.first.strands.pos, Int.cast_natCast]
      linarith
  · obtain ⟨d, hd, hdl⟩ := hld τc
    have hdh : HasDerivAt (sweepHeight δ₀ x₁) (-d / δ₀) τc := (hdl.sub_const x₁).neg.div_const δ₀
    have hdW : ∀ θ, HasDerivAt (twistDescent m a) (deriv (twistDescent m a) θ) θ := fun θ =>
      (contDiff_twistDescent.differentiable (by simp) θ).hasDerivAt
    have hd1 : HasDerivAt (fun τ => twistDescent m a (sweepHeight δ₀ x₁ τ))
        (deriv (twistDescent m a) (sweepHeight δ₀ x₁ τc) * (-d / δ₀)) τc :=
      (hdW _).comp τc hdh
    have hd2 : HasDerivAt (fun τ => twistDescent m a (sweepHeight δ₀ x₁ τ + 2 * π / δ₀))
        (deriv (twistDescent m a) h₀ * (-d / δ₀)) τc := by
      have := hdW h₀
      rw [← hθc] at this ⊢
      exact this.comp τc (hdh.add_const _)
    have hC : HasDerivAt (nextLevel δ₀ x₁ m a c) _ τc := (hd1.const_sub _).sub hd2
    rw [hC.deriv]
    have h1 : 0 < -d / δ₀ := div_pos (neg_pos.2 hd) hδ
    have h2 := deriv_twistDescent_pos ha (Or.inr hh : h₀ ∈ _ ∪ _)
    have h3 := mul_nonneg (monotone_twistDescent (m := m) ha).deriv_nonneg h1.le
      (a := deriv (twistDescent m a) (sweepHeight δ₀ x₁ τc))
    nlinarith [mul_pos h2 h1]
  · exact hzero ▸ hanti hτ.1
  · intro hlt
    have h5 : sweepHeight δ₀ x₁ τ ≤ -(1 / 2) := by
      have h' := (D.strictMono_sweepHeight x₁).monotone hlt.le
      have hl : sweepHeight δ₀ x₁ (-(1 / 2)) = sweepSquash (-(1 / 2)) := by
        rw [sweepHeight, sweepLine, (sweepPush_spec hδ1).2.2.2.1 _ le_rfl]
        field_simp
        ring
      linarith [sweepSquash_spec.2.2.2.2 (-(1 / 2)) le_rfl]
    rw [nextLevel, twistDescent_of_le h5]
    linarith [(twistDescent_mem ha (sweepHeight δ₀ x₁ τ + 2 * π / δ₀)).2]

/-- **The side in the strands of the window of the angle of the sweep.** -/
theorem nextLevel_window (v : ℤ) {τ : ℝ} (hτ : τ ≤ 0) :
    ∃ (i z : ℤ) (θ : ℝ),
      windowIndex a₀ (sweepLine δ₀ (a₀ + v * (2 * π)) τ) = i ∧
      -(sweepLine δ₀ (a₀ + v * (2 * π)) τ - a₀ - i * (2 * π)) / δ₀ = θ ∧
      nextLevel δ₀ (a₀ + v * (2 * π)) m a c τ = c - twistDescent m a θ + z * (2 * π) ∧
      (5 / 8 < θ → nextLevel δ₀ (a₀ + v * (2 * π)) m a c τ = c) := by
  have hδ := D.first.frame.pos
  have hδ1 := D.first.frame.le_one
  have h6 := D.six_le_period
  set x₁ := a₀ + v * (2 * π) with hx₁
  set X := sweepLine δ₀ x₁ τ with hX
  obtain ⟨-, hanti, -, hl0, -, hran, -⟩ := sweepLine_spec (x₁ := x₁) hδ hδ1
  have hX0 : x₁ ≤ X := hl0.symm.trans_le (hanti.antitone hτ)
  have hX1 := (hran τ).2
  rw [← hX] at hX1
  rcases lt_or_ge (X - x₁) π with h | h
  · refine ⟨v, 0, sweepHeight δ₀ x₁ τ, windowIndex_eq_iff.2 ⟨?_, ?_⟩, ?_, ?_, fun h58 => ?_⟩
    · linarith [Real.pi_pos]
    · linarith
    · rw [sweepHeight, ← hX, hx₁]
      ring
    · rw [nextLevel, twistDescent_of_ge (θ := sweepHeight δ₀ x₁ τ + 2 * π / δ₀)]
      · push_cast
        ring
      · have : -(π / δ₀) ≤ sweepHeight δ₀ x₁ τ := by
          rw [sweepHeight, ← hX, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) hδ.le
        rw [mul_div_assoc] at h6 ⊢
        linarith
    · have : sweepHeight δ₀ x₁ τ ≤ 0 := by
        rw [sweepHeight, ← hX]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      linarith
  · have hv : sweepHeight δ₀ x₁ τ ≤ -(1 / 2) := by
      rw [sweepHeight, ← hX, div_le_iff₀ hδ]
      nlinarith [Real.pi_gt_three]
    have hθ : -(X - a₀ - ((v + 1 : ℤ) : ℝ) * (2 * π)) / δ₀ =
        sweepHeight δ₀ x₁ τ + 2 * π / δ₀ := by
      rw [sweepHeight, ← hX, hx₁, ← add_div]
      push_cast
      ring
    refine ⟨v + 1, m, sweepHeight δ₀ x₁ τ + 2 * π / δ₀, windowIndex_eq_iff.2 ⟨?_, ?_⟩, hθ, ?_,
      fun h58 => ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith [mul_pos hδ (by norm_num : (0 : ℝ) < 3 / 16), Real.pi_pos]
    · rw [nextLevel, twistDescent_of_le hv]
      push_cast
      ring
    · rw [nextLevel, twistDescent_of_le hv, twistDescent_of_ge (by linarith)]
      ring

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

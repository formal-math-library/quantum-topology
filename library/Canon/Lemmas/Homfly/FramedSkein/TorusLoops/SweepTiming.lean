/-
A change of angle from the crossings of straight strands to the crossings of a closed braid.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Extend

/-!
# Timing

A change of the angle by a periodic amount which is zero near the beginning of a turn and takes
the angle `(2c - 1) π / d` to `2π c / (d + 1)`, keeping the sides of these angles.

## Main results

* `Homfly.TorusLoop.exists_timing`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Set
open scoped ContDiff Topology

/-- A mix of two numbers has the sign they share. -/
theorem mix_trichotomy {μ a b : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    (a < 0 → b < 0 → (1 - μ) * a + μ * b < 0) ∧ (0 < a → 0 < b → 0 < (1 - μ) * a + μ * b) := by
  constructor <;> intro ha hb <;> rcases h0.eq_or_lt with rfl | h
  · simpa using ha
  · nlinarith
  · simpa using ha
  · nlinarith

/-- **The timing**: a periodic amount `g`, zero near `0`, so that over the rest of the turn
`θ + g θ` stays away from `0` and lies on the side of `2π c / (d + 1)` on which `θ` lies of
`(2c - 1) π / d`. -/
theorem exists_timing (d : ℕ) [NeZero d] :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Periodic g (2 * Real.pi) ∧
      (∀ θ, |θ| ≤ Real.pi / (8 * d) → g θ = 0) ∧
      ∀ θ ∈ Icc (Real.pi / (8 * d)) (2 * Real.pi - Real.pi / (8 * d)),
        θ + g θ ∈ Icc (Real.pi / (32 * d)) (2 * Real.pi - Real.pi / (32 * d)) ∧
        ∀ c : ℕ, 1 ≤ c → c ≤ d →
          (θ < (2 * c - 1) * Real.pi / d → θ + g θ < 2 * Real.pi * c / (d + 1)) ∧
          (θ = (2 * c - 1) * Real.pi / d → θ + g θ = 2 * Real.pi * c / (d + 1)) ∧
          ((2 * c - 1) * Real.pi / d < θ → 2 * Real.pi * c / (d + 1) < θ + g θ) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hd0 : (0 : ℝ) < d := by linarith
  have hπ := Real.pi_pos
  have hk : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  set A := Real.pi / (8 * d) with hA
  set B := Real.pi / (2 * d) with hB
  have hA0 : 0 < A := by positivity
  have hA8 : A ≤ Real.pi / 8 := div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith)
  have hAB : A < B := by
    rw [hA, hB]
    exact div_lt_div_of_pos_left hπ (by positivity) (by linarith)
  have hB2 : B ≤ Real.pi / 2 := div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith)
  have hcos : Real.cos B < Real.cos A :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hA0.le (by linarith) hAB
  set μ : ℝ → ℝ := fun θ =>
    Real.smoothTransition ((Real.cos A - Real.cos θ) / (Real.cos A - Real.cos B)) with hμ
  have hμ0 : ∀ θ, Real.cos A ≤ Real.cos θ → μ θ = 0 := fun θ h =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hμnear : ∀ θ, |θ| ≤ A → μ θ = 0 := fun θ h => hμ0 θ (by
    rw [← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h)
  have hμ1 : ∀ θ ∈ Icc B (2 * Real.pi - B), μ θ = 1 := by
    intro θ hθ
    refine Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 ?_)
    have hle : Real.cos θ ≤ Real.cos B := by
      rcases le_total θ Real.pi with h | h
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h hθ.1
      · rw [← Real.cos_two_pi_sub θ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [hθ.2])
    linarith
  have hμsm : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub Real.contDiff_cos).div_const _)
  have hμper : ∀ θ, μ (θ + 2 * Real.pi) = μ θ := fun θ => by simp [hμ, Real.cos_add_two_pi]
  set g : ℝ → ℝ := extend (1 : Equiv.Perm (Fin 1)) 0 0
    (fun _ θ => μ θ * ((Real.pi - θ) / (d + 1))) 0 with hg
  have hgper : Function.Periodic g (2 * Real.pi) := fun θ => by
    rw [hg, extend_zero_add_two_pi, Equiv.Perm.one_apply]
  have hgsm : ContDiff ℝ ∞ g := by
    refine contDiff_extend (fun _ => hμsm.mul ((contDiff_const.sub contDiff_id).div_const _))
      (fun _ => ?_) 0
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hA0] with θ hθ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    simp [hμper, hμnear θ hθ.le]
  have hgeq : ∀ θ ∈ Ico 0 (2 * Real.pi), g θ = μ θ * ((Real.pi - θ) / (d + 1)) := fun θ hθ =>
    extend_eq _ _ _ _ (by simpa using hθ) _
  refine ⟨g, hgsm, hgper, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · have hθ' := abs_le.1 hθ
    rcases le_or_gt 0 θ with h | h
    · rw [hgeq θ ⟨h, by linarith⟩, hμnear θ hθ, zero_mul]
    · rw [← hgper θ, hgeq _ ⟨by linarith, by linarith⟩, hμper, hμnear θ hθ, zero_mul]
  have hθI : θ ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hτ : θ + g θ = (1 - μ θ) * θ + μ θ * ((d * θ + Real.pi) / (d + 1)) := by
    rw [hgeq θ hθI]
    field_simp
    ring
  have hμmem : μ θ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  constructor
  · rw [hτ]
    refine convex_Icc _ _ ?_ ?_ (sub_nonneg.2 hμmem.2) hμmem.1 (sub_add_cancel 1 _)
    · have : Real.pi / (32 * d) ≤ A :=
        div_le_div_of_nonneg_left hπ.le (by positivity) (by linarith)
      exact ⟨this.trans hθ.1, hθ.2.trans (by linarith)⟩
    · have h32 : Real.pi / (32 * d) ≤ Real.pi / (d + 1) :=
        div_le_div_of_nonneg_left hπ.le hk (by linarith)
      constructor
      · refine h32.trans ?_
        gcongr
        nlinarith [hθI.1]
      · have : (d * θ + Real.pi) / (d + 1) ≤ 2 * Real.pi - Real.pi / (d + 1) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hk]
          nlinarith [hθI.2]
        linarith
  intro c hc hcd
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcR' : (c : ℝ) ≤ d := by exact_mod_cast hcd
  set θc := (2 * (c : ℝ) - 1) * Real.pi / d with hθc
  set τc := 2 * Real.pi * c / (d + 1) with hτc
  have hlin : (d * θ + Real.pi) / (d + 1) - τc = d / (d + 1) * (θ - θc) := by
    rw [hθc, hτc]; field_simp; ring
  have e : θ + g θ - τc = (1 - μ θ) * (θ - τc) + μ θ * ((d : ℝ) / (d + 1) * (θ - θc)) := by
    rw [hτ, ← hlin]; ring
  have hfac : (0 : ℝ) < d / (d + 1) := div_pos hd0 hk
  -- where the cut-off is not one both differences have one sign
  have hside : μ θ = 1 ∨ (θ < θc ∧ θ < τc) ∨ (θc < θ ∧ τc < θ) := by
    rcases lt_or_ge θ B with h | h
    · refine Or.inr (Or.inl ⟨h.trans_le ?_, h.trans_le ?_⟩)
      · rw [hθc, hB, div_le_div_iff₀ (by positivity) hd0]
        nlinarith [mul_pos hπ hd0]
      · rw [hτc, hB, div_le_div_iff₀ (by positivity) hk]
        nlinarith [mul_pos hπ hd0, mul_le_mul_of_nonneg_left hcR (mul_pos hπ hd0).le]
    rcases le_or_gt θ (2 * Real.pi - B) with h' | h'
    · exact Or.inl (hμ1 θ ⟨h, h'⟩)
    refine Or.inr (Or.inr ⟨lt_of_le_of_lt ?_ h', lt_of_le_of_lt ?_ h'⟩)
    · rw [hθc, hB, le_sub_iff_add_le,
        show (2 * (c : ℝ) - 1) * Real.pi / d + Real.pi / (2 * d) =
          (4 * c - 1) * Real.pi / (2 * d) by field_simp; ring, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [hτc, hB, le_sub_iff_add_le, div_add_div _ _ hk.ne' (by positivity),
        div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hπ hd0, mul_le_mul_of_nonneg_left hcR' (mul_pos hπ hd0).le]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hside with h' | ⟨-, h'⟩ | ⟨h', -⟩
    · rw [h', sub_self, zero_mul, zero_add, one_mul] at e
      nlinarith [mul_neg_of_pos_of_neg hfac (sub_neg.2 h)]
    · have := (mix_trichotomy hμmem.1 hμmem.2).1 (sub_neg.2 h')
        (mul_neg_of_pos_of_neg hfac (sub_neg.2 h))
      linarith
    · linarith
  · rcases hside with h' | ⟨h', -⟩ | ⟨h', -⟩
    · rw [h', sub_self, zero_mul, zero_add, one_mul, sub_eq_zero.2 h, mul_zero] at e
      linarith
    · linarith
    · linarith
  · rcases hside with h' | ⟨h', -⟩ | ⟨-, h'⟩
    · rw [h', sub_self, zero_mul, zero_add, one_mul] at e
      nlinarith [mul_pos hfac (sub_pos.2 h)]
    · linarith
    · have := (mix_trichotomy hμmem.1 hμmem.2).2 (sub_pos.2 h') (mul_pos hfac (sub_pos.2 h))
      linarith

end Homfly.TorusLoop

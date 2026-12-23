/-
The crossings of the lower circles with a slid circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.TurnLift

/-!
# The copies of the crossings

In the ring around a circle, a lower circle runs along a ray near the negative axis. It crosses the
circle and then the slid circle. The angles at the two crossings are compared.

## Main results

* `cos_lt_of_mem_Ioo`: the directions near the negative axis.
* `IsTurnLift.exists_copy`: the angles at the two crossings.
-/

open Set Filter Kuperberg
open scoped Topology Real

namespace FurtherProofs.KuperbergFramed

/-- The directions near the negative axis. -/
theorem mem_Ioo_of_abs_sin_lt {u : ℝ} (hu : u ∈ Ioo 0 (2 * π)) (h : |Real.sin u| < -Real.cos u) :
    u ∈ Ioo (3 * π / 4) (5 * π / 4) := by
  have hπ := Real.pi_pos
  have h0 := abs_nonneg (Real.sin u)
  have key : ∀ x ∈ Icc 0 (3 * π / 4), -Real.cos x ≤ |Real.sin x| := fun x hx => by
    rcases le_total x (π / 2) with h1 | h1
    · have := Real.cos_nonneg_of_mem_Icc (x := x) ⟨by linarith [hx.1], h1⟩
      linarith [abs_nonneg (Real.sin x)]
    · have h2 := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
      have h3 : 0 ≤ Real.sin (x + π / 4) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2])
      rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, ← add_mul] at h3
      have h4 := nonneg_of_mul_nonneg_left h3 (by positivity)
      rw [abs_of_nonneg h2]
      linarith
  refine ⟨lt_of_not_ge fun h1 => (key u ⟨hu.1.le, h1⟩).not_gt h, lt_of_not_ge fun h1 => ?_⟩
  have h2 := key (2 * π - u) ⟨by linarith [hu.2], by linarith⟩
  rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, abs_neg] at h2
  exact h2.not_gt h

/-- The cosine and the sine in these directions. -/
theorem cos_lt_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (3 * π / 4) (5 * π / 4)) :
    Real.cos u < -1 / 2 ∧ |Real.sin u| < -Real.cos u := by
  have hπ := Real.pi_pos
  obtain ⟨x, rfl⟩ : ∃ x, u = x + π := ⟨u - π, by ring⟩
  have hx : |x| < π / 4 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h1 : Real.cos (π / 4) < Real.cos |x| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith) hx
  have h2 : Real.sin |x| < Real.sin (π / 4) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg x]) (by linarith) hx
  have h3 : |Real.sin x| = Real.sin |x| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  rw [Real.cos_abs, Real.cos_pi_div_four] at h1
  rw [← h3, Real.sin_pi_div_four] at h2
  rw [Real.cos_add_pi, Real.sin_add_pi, abs_neg, neg_neg]
  have h4 : 1 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨by linarith, h2.trans h1⟩

/-- The tangent grows in these directions. -/
theorem strictMonoOn_tan : StrictMonoOn Real.tan (Ioo (3 * π / 4) (5 * π / 4)) :=
  fun u hu u' hu' h => by
    have hπ := Real.pi_pos
    rw [← Real.tan_sub_pi u, ← Real.tan_sub_pi u']
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hu.1]) (by linarith [hu'.2])
      (by linarith)

/-- **The angles at the two crossings of a ray**, which crosses a circle and then the slid circle.
The ray runs outwards if `ε = 1`, and inwards if `ε = -1`. -/
theorem IsTurnLift.exists_copy {E : Type*} [TopologicalSpace E] {X Y : E → ℂ} {Λ : E → ℝ → ℝ}
    {D : Set E} (hΛ : IsTurnLift X Y Λ D) {z z' : E} (hz : z ∈ D) (hz' : z' ∈ D) {ε η : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hη : |η| < 1 / 4) (L K : ℤ) : ∃ N : ℤ,
      2 * (Λ z (-ε / 4) + L - Λ z 0) ∈ Ioo (N : ℝ) (N + 1) ∧
      2 * (Λ z' (-ε / 4) + L - (Λ z' (η - 1) + K)) ∈
        Ioo (N + 2 * (1 - K : ℤ) : ℝ) (N + 2 * (1 - K : ℤ) + 1) ∧
      (Odd N → ε = 1) ∧ (Even N → ε = -1) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hη
  have h3 := hΛ.add_half z' hz' (η - 1)
  have h4 := hΛ.add_half z' hz' (η - 1 + 1 / 2)
  rw [show η - 1 + 1 / 2 + 1 / 2 = η by ring] at h4
  have h5 := hΛ.add_half z' hz' (η - 1 / 2)
  rw [show η - 1 / 2 + 1 / 2 = η by ring] at h5
  have h6 := hΛ.add_half z' hz' η
  have h7 := hΛ.add_half z hz (-1 / 2)
  rw [show (-1 / 2 + 1 / 2 : ℝ) = 0 by ring] at h7
  have h8 := hΛ.add_half z hz 0
  rcases hε with rfl | rfl
  · have e1 := hΛ.strictMono z hz (show (-1 / 2 : ℝ) < -1 / 4 by norm_num)
    have e2 := hΛ.strictMono z hz (show (-1 / 4 : ℝ) < 0 by norm_num)
    have e3 := hΛ.strictMono z' hz' (show η - 1 / 2 < -1 / 4 by linarith)
    have e4 := hΛ.strictMono z' hz' (show -1 / 4 < η by linarith)
    refine ⟨2 * L - 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun _ => rfl, fun h => ?_⟩ <;> push_cast
    iterate 4 linarith
    exact absurd h (by simp [parity_simps])
  · rw [show -(-1 : ℝ) / 4 = 1 / 4 by norm_num]
    have e1 := hΛ.strictMono z hz (show (0 : ℝ) < 1 / 4 by norm_num)
    have e2 := hΛ.strictMono z hz (show (1 / 4 : ℝ) < 0 + 1 / 2 by norm_num)
    have e3 := hΛ.strictMono z' hz' (show η < 1 / 4 by linarith)
    have e4 := hΛ.strictMono z' hz' (show 1 / 4 < η + 1 / 2 by linarith)
    refine ⟨2 * L, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => ?_, fun _ => rfl⟩ <;> push_cast
    iterate 4 linarith
    exact absurd h (by simp)

end FurtherProofs.KuperbergFramed

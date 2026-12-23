/-
An annulus in the piece of the flip manifold with the suture at both ends.
-/
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Piece

/-!
# An annulus in the piece of the flip manifold

The part `s = π / 2` of the flip manifold is a torus, which lies in the piece and meets its edge in
the suture only.  It does not separate the piece.

## Main results

* `FurtherProofs.DiscClosure.Hole.isConnected_diff`: the torus does not separate the piece.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure.Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] {h : Hole g A}

/-- The points of the lower half of the circle are not its highest point. -/
theorem ne_of_im_neg {z : Circle} (hz : (z : ℂ).im < 0) : z ≠ Circle.exp (Real.pi / 2) := by
  rintro rfl
  rw [im_circleExp, Real.sin_pi_div_two] at hz
  linarith

/-- The inside of the piece without the torus lies over a part as in `IsFull`. -/
theorem isFull_diff : IsFull {y | 0 < cut y ∧ y.1 ≠ Circle.exp (Real.pi / 2)} where
  mem_of_re_le y hy w hw := by
    refine ⟨hy.1.trans_le ?_, hy.2⟩
    simp only [cut, bowl]
    linarith
  isPreconnected := by
    rw [show {w : Circle | _} = Circle.exp '' Ioo (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) from ?_]
    · exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn
    ext w
    constructor
    · rintro ⟨-, hw⟩
      have h1 := toIcoMod_mem_Ico Real.two_pi_pos (Real.pi / 2) (w : ℂ).arg
      have h2 : Circle.exp (toIcoMod Real.two_pi_pos (Real.pi / 2) (w : ℂ).arg) = w :=
        (Circle.periodic_exp.sub_zsmul_eq _).trans (Circle.exp_arg w)
      exact ⟨_, ⟨h1.1.lt_of_ne fun h3 => hw (h2.symm.trans (congrArg Circle.exp h3.symm)), h1.2⟩,
        h2⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, fun h1 => ?_⟩
      · have h1 := Real.cos_le_one s
        have h2 := Real.sin_le_one s
        simp only [cut, bowl, re_circleExp, im_circleExp, Real.cos_pi]
        linarith
      · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
        have h2 : (0 : ℝ) < k := by nlinarith [hs.1, Real.pi_pos]
        have h3 : (k : ℝ) < 1 := by nlinarith [hs.2, Real.pi_pos]
        have h4 : 0 < k := by exact_mod_cast h2
        have h5 : k < 1 := by exact_mod_cast h3
        omega
  oval_mem u hu := by
    have h1 : √(1 + u) / 2 * (Circle.exp Real.pi : ℂ).re = -(√(1 + u) / 2) := by
      rw [re_circleExp, Real.cos_pi, mul_neg_one]
    have h2 : 0 < √(1 + u) := Real.sqrt_pos.2 (by linarith [hu.1])
    have h3 := Real.sq_sqrt (show 0 ≤ 1 + u by linarith [hu.1])
    have h4 : ((oval (u, Circle.exp Real.pi)).1 : ℂ).im < 0 := by
      rw [oval, h1, im_halfPoint ⟨by nlinarith [hu.2], by linarith⟩]
      exact mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.2 (by nlinarith [hu.2]))
    refine ⟨?_, ne_of_im_neg h4⟩
    rw [cut_oval ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    linarith [hu.1]
  oval_mem_of_re_le w hw w' hw' := by
    have h1 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h2 := cut_oval (u := 0) (by norm_num) w
    have h3 := cut_oval (u := 0) (by norm_num) w'
    have h4 := im_oval_le h1 hw'
    have h5 := hw.1
    exact ⟨by linarith, ne_of_im_neg (by linarith)⟩

/-- The inside of the piece without the torus is connected. -/
theorem isConnected_diff :
    IsConnected {p : h.flip | 0 < h.height p ∧ p.1.2.1 ≠ Circle.exp (Real.pi / 2)} :=
  isFull_diff.isConnected

end FurtherProofs.DiscClosure.Hole

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

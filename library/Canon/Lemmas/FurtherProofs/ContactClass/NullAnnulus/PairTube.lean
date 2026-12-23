/-
The tubes of an open book with two more binding circles.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.RoundMap
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.ZeroTube
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.TubeSnoc

/-!
# The tubes with two more binding circles

The tubes of the new book are the old ones, squeezed away from the binding, and one about each of
the two circles over the zeros of the pair function.

## Main results

* `FurtherProofs.ContactClass.exists_pairTube`: the tubes.
-/

open Set Function
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- The coordinate in the new discs is small. -/
theorem norm_disc_lt {w : ℂ} (hw : ‖w‖ < 2) (t : ℝ) :
    ‖1 / 4 * w * Complex.exp (-t * Complex.I)‖ < 1 / 2 := by
  rw [norm_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one,
    show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  linarith

/-- Near the zero `-i` the points lie in the lower half plane. -/
theorem im_pairPoint_neg {m : ℂ} (h : ‖m‖ < 1) : (pairPoint m).im < 0 := by
  have h1 : m ≠ 1 := by
    rintro rfl
    simp at h
  have h2 : ‖pairPoint m + Complex.I‖ < ‖pairPoint m - Complex.I‖ := by
    rw [pairPoint_add_I h1, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 (sub_ne_zero.2 (pairPoint_ne_I h1))) h
  have h3 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h3
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im] at h3
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {j : Fin n} {t₀ σ : ℝ}

/-- Thin solid tori do not meet the box. -/
theorem apply_ne_roundMap (hσ : 0 < σ) {z ζ : ℂ} (hz : ‖z‖ < 4 * σ) (hζ : ‖ζ‖ ≤ 36) (i : Fin n)
    (t θ : ℝ) : T i (t, z) ≠ roundMap T j t₀ σ ζ θ := fun he => by
  have h1 := (abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)).1
  rw [(T.injective he).2.1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (mul_nonneg hσ.le (by linarith))] at hz
  nlinarith

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The tubes of the new book**: the old ones, thin away from the binding, and two more. -/
theorem exists_pairTube (hT : T.PreservesOrientation o) (j : Fin n) (t₀ : ℝ) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) : ∃ (L' : Knot.Link (𝓡 3) M (n + 1 + 1)) (T' : Knot.Tube L') (q : ℝ → ℝ),
      T'.PreservesOrientation o ∧ (∀ r, 0 < q r) ∧ (∀ r ≤ σ, q r = 1) ∧
      (∀ w : ℂ, ‖(q ‖w‖ : ℂ) * w‖ < 4 * σ ∧
        ∀ (i : Fin n) t, T' i.castSucc.castSucc (t, w) = T i (t, q ‖w‖ * w)) ∧
      (∀ t (w : ℂ), ∃ k : ℝ, 0 < k ∧ (‖w‖ ≤ 1 → k = 1) ∧ ‖(k : ℂ) * w‖ < 2 ∧
        T' (Fin.last n).castSucc (t, w) =
          roundMap T j t₀ σ (pairPoint (1 / 4 * (k * w) * Complex.exp (-t * Complex.I))) t) ∧
      ∀ t (w : ℂ), ∃ k : ℝ, 0 < k ∧ (‖w‖ ≤ 1 → k = 1) ∧ ‖(k : ℂ) * w‖ < 2 ∧
        T' (Fin.last (n + 1)) (t, w) = roundMap T j t₀ σ
          (-pairPoint (1 / 4 * conj (k * w) * Complex.exp (-t * Complex.I))) (-t) := by
  obtain ⟨S, q, hS, hq0, hq1, hqS⟩ := exists_thinTube hT hσ (show σ < 4 * σ from
      lt_mul_of_one_lt_left hσ (by norm_num))
  obtain ⟨A, U, hU, hUA⟩ := exists_leftTube (j := j) (t₀ := t₀) hT hσ hσ1
  obtain ⟨B, V, hV, hVB⟩ := exists_rightTube (j := j) (t₀ := t₀) hT hσ hσ1
  have hUm : ∀ p, ∃ m : ℂ, ‖m‖ < 1 / 2 ∧ U 0 p = roundMap T j t₀ σ (pairPoint m) p.1 := fun p => by
    obtain ⟨k, -, -, hk, h1⟩ := hUA p.1 p.2
    exact ⟨_, norm_disc_lt hk p.1, h1⟩
  have hVm : ∀ p, ∃ m : ℂ, ‖m‖ < 1 / 2 ∧ V 0 p = roundMap T j t₀ σ (-pairPoint m) (-p.1) :=
    fun p => by
      obtain ⟨k, -, -, hk, h1⟩ := hVB p.1 p.2
      exact ⟨_, norm_disc_lt (by rwa [Complex.norm_conj]) p.1, h1⟩
  have hSU : ∀ i x y, S i x ≠ U 0 y := fun i x y => by
    obtain ⟨m, hm, h1⟩ := hUm y
    rw [h1, show S i x = _ from (hqS x.2).2 i x.1]
    exact apply_ne_roundMap hσ (hqS x.2).1 ((norm_pairPoint_lt hm).le.trans (by norm_num)) _ _ _
  have hSV : ∀ i x y, S i x ≠ V 0 y := fun i x y => by
    obtain ⟨m, hm, h1⟩ := hVm y
    rw [h1, show S i x = _ from (hqS x.2).2 i x.1]
    refine apply_ne_roundMap hσ (hqS x.2).1 ?_ _ _ _
    rw [norm_neg]
    exact (norm_pairPoint_lt hm).le.trans (by norm_num)
  have hUV : ∀ x y, U 0 x ≠ V 0 y := fun x y he => by
    obtain ⟨m, hm, h1⟩ := hUm x
    obtain ⟨m', hm', h1'⟩ := hVm y
    have h2 := norm_pairPoint_lt hm
    have h2' := norm_pairPoint_lt hm'
    have h3 := abs_le.1 ((Complex.abs_im_le_norm _).trans h2.le)
    have h3' := abs_le.1 ((Complex.abs_im_le_norm _).trans h2'.le)
    rw [h1, h1', roundMap_eq_iff hσ hσ1 ((Complex.abs_re_le_norm _).trans
        (h2.le.trans (by norm_num)))
      ((Complex.abs_re_le_norm _).trans (by rw [norm_neg]; exact h2'.le.trans (by norm_num)))
          (lt_of_lt_of_le (by norm_num) h3.1)
      (by rw [Complex.neg_im]; exact neg_lt_neg (h3'.2.trans_lt (by norm_num)))] at he
    have h4 := congrArg Complex.im he.1
    rw [Complex.neg_im] at h4
    linarith [im_pairPoint_neg (hm.trans (by norm_num)), im_pairPoint_neg (hm'.trans (by norm_num))]
  obtain ⟨L₁, T₁, h1S, h1U, -, -⟩ := S.exists_snoc' U hSU
  obtain ⟨L', T', h2T, h2V, -, -⟩ := T₁.exists_snoc' V fun i x y => by
    induction i using Fin.lastCases with
    | last => rw [h1U]; exact hUV x y
    | cast i => rw [h1S]; exact hSV i x y
  refine ⟨L', T', q, fun i => ?_, hq0, hq1, fun w => ⟨(hqS w).1, fun i t => ?_⟩, fun t w => ?_,
    fun t w => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [show T' (Fin.last (n + 1)) = V 0 from funext h2V]; exact hV 0
    | cast i =>
      rw [show T' i.castSucc = T₁ i from funext (h2T i)]
      induction i using Fin.lastCases with
      | last => rw [show T₁ (Fin.last n) = U 0 from funext h1U]; exact hU 0
      | cast i => rw [show T₁ i.castSucc = S i from funext (h1S i)]; exact hS i
  · rw [h2T, h1S]
    exact (hqS w).2 i t
  · rw [h2T, h1U]
    exact hUA t w
  · rw [h2V]
    exact hVB t w

end FurtherProofs.ContactClass

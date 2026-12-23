/-
The full twists of two strands as lassos over points of a half circle.
-/
import Canon.Lemmas.Links3.Proofs.LinkHomotopy.Lassos
import Canon.Lemmas.Braid.Pure
import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Full twists of two strands

Over points that follow one another counterclockwise on a half circle, the pure braid in which the
strands `s` and `t` make one full twist is the lasso of the `s`-th point around the `t`-th, under
the isomorphism that sends Artin's generators to the half turns of neighbouring points.

## Main results

* `Published3.Links.HalfTurns.IsCounterclockwise.exists_hom_A`.
-/

open Set Function
open scoped unitInterval ComplexConjugate
open LinkHomotopy.Plane (straightArc straightArc_apply)

noncomputable section

namespace Published3.Links.HalfTurns

variable {n : ℕ} {w x : Fin n → ℂ} {j k : Fin n}

/-- Points that follow one another on a half circle are in clear position. -/
theorem IsCounterclockwise.isClear (hx : IsCounterclockwise x) : IsClear x := by
  obtain ⟨X, -, hX, -, rfl⟩ := hx.exists_path
  exact hX 1

/-- Two points of a closed disc see each other when the others lie outside or on its boundary. -/
theorem sees_of_norm_le (hw : Injective w) (hjk : j ≠ k) {r : ℝ} (hj : ‖w j‖ ≤ r) (hk : ‖w k‖ ≤ r)
    (h : ∀ l, l ≠ j → l ≠ k → r ≤ ‖w l‖) : Sees w j k := by
  refine ⟨hjk, fun l hlj hlk s e => ?_⟩
  have e1 : straightArc (w j) (w k) s = (1 - (s : ℝ)) • w j + (s : ℝ) • w k := by
    rw [straightArc_apply, sub_smul, one_smul, smul_sub]; abel
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · rw [e1, ← h0, sub_zero, one_smul, zero_smul, add_zero] at e
    exact hlj (hw e).symm
  rcases eq_or_lt_of_le s.2.2 with h1 | h1
  · rw [e1, h1, sub_self, one_smul, zero_smul, zero_add] at e
    exact hlk (hw e).symm
  · have := norm_combo_lt_of_ne hj hk (hw.ne hjk) (sub_pos.2 h1) h0 (sub_add_cancel 1 _)
    rw [← e1, e] at this
    exact this.not_ge (h l hlj hlk)

/-- During the half turn the second of the two points moves inside the circle and the first
outside. -/
theorem IsCounterclockwise.norm_turn (hx : IsCounterclockwise x) (i : Fin (n - 1)) (u : I) :
    ‖turn x i u (right i)‖ ≤ 1 / 2 ∧ ∀ l, l ≠ right i → 1 / 2 ≤ ‖turn x i u l‖ := by
  have hlt : left i < right i := by simp [left, right, Fin.lt_def]
  have hS := hx.2 _ _ hlt
  have hsin : 0 ≤ Real.sin (Real.pi * u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le u.2.1) (mul_le_of_le_one_right Real.pi_pos.le u.2.2)
  have hsq : Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hn : ∀ k, (x k).re ^ 2 + (x k).im ^ 2 = 1 / 4 := fun k => by
    have := congrArg (· ^ 2) (hx.1 k)
    simp only [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have hl := hn (left i)
  have hr := hn (right i)
  have he : Complex.exp (Real.pi * (u : ℝ) * Complex.I) =
      ⟨Real.cos (Real.pi * u), Real.sin (Real.pi * u)⟩ := by
    rw [← Complex.ofReal_mul]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
  have h2 : ∀ z : ℂ, (z / 2).re = z.re / 2 ∧ (z / 2).im = z.im / 2 := fun z => by
    simp [← Complex.ofReal_ofNat, Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hS
  have hpos := mul_nonneg hS.le hsin
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply, turn,
      pair_right, he]
    simp only [mid, radius, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      (h2 _).1, (h2 _).2, Complex.sub_re, Complex.sub_im]
    refine le_of_eq_of_le ?_ (sub_le_self (1 / 4) hpos) |>.trans (by norm_num)
    linear_combination (hl + hr) / 2 + Real.cos (Real.pi * u) * (hr - hl) / 2 +
      (((x (right i)).re - (x (left i)).re) ^ 2 + ((x (right i)).im - (x (left i)).im) ^ 2) / 4 *
        hsq
  · intro l hl'
    rcases eq_or_ne l (left i) with rfl | hll
    · rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, turn,
        pair_left, he]
      simp only [mid, radius, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        (h2 _).1, (h2 _).2, Complex.sub_re, Complex.sub_im]
      refine (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4).trans (le_of_le_of_eq
        (le_add_of_nonneg_right hpos) ?_)
      linear_combination -(hl + hr) / 2 + Real.cos (Real.pi * u) * (hr - hl) / 2 -
        (((x (right i)).re - (x (left i)).re) ^ 2 + ((x (right i)).im - (x (left i)).im) ^ 2) / 4 *
          hsq
    · rw [turn, pair_of_ne _ _ _ hll hl', hx.1]

/-- Points of a half circle see each other. -/
theorem IsCounterclockwise.sees (hx : IsCounterclockwise x) (hjk : j ≠ k) : Sees x j k :=
  sees_of_norm_le hx.isClear.1 hjk (hx.1 j).le (hx.1 k).le fun l _ _ => (hx.1 l).ge

/-- During the half turn the second of the two points and the resting points see each other. -/
theorem IsCounterclockwise.sees_turn (hx : IsCounterclockwise x) {i : Fin (n - 1)}
    (hl : k ≠ left i) (hr : k ≠ right i) (u : I) :
    Sees (turn x i u) (right i) k ∧ Sees (turn x i u) k (right i) := by
  have hi := hx.isClear.turn_injective i u
  have hk : ‖turn x i u k‖ ≤ 1 / 2 := by rw [turn, pair_of_ne _ _ _ hl hr, hx.1]
  have h := hx.norm_turn i u
  exact ⟨sees_of_norm_le hi hr.symm h.1 hk fun l hl _ => h.2 l hl,
    sees_of_norm_le hi hr hk h.1 fun l _ hl => h.2 l hl⟩

/-- During the half turn the two points see each other. -/
theorem IsClear.sees_turn (hx : IsClear x) (i : Fin (n - 1)) (u : I) :
    Sees (turn x i u) (left i) (right i) := by
  refine ⟨left_ne_right i, fun l hl hr s e => (hx.2 i l hl hr).not_ge ?_⟩
  rw [turn, pair_left, pair_right, pair_of_ne _ _ _ hl hr, straightArc_apply,
    Complex.real_smul] at e
  have e1 : x l - mid x i =
      (2 * (s : ℝ) - 1 : ℝ) * (radius x i * Complex.exp (Real.pi * (u : ℝ) * Complex.I)) := by
    rw [← e]; push_cast; ring
  rw [e1, norm_mul, norm_mul, norm_exp_pi, mul_one, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)

/-- **Full twists are lassos.**  Over points that follow one another counterclockwise on a half
circle, the isomorphism of the braid group with the fundamental group of the unordered
configurations that sends Artin's generators to the half turns of neighbours sends the full twist of
the strands `s` and `t` to the lasso of the `s`-th point around the `t`-th. -/
theorem IsCounterclockwise.exists_hom_A (hx : IsCounterclockwise x) :
    ∃ φ : Braid.BraidGroup n →* (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ)
        (conf x hx.isClear.1))ᵐᵒᵖ,
      Bijective φ ∧ (∀ i, φ (Braid.BraidGroup.σ i) = cls (turnLoop hx.isClear i)) ∧
        ∀ (s t : Fin n) (h : Sees x s t) (τ : I) (hτ : IsNear x s t τ),
          cls (lassoLoop hx.isClear.1 h hτ) = φ (Braid.PureBraidGroup.A s t) := by
  obtain ⟨φ, hφ, hσ⟩ : ∃ φ : Braid.BraidGroup n →* (FundamentalGroup
      (UnorderedConfigurationSpace (Fin n) ℂ) (conf x hx.isClear.1))ᵐᵒᵖ,
      Bijective φ ∧ ∀ i, φ (Braid.BraidGroup.σ i) = cls (turnLoop hx.isClear i) := by
    obtain ⟨X, hc, hX, h0, rfl⟩ := hx.exists_path
    exact exists_hom_bijective_of_path hc hX h0
  refine ⟨φ, hφ, hσ, ?_⟩
  let P : Fin n → Fin n → Braid.BraidGroup n → Prop := fun s t b =>
    ∀ (h : Sees x s t) (τ : I) (hτ : IsNear x s t τ), cls (lassoLoop hx.isClear.1 h hτ) = φ b
  have key : ∀ (m : ℕ) (s t : Fin n), t.val = s.val + 1 + m →
      P s t (Braid.PureBraidGroup.A s t) ∧ P t s (Braid.PureBraidGroup.A s t) := by
    intro m
    induction m with
    | zero =>
      intro s t hst
      obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin (n - 1), s = left i ∧ t = right i :=
        ⟨⟨s, by omega⟩, rfl, Fin.ext hst⟩
      have hA : Braid.PureBraidGroup.A (left i) (right i) = Braid.BraidGroup.σ i ^ 2 :=
        Braid.PureBraidGroup.A_adjacent i
      have h2 : P (right i) (left i) (Braid.BraidGroup.σ i ^ 2) := fun h τ hτ => by
        rw [cls_lassoLoop_neighbours hx.isClear i h hτ, map_pow, hσ]
      rw [hA]
      refine ⟨fun h τ hτ => ?_, h2⟩
      rw [cls_lassoLoop_conj hx.isClear (hx.isClear.sees_turn i) (Equiv.swap_apply_left _ _)
        (Equiv.swap_apply_right _ _) h (hx.sees (left_ne_right i).symm) (h2 _) hτ, map_pow, hσ,
        pow_two, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    | succ m ih =>
      intro s t hst
      obtain ⟨i, rfl, hi⟩ : ∃ i : Fin (n - 1), t = right i ∧ i.val = s.val + 1 + m :=
        ⟨⟨s + 1 + m, by omega⟩, Fin.ext hst, rfl⟩
      have hlt : s < left i := by simp only [left, Fin.lt_def]; omega
      have hsl : s ≠ left i := hlt.ne
      have hsr : s ≠ right i := fun e => by
        have := congrArg Fin.val e
        simp only [right] at this
        omega
      have hA : Braid.PureBraidGroup.A s (right i) = Braid.BraidGroup.σ i *
          Braid.PureBraidGroup.A s (left i) * (Braid.BraidGroup.σ i)⁻¹ :=
        Braid.PureBraidGroup.A_succ_right hlt _
      obtain ⟨h1, h2⟩ := ih s (left i) hi
      have hs := Equiv.swap_apply_of_ne_of_ne hsl hsr
      rw [hA]
      constructor <;> intro h τ hτ
      · rw [cls_lassoLoop_conj hx.isClear (fun u => (hx.sees_turn hsl hsr u).2) hs
          (Equiv.swap_apply_right _ _) h (hx.sees hsl) (h1 _) hτ, map_mul, map_mul, map_inv, hσ]
      · rw [cls_lassoLoop_conj hx.isClear (fun u => (hx.sees_turn hsl hsr u).1)
          (Equiv.swap_apply_right _ _) hs h (hx.sees hsl.symm) (h2 _) hτ, map_mul, map_mul, map_inv,
          hσ]
  intro s t h τ hτ
  rcases lt_or_gt_of_ne h.1 with hlt | hlt
  · exact (key (t - s - 1) s t (by have : s.val < t.val := hlt; omega)).1 h τ hτ
  · rw [Braid.PureBraidGroup.A_symm]
    exact (key (s - t - 1) t s (by have : t.val < s.val := hlt; omega)).2 h τ hτ

end Published3.Links.HalfTurns

end

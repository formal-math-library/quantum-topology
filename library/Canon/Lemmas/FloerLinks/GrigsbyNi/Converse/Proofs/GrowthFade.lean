/-
The resolution of two maps that turn at unit speed along lines, faded out.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Lines

/-!
# Fading a resolution along lines

Where two maps turn at unit speed along a line, the product turned by a multiple between none and
one of the turn of the resolution does not turn backwards, and turns forwards where it is one.  So
when the multiple changes the crossing of one slides along the line, continuously.

## Main definitions

* `FloerLinks.GrigsbyNi.fadeTurn`

## Main results

* `FloerLinks.GrigsbyNi.fade_rises`
* `FloerLinks.GrigsbyNi.exists_fade_crossing`
-/

noncomputable section

open Set Metric Filter Topology Function Real
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

/-- The turn that, added to the product of two maps with the values `z` and `y`, gives the
resolution of the maps turned by `A` and `B`. -/
def fadeTurn (w A B : ℝ) (z y : ℂ) : ℝ :=
  A + B + 1 / 2 + collapse w (z * (Circle.exp (2 * π * A) : ℂ)) +
    collapse w (y * (Circle.exp (2 * π * B) : ℂ))

variable {w A B : ℝ}

/-- The turn along a line, from the value one of the faded product. -/
theorem fade_rises (hw : IsWindow w) {z y : ℂ} (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) {μ₀ μ₁ : ℝ}
    (hμ : μ₁ ∈ Icc (0 : ℝ) 1)
    (h1 : z * y * (Circle.exp (2 * π * (μ₀ * fadeTurn w A B z y)) : ℂ) = 1) {f : ℝ → ℝ}
    (hf : ∀ x, f x = 2 * x + μ₁ * fadeTurn w A B (z * (Circle.exp (2 * π * x) : ℂ))
      (y * (Circle.exp (2 * π * x) : ℂ)) - μ₀ * fadeTurn w A B z y) (x : ℝ) :
    DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x ∧ (f x = 0 → 0 < deriv f x) := by
  have hturn : ∀ {v : ℂ}, ‖v‖ = 1 → ∃ t : ℝ, v = (Circle.exp (2 * π * t) : ℂ) := fun {v} hv =>
    ⟨v.arg / (2 * π), by
      rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.coe_exp]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
      rw [hv, Complex.ofReal_one, one_mul]⟩
  obtain ⟨a, rfl⟩ := hturn hz
  obtain ⟨b, rfl⟩ := hturn hy
  obtain ⟨j, hj⟩ : ∃ j : ℤ, a + b + μ₀ * fadeTurn w A B (Circle.exp (2 * π * a))
      (Circle.exp (2 * π * b)) = j := by
    rw [← Circle.coe_mul, ← Circle.exp_add, ← Circle.coe_mul, ← Circle.exp_add, ← mul_add,
      ← mul_add, Circle.coe_eq_one] at h1
    obtain ⟨j, hj⟩ := exp_two_pi_eq_iff.1 (h1.trans (by rw [mul_zero, Circle.exp_zero]) :
      _ = Circle.exp (2 * π * 0))
    exact ⟨j, by rw [hj, zero_add]⟩
  have hexp : ∀ s t : ℝ, (Circle.exp (2 * π * s) : ℂ) * Circle.exp (2 * π * t) =
      Circle.exp (2 * π * (s + t)) := fun s t => by
    rw [← Circle.coe_mul, ← Circle.exp_add, mul_add]
  have hfade : ∀ u, f u = (1 - μ₁) * (2 * u + a + b) +
      μ₁ * (stair w (u + (a + A)) + stair w (u + (b + B)) + 1 / 2) - j := fun u => by
    rw [hf, ← hj]
    simp only [fadeTurn, hexp, stair, add_assoc, add_comm u]
    ring
  have hd : ∀ c, HasDerivAt (fun u => stair w (u + c)) (deriv (stair w) (x + c)) x := fun c =>
    (((contDiff_stair w).differentiable (by simp)) (x + c)).hasDerivAt.comp_add_const x c
  have hD : HasDerivAt f
      ((1 - μ₁) * 2 + μ₁ * (deriv (stair w) (x + (a + A)) + deriv (stair w) (x + (b + B)))) x := by
    have hlin : HasDerivAt (fun u : ℝ => 2 * u + a + b) 2 x := by
      simpa using (((hasDerivAt_id x).const_mul 2).add_const a).add_const b
    exact ((((hlin.const_mul (1 - μ₁)).add
      ((((hd (a + A)).add (hd (b + B))).add_const (1 / 2)).const_mul μ₁))).sub_const
        (j : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hfade)
  have hA := deriv_stair_nonneg hw (x + (a + A))
  have hB := deriv_stair_nonneg hw (x + (b + B))
  rw [hD.deriv]
  refine ⟨hD.differentiableAt, by nlinarith [hμ.1, hμ.2], fun h0 => ?_⟩
  rcases hμ.2.lt_or_eq with hlt | rfl
  · nlinarith [hμ.1, mul_nonneg hμ.1 (add_nonneg hA hB)]
  -- at a whole value one of the staircases is not whole
  have hne : (∀ i : ℤ, stair w (x + (a + A)) ≠ i) ∨ ∀ i : ℤ, stair w (x + (b + B)) ≠ i := by
    by_contra! h
    obtain ⟨⟨i, hi⟩, i', hi'⟩ := h
    rw [hfade, hi, hi'] at h0
    have h2 : ((2 * (j - i - i') : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 h2
    omega
  rcases hne with h | h <;> obtain ⟨i, hi⟩ := exists_window_of_ne_int hw h <;>
    linarith [deriv_stair_pos hw hi]

/-- The sheet of the faded product, with the multiple changed from `q.1` to `q.2.1`, is reached
along the line at a time continuous in the data. -/
theorem exists_fade_crossing (hw : IsWindow w) (A B : ℝ) :
    ∃ a : ℝ × ℝ × ℂ × ℂ → ℝ,
      ContinuousOn a {q | q.2.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2.2.1‖ = 1 ∧ ‖q.2.2.2‖ = 1 ∧
        q.2.2.1 * q.2.2.2 *
          (Circle.exp (2 * π * (q.1 * fadeTurn w A B q.2.2.1 q.2.2.2)) : ℂ) = 1} ∧
      ∀ μ₀ μ₁ z y, μ₁ ∈ Icc (0 : ℝ) 1 → ‖z‖ = 1 → ‖y‖ = 1 →
        z * y * (Circle.exp (2 * π * (μ₀ * fadeTurn w A B z y)) : ℂ) = 1 →
        let e : ℂ := (Circle.exp (2 * π * a (μ₀, μ₁, z, y)) : ℂ)
        z * e * (y * e) * (Circle.exp (2 * π * (μ₁ * fadeTurn w A B (z * e) (y * e))) : ℂ) = 1 ∧
          (μ₁ = μ₀ → a (μ₀, μ₁, z, y) = 0) := by
  classical
  set S : Set (ℝ × ℝ × ℂ × ℂ) := {q | q.2.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2.2.1‖ = 1 ∧ ‖q.2.2.2‖ = 1 ∧
    q.2.2.1 * q.2.2.2 * (Circle.exp (2 * π * (q.1 * fadeTurn w A B q.2.2.1 q.2.2.2)) : ℂ) = 1}
  set f : ℝ × ℝ × ℂ × ℂ → ℝ → ℝ := fun q x =>
    2 * x + q.2.1 * fadeTurn w A B (q.2.2.1 * (Circle.exp (2 * π * x) : ℂ))
      (q.2.2.2 * (Circle.exp (2 * π * x) : ℂ)) - q.1 * fadeTurn w A B q.2.2.1 q.2.2.2
  have hrise : ∀ q ∈ S, Differentiable ℝ (f q) ∧ (∀ x, 0 ≤ deriv (f q) x) ∧
      ∀ x, f q x = 0 → 0 < deriv (f q) x := fun q ⟨hm, hz, hy, h1⟩ =>
    ⟨fun x => (fade_rises hw hz hy hm h1 (f := f q) (fun _ => rfl) x).1,
      fun x => (fade_rises hw hz hy hm h1 (f := f q) (fun _ => rfl) x).2.1,
      fun x => (fade_rises hw hz hy hm h1 (f := f q) (fun _ => rfl) x).2.2⟩
  -- the turn is bounded
  have hcol := (contDiff_collapse w).continuous
  have hK : Continuous fun q : ℂ × ℂ => fadeTurn w A B q.1 q.2 := by
    unfold fadeTurn; fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1))
    |>.exists_bound_of_continuousOn hK.continuousOn
  have hcr : ∀ q ∈ S, ∃! x, f q x = 0 := fun q hq => by
    obtain ⟨hd, h0, hpos⟩ := hrise q hq
    refine existsUnique_crossing hd two_pos (B := |q.2.1| * M + |q.1| * M) (fun x => ?_) h0 hpos
    have hmem : ∀ {v : ℂ}, ‖v‖ = 1 → v ∈ sphere (0 : ℂ) 1 := fun h => mem_sphere_zero_iff_norm.2 h
    have e1 := hM (q.2.2.1 * (Circle.exp (2 * π * x) : ℂ), q.2.2.2 * (Circle.exp (2 * π * x) : ℂ))
      ⟨hmem (by rw [norm_mul, hq.2.1, Circle.norm_coe, one_mul]),
        hmem (by rw [norm_mul, hq.2.2.1, Circle.norm_coe, one_mul])⟩
    have e2 := hM (q.2.2.1, q.2.2.2) ⟨hmem hq.2.1, hmem hq.2.2.1⟩
    rw [Real.norm_eq_abs] at e1 e2
    rw [show f q x - 2 * x = q.2.1 * fadeTurn w A B (q.2.2.1 * (Circle.exp (2 * π * x) : ℂ))
      (q.2.2.2 * (Circle.exp (2 * π * x) : ℂ)) - q.1 * fadeTurn w A B q.2.2.1 q.2.2.2 by
      simp only [f]; ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> gcongr
  choose! a ha huniq using hcr
  refine ⟨a, continuousOn_crossing (f := f) (fun x => ?_) (fun q hq =>
    lt_of_crossing (hrise q hq).1 (hrise q hq).2.1 (hrise q hq).2.2 (ha q hq)),
    fun μ₀ μ₁ z y hμ hz hy h1 => ?_⟩
  · have : Continuous fun q : ℝ × ℝ × ℂ × ℂ => f q x := by
      simp only [f, fadeTurn]; fun_prop
    exact this.continuousOn
  set q : ℝ × ℝ × ℂ × ℂ := (μ₀, μ₁, z, y)
  have hq : q ∈ S := ⟨hμ, hz, hy, h1⟩
  refine ⟨?_, fun he => (huniq q hq 0 ?_).symm⟩
  · have hroot := ha q hq
    simp only [f, q] at hroot
    simp only [q]
    generalize fadeTurn w A B (z * (Circle.exp (2 * π * a (μ₀, μ₁, z, y)) : ℂ))
      (y * (Circle.exp (2 * π * a (μ₀, μ₁, z, y)) : ℂ)) = K at hroot ⊢
    rw [mul_mul_mul_comm, mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← Circle.exp_add,
      ← Circle.exp_add, ← mul_add, ← mul_add,
      show a (μ₀, μ₁, z, y) + a (μ₀, μ₁, z, y) + μ₁ * K = μ₀ * fadeTurn w A B z y by linarith]
    exact h1
  · simp [f, q, he]

end FloerLinks.GrigsbyNi

end

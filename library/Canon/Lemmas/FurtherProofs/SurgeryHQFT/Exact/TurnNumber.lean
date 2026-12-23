/-
The number of turns of a path of nonzero complex numbers between two positive reals.
-/
import Canon.Lemmas.Lasagna.Twist.Shells.Angles
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Turn numbers

A path of nonzero complex numbers over `[0, 1]` that begins and ends on the positive real axis
makes a whole number of turns about `0`.  It is the same along homotopies of such paths, and adds
under products.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Exact.IsTurnNumber z m`: the path `z` makes `m` turns.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.exists_isTurnNumber`: there is such a number.
* `FieldTheoryResults.SurgeryHQFT.Exact.IsTurnNumber.of_homotopy`: it is invariant under homotopy.
-/

open Set Function

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

/-- Over `[0, 1]` the path `z` is nowhere `0` and has a continuous angle that goes from `0` to `m`
full turns. -/
def IsTurnNumber (z : ℝ → ℂ) (m : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ θ 1 = m * (2 * Real.pi) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0 ∧ z t = ‖z t‖ * Complex.exp (θ t * Complex.I)

/-- Real and imaginary part, put together. -/
theorem eq_norm_mul_exp {z : ℂ} {a : ℝ}
    (h : z.re = ‖z‖ * Real.cos a ∧ z.im = ‖z‖ * Real.sin a) :
    z = ‖z‖ * Complex.exp (a * Complex.I) := by
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h]

/-- The angle of a positive real number is a whole number of turns. -/
theorem exists_int_of_positive {z : ℂ} (h0 : z ≠ 0) (hz : (‖z‖ : ℂ) = z) {a : ℝ}
    (h : z.re = ‖z‖ * Real.cos a) : ∃ k : ℤ, a = k * (2 * Real.pi) := by
  have e : z.re = ‖z‖ := by rw [← hz]; simp
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff a).1
    (mul_left_cancel₀ (norm_ne_zero_iff.2 h0) (by rw [mul_one, ← h, e]))
  exact ⟨k, hk.symm⟩

/-- A homotopy over the unit square has a continuous angle. -/
theorem exists_angle_square {Z : ℝ → ℝ → ℂ}
    (hZ : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Z u t ≠ 0) :
    ∃ θ : ℝ × ℝ → ℝ, Continuous θ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (Z u t).re = ‖Z u t‖ * Real.cos (θ (u, t)) ∧
        (Z u t).im = ‖Z u t‖ * Real.sin (θ (u, t)) := by
  let cl : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  have hcl : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun x => Subtype.coe_prop _
  have hcc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl1 : ∀ x ∈ Icc (0 : ℝ) 1, cl x = x := fun x hx => by
    simp only [cl, projIcc_of_mem _ hx]
  have hf : Continuous fun p : ℝ × ℝ => Z (cl p.1) (cl p.2) :=
    hZ.comp_continuous ((hcc.comp continuous_fst).prodMk (hcc.comp continuous_snd))
      fun p => ⟨hcl _, hcl _⟩
  obtain ⟨θ, hθ, hθe⟩ :=
    Lasagna.exists_angle_plane hf fun p => h0 _ (hcl _) _ (hcl _)
  refine ⟨θ, hθ, fun u hu t ht => ?_⟩
  simpa only [hcl1 u hu, hcl1 t ht] using hθe (u, t)

/-- **Turn numbers exist.** -/
theorem exists_isTurnNumber {z : ℝ → ℂ} (hz : ContinuousOn z (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) (h0 : (‖z 0‖ : ℂ) = z 0) (h1 : (‖z 1‖ : ℂ) = z 1) :
    ∃ m, IsTurnNumber z m := by
  obtain ⟨θ, hθ, hθe⟩ := exists_angle_square (Z := fun _ => z)
    (hz.comp continuousOn_snd fun p hp => hp.2) fun _ _ => h
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨j, hj⟩ := exists_int_of_positive (h 0 hm0) h0 (hθe 0 hm0 0 hm0).1
  obtain ⟨k, hk⟩ := exists_int_of_positive (h 1 hm1) h1 (hθe 0 hm0 1 hm1).1
  refine ⟨k - j, fun t => θ (0, t) - θ (0, 0), by fun_prop, sub_self _, ?_,
    fun t ht => ⟨h t ht, ?_⟩⟩
  · simp only [hj, hk]; push_cast; ring
  · refine eq_norm_mul_exp ?_
    simp only [hj, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    exact hθe 0 hm0 t ht

namespace IsTurnNumber

variable {z w : ℝ → ℂ} {m n : ℤ}

/-- The path is nowhere `0`. -/
theorem ne_zero (h : IsTurnNumber z m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z t ≠ 0 := by
  obtain ⟨θ, -, -, -, h⟩ := h
  exact (h t ht).1

/-- Only the values over `[0, 1]` count, up to positive factors. -/
theorem congr (h : IsTurnNumber z m) {c : ℝ → ℝ} (hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c t)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, w t = c t * z t) : IsTurnNumber w m := by
  obtain ⟨θ, hθ, h0, h1, h⟩ := h
  refine ⟨θ, hθ, h0, h1, fun t ht => ?_⟩
  obtain ⟨hne, he⟩ := h t ht
  rw [e t ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc t ht)]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (hc t ht).ne') hne, ?_⟩
  rw [Complex.ofReal_mul, mul_assoc, ← he]

/-- The number is determined by the path. -/
theorem unique (h : IsTurnNumber z m) (h' : IsTurnNumber z n) : m = n := by
  obtain ⟨θ, hθ, hθ0, hθ1, h⟩ := h
  obtain ⟨η, hη, hη0, hη1, h'⟩ := h'
  let φ : ℝ → ℝ := fun t => θ (projIcc (0 : ℝ) 1 zero_le_one t) -
    η (projIcc (0 : ℝ) 1 zero_le_one t)
  have hcos : ∀ t, Real.cos (φ t) = 1 := fun t => by
    obtain ⟨hne, e⟩ := h _ (Subtype.coe_prop (projIcc (0 : ℝ) 1 zero_le_one t))
    obtain ⟨-, e'⟩ := h' _ (Subtype.coe_prop (projIcc (0 : ℝ) 1 zero_le_one t))
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)) (e.symm.trans e'))
    have hk' : φ t = k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp at this
      simp only [φ]
      linarith
    rw [hk', Real.cos_int_mul_two_pi]
  have e := Lasagna.eq_of_cos_eq_one (φ := φ) (by fun_prop) hcos 1 0
  simp only [φ, projIcc_right, projIcc_left, hθ0, hη0, hθ1, hη1] at e
  have : ((m - n : ℤ) : ℝ) * (2 * Real.pi) = 0 := by push_cast; linarith
  have := (mul_eq_zero.1 this).resolve_right (by positivity)
  exact sub_eq_zero.1 (Int.cast_eq_zero.1 this)

/-- Products add the numbers. -/
theorem mul (h : IsTurnNumber z m) (h' : IsTurnNumber w n) :
    IsTurnNumber (fun t => z t * w t) (m + n) := by
  obtain ⟨θ, hθ, hθ0, hθ1, h⟩ := h
  obtain ⟨η, hη, hη0, hη1, h'⟩ := h'
  refine ⟨fun t => θ t + η t, by fun_prop, by simp [hθ0, hη0], by simp [hθ1, hη1]; ring,
    fun t ht => ⟨mul_ne_zero (h t ht).1 (h' t ht).1, ?_⟩⟩
  dsimp only
  conv_lhs => rw [(h t ht).2, (h' t ht).2]
  rw [norm_mul]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- The conjugate path makes the opposite number of turns. -/
theorem conj (h : IsTurnNumber z m) :
    IsTurnNumber (fun t => (starRingEnd ℂ) (z t)) (-m) := by
  obtain ⟨θ, hθ, h0, h1, h⟩ := h
  refine ⟨fun t => -θ t, by fun_prop, by simp [h0], by simp [h1],
    fun t ht => ⟨(map_ne_zero _).2 (h t ht).1, ?_⟩⟩
  dsimp only
  conv_lhs => rw [(h t ht).2]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.norm_conj, Complex.ofReal_neg, mul_neg, neg_mul]

/-- **Homotopy invariance**, for homotopies whose ends stay on the positive real axis. -/
theorem of_homotopy {Z : ℝ → ℝ → ℂ}
    (hZ : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Z u t ≠ 0)
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, (‖Z u 0‖ : ℂ) = Z u 0)
    (h1 : ∀ u ∈ Icc (0 : ℝ) 1, (‖Z u 1‖ : ℂ) = Z u 1) (h : IsTurnNumber (Z 0) m) :
    IsTurnNumber (Z 1) m := by
  obtain ⟨θ, hθ, hθe⟩ := exists_angle_square hZ hne
  let cl : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hint : ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, θ (u, 1) - θ (u, 0) = k * (2 * Real.pi) := fun u hu => by
    obtain ⟨j, hj⟩ := exists_int_of_positive (hne u hu 0 hm0) (h0 u hu) (hθe u hu 0 hm0).1
    obtain ⟨k, hk⟩ := exists_int_of_positive (hne u hu 1 hm1) (h1 u hu) (hθe u hu 1 hm1).1
    exact ⟨k - j, by rw [hj, hk]; push_cast; ring⟩
  have hcos : ∀ u, Real.cos (θ (cl u, 1) - θ (cl u, 0)) = 1 := fun u => by
    obtain ⟨k, hk⟩ := hint (cl u) (Subtype.coe_prop _)
    rw [hk, Real.cos_int_mul_two_pi]
  have econst := Lasagna.eq_of_cos_eq_one (φ := fun u => θ (cl u, 1) - θ (cl u, 0))
    (by fun_prop) hcos 0 1
  simp only [cl, projIcc_left, projIcc_right] at econst
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, θ (u, 1) - θ (u, 0) = k * (2 * Real.pi) →
      IsTurnNumber (Z u) k := fun u hu k hk => by
    obtain ⟨j, hj⟩ := exists_int_of_positive (hne u hu 0 hm0) (h0 u hu) (hθe u hu 0 hm0).1
    refine ⟨fun t => θ (u, t) - θ (u, 0), by fun_prop, sub_self _, hk,
      fun t ht => ⟨hne u hu t ht, eq_norm_mul_exp ?_⟩⟩
    simp only [hj, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    exact hθe u hu t ht
  obtain ⟨k, hk⟩ := hint 0 hm0
  obtain rfl := h.unique (key 0 hm0 k hk)
  exact key 1 hm1 m (econst ▸ hk)

end IsTurnNumber

end FieldTheoryResults.SurgeryHQFT.Exact

end

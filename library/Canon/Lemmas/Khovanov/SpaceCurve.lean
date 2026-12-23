import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Two closed curves in space: the round circles and the kink

The curves of the first test diagrams of links, with the facts that make them plane diagrams,
stated for the bare maps `ℝ → (ℝ × ℝ) × ℝ` (a point of the plane and a height).  They are kept
apart from the structure of a plane diagram, so that the tests of a definition of plane diagrams
can build the diagrams from them.

* `Khovanov.SpaceCurve.circle ρ z`: the round circle of radius `ρ` about the origin, at height
  `z`, run counterclockwise once over each unit interval.  Its projection to the plane is
  injective on a period, circles of different radii do not meet, and its velocity is
  `2πρ (-sin 2πt, cos 2πt)`.
* `Khovanov.SpaceCurve.kink c`: the figure eight `t ↦ (sin 2πt cos 2πt, sin 2πt)` lifted to the
  height `c cos 2πt`.  Its projection has one double point, the origin, at the parameters `0`
  and `1/2` (up to periods), where the heights are `c` and `-c` and the two branches cross
  transversally.
-/

open Real Set

open scoped ContDiff

namespace Khovanov.SpaceCurve

/-- Two angles `2πs` and `2πt` with the same cosine and the same sine differ by a whole number
of turns. -/
theorem exists_int_of_cos_sin {s t : ℝ} (hc : cos (2 * π * s) = cos (2 * π * t))
    (hs : sin (2 * π * s) = sin (2 * π * t)) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc.symm hs.symm)
  refine ⟨k, ?_⟩
  have h : 2 * π * (t - s - k) = 0 := by linear_combination hk
  have h' := (mul_eq_zero.1 h).resolve_left (by positivity)
  linarith

/-- The derivative of the angle `t ↦ 2πt`. -/
theorem hasDerivAt_angle (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * π)

/-! ### Round circles -/

/-- The round circle of radius `ρ` about the origin of the plane, at height `z`:
`t ↦ ((ρ cos 2πt, ρ sin 2πt), z)`. -/
noncomputable def circle (ρ z t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((ρ * cos (2 * π * t), ρ * sin (2 * π * t)), z)

theorem contDiff_circle (ρ z : ℝ) : ContDiff ℝ ∞ (circle ρ z) := by
  unfold circle
  fun_prop

theorem circle_periodic (ρ z : ℝ) : Function.Periodic (circle ρ z) 1 := fun t => by
  simp only [circle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem circle_add_int (ρ z t : ℝ) (k : ℤ) : circle ρ z (t + k) = circle ρ z t := by
  simpa using (circle_periodic ρ z).int_mul k t

/-- The velocity of the projected circle is `2πρ (-sin 2πt, cos 2πt)`: the circle runs
counterclockwise. -/
theorem hasDerivAt_circle (ρ z t : ℝ) : HasDerivAt (fun t => (circle ρ z t).1)
    (-(2 * π * ρ) * sin (2 * π * t), 2 * π * ρ * cos (2 * π * t)) t := by
  have h : HasDerivAt (fun t => (circle ρ z t).1)
      (ρ * (-sin (2 * π * t) * (2 * π)), ρ * (cos (2 * π * t) * (2 * π))) t :=
    ((hasDerivAt_angle t).cos.const_mul ρ).prodMk ((hasDerivAt_angle t).sin.const_mul ρ)
  exact h.congr_deriv (by ext <;> simp only <;> ring)

theorem deriv_circle (ρ z t : ℝ) : deriv (fun t => (circle ρ z t).1) t =
    (-(2 * π * ρ) * sin (2 * π * t), 2 * π * ρ * cos (2 * π * t)) :=
  (hasDerivAt_circle ρ z t).deriv

theorem deriv_circle_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (z t : ℝ) :
    deriv (fun t => (circle ρ z t).1) t ≠ 0 := by
  rw [deriv_circle]
  intro h
  have hk : 2 * π * ρ ≠ 0 := mul_ne_zero (by positivity) hρ
  have h1 : sin (2 * π * t) = 0 := by
    have e : -(2 * π * ρ) * sin (2 * π * t) = 0 := congrArg Prod.fst h
    exact (mul_eq_zero.1 e).resolve_left (neg_ne_zero.2 hk)
  have h2 : cos (2 * π * t) = 0 := by
    have e : 2 * π * ρ * cos (2 * π * t) = 0 := congrArg Prod.snd h
    exact (mul_eq_zero.1 e).resolve_left hk
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [h1, h2] at this
  norm_num at this

/-- Two round circles about the origin that meet in the plane have the same radius, and the
parameters of a common point differ by a whole number. -/
theorem circle_fst_eq {ρ ρ' z z' s t : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : (circle ρ z s).1 = (circle ρ' z' t).1) : ρ = ρ' ∧ ∃ k : ℤ, t = s + k := by
  have h1 : ρ * cos (2 * π * s) = ρ' * cos (2 * π * t) := congrArg Prod.fst h
  have h2 : ρ * sin (2 * π * s) = ρ' * sin (2 * π * t) := congrArg Prod.snd h
  have e : ρ ^ 2 = ρ' ^ 2 := by
    linear_combination (ρ * cos (2 * π * s) + ρ' * cos (2 * π * t)) * h1 +
      (ρ * sin (2 * π * s) + ρ' * sin (2 * π * t)) * h2 -
      ρ ^ 2 * sin_sq_add_cos_sq (2 * π * s) + ρ' ^ 2 * sin_sq_add_cos_sq (2 * π * t)
  obtain rfl : ρ = ρ' := (sq_eq_sq₀ hρ.le hρ'.le).1 e
  exact ⟨rfl, exists_int_of_cos_sin (mul_left_cancel₀ hρ.ne' h1) (mul_left_cancel₀ hρ.ne' h2)⟩

theorem circle_zero (ρ z : ℝ) : circle ρ z 0 = ((ρ, 0), z) := by
  simp [circle]

theorem circle_quarter (ρ z : ℝ) : circle ρ z (1 / 4) = ((0, ρ), z) := by
  have h : 2 * π * (1 / 4) = π / 2 := by ring
  rw [circle, h, cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one]

theorem circle_half (ρ z : ℝ) : circle ρ z (1 / 2) = ((-ρ, 0), z) := by
  have h : 2 * π * (1 / 2) = π := by ring
  rw [circle, h, cos_pi, sin_pi, mul_zero, mul_neg, mul_one]

theorem circle_neg_quarter (ρ z : ℝ) : circle ρ z (-(1 / 4)) = ((0, -ρ), z) := by
  have h : 2 * π * (-(1 / 4)) = -(π / 2) := by ring
  rw [circle, h, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, mul_zero, mul_neg, mul_one]

/-- The projection of the round circle is the circle `x² + y² = ρ²` of the plane. -/
theorem range_circle_fst {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    (range fun t => (circle ρ z t).1) = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ρ ^ 2} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    show (ρ * cos (2 * π * t)) ^ 2 + (ρ * sin (2 * π * t)) ^ 2 = ρ ^ 2
    linear_combination ρ ^ 2 * sin_sq_add_cos_sq (2 * π * t)
  · intro hp
    have hp' : p.1 ^ 2 + p.2 ^ 2 = ρ ^ 2 := hp
    set w : ℂ := ⟨p.1 / ρ, p.2 / ρ⟩ with hw
    have hn : ‖w‖ = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq, div_pow, div_pow, ← add_div, hp',
          div_self (pow_ne_zero 2 hρ.ne')]
      nlinarith [norm_nonneg w]
    have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
    refine ⟨Complex.arg w / (2 * π), ?_⟩
    have ha : 2 * π * (Complex.arg w / (2 * π)) = Complex.arg w := by field_simp
    have hc : cos (Complex.arg w) = p.1 / ρ := by rw [Complex.cos_arg hw0, hn, div_one]
    have hs : sin (Complex.arg w) = p.2 / ρ := by rw [Complex.sin_arg, hn, div_one]
    show (ρ * cos (2 * π * (Complex.arg w / (2 * π))), ρ * sin (2 * π * (Complex.arg w / (2 * π)))) = p
    rw [ha, hc, hs, mul_div_cancel₀ _ hρ.ne', mul_div_cancel₀ _ hρ.ne']

/-- Within a quarter turn of the parameter `0`, the unit circle stays in the open square with
centre `(1, 0)` and half side `1`. -/
theorem circle_mem_ball {t : ℝ} (ht : |t| < 1 / 4) (z : ℝ) :
    (circle 1 z t).1 ∈ Metric.ball ((1 : ℝ), (0 : ℝ)) 1 := by
  have h1 : -(π / 2) < 2 * π * t := by nlinarith [pi_pos, (abs_lt.1 ht).1]
  have h2 : 2 * π * t < π / 2 := by nlinarith [pi_pos, (abs_lt.1 ht).2]
  have hc : 0 < cos (2 * π * t) := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hs : sin (2 * π * t) ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq (2 * π * t)]
  have hc1 : cos (2 * π * t) ≤ 1 := cos_le_one _
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  simp only [circle, one_mul, sub_zero]
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by nlinarith, by nlinarith⟩⟩

/-! ### Families of concentric circles -/

section Family

variable {n : ℕ} {r z : Fin n → ℝ}

/-- In a family of concentric circles of different radii, two parameters over one point of the
plane give the same point of space. -/
theorem circles_eq_of_fst_eq (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) {i j : Fin n}
    {s t : ℝ} (h : (circle (r i) (z i) s).1 = (circle (r j) (z j) t).1) :
    circle (r i) (z i) s = circle (r j) (z j) t := by
  obtain ⟨e, k, rfl⟩ := circle_fst_eq (hr i) (hr j) h
  obtain rfl := hinj e
  rw [circle_add_int]

theorem circles_eq (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) (i j : Fin n) (s t : ℝ)
    (h : circle (r i) (z i) s = circle (r j) (z j) t) : i = j ∧ ∃ k : ℤ, t = s + k :=
  let ⟨e, k⟩ := circle_fst_eq (hr i) (hr j) (congrArg Prod.fst h)
  ⟨hinj e, k⟩

theorem circles_no_triple (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) (i j k : Fin n)
    (s t u : ℝ) (h : (circle (r i) (z i) s).1 = (circle (r j) (z j) t).1)
    (_ : (circle (r i) (z i) s).1 = (circle (r k) (z k) u).1) :
    circle (r i) (z i) s = circle (r j) (z j) t ∨ circle (r i) (z i) s = circle (r k) (z k) u ∨
      circle (r j) (z j) t = circle (r k) (z k) u :=
  Or.inl (circles_eq_of_fst_eq hr hinj h)

theorem circles_transverse (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) (i j : Fin n)
    (s t : ℝ) (h : (circle (r i) (z i) s).1 = (circle (r j) (z j) t).1)
    (hne : circle (r i) (z i) s ≠ circle (r j) (z j) t) :
    (deriv (fun t => (circle (r i) (z i) t).1) s).1 *
        (deriv (fun t => (circle (r j) (z j) t).1) t).2 -
      (deriv (fun t => (circle (r i) (z i) t).1) s).2 *
        (deriv (fun t => (circle (r j) (z j) t).1) t).1 ≠ 0 :=
  (hne (circles_eq_of_fst_eq hr hinj h)).elim

theorem circles_finite (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) :
    {x | ∃ i j s t, (circle (r i) (z i) s).1 = x ∧ (circle (r j) (z j) t).1 = x ∧
      circle (r i) (z i) s ≠ circle (r j) (z j) t}.Finite :=
  Set.finite_empty.subset fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (circles_eq_of_fst_eq hr hinj (hs.trans ht.symm))

end Family

/-! ### The kink -/

/-- The kink with height factor `c`: the figure eight `t ↦ (sin 2πt cos 2πt, sin 2πt)` of the
plane, lifted to the height `c cos 2πt`. -/
noncomputable def kink (c t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((sin (2 * π * t) * cos (2 * π * t), sin (2 * π * t)), c * cos (2 * π * t))

theorem contDiff_kink (c : ℝ) : ContDiff ℝ ∞ (kink c) := by
  unfold kink
  fun_prop

theorem kink_periodic (c : ℝ) : Function.Periodic (kink c) 1 := fun t => by
  simp only [kink, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem kink_zero (c : ℝ) : kink c 0 = ((0, 0), c) := by
  simp [kink]

theorem kink_half (c : ℝ) : kink c (1 / 2) = ((0, 0), -c) := by
  have h : 2 * π * (1 / 2) = π := by ring
  rw [kink, h, cos_pi, sin_pi, zero_mul, mul_neg, mul_one]

/-- The velocity of the projected kink is `2π (cos² 2πt - sin² 2πt, cos 2πt)`. -/
theorem hasDerivAt_kink (c t : ℝ) : HasDerivAt (fun t => (kink c t).1)
    (2 * π * (cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2), 2 * π * cos (2 * π * t)) t := by
  have h : HasDerivAt (fun t => (kink c t).1) (cos (2 * π * t) * (2 * π) * cos (2 * π * t) +
      sin (2 * π * t) * (-sin (2 * π * t) * (2 * π)), cos (2 * π * t) * (2 * π)) t :=
    ((hasDerivAt_angle t).sin.mul (hasDerivAt_angle t).cos).prodMk (hasDerivAt_angle t).sin
  exact h.congr_deriv (by ext <;> simp only <;> ring)

theorem deriv_kink (c t : ℝ) : deriv (fun t => (kink c t).1) t =
    (2 * π * (cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2), 2 * π * cos (2 * π * t)) :=
  (hasDerivAt_kink c t).deriv

theorem deriv_kink_ne_zero (c t : ℝ) : deriv (fun t => (kink c t).1) t ≠ 0 := by
  rw [deriv_kink]
  intro h
  have h1 : 2 * π * (cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2) = 0 := congrArg Prod.fst h
  have h2 : 2 * π * cos (2 * π * t) = 0 := congrArg Prod.snd h
  have hc : cos (2 * π * t) = 0 := (mul_eq_zero.1 h2).resolve_left (by positivity)
  have hs := sin_sq_add_cos_sq (2 * π * t)
  rw [hc] at h1 hs
  nlinarith [pi_pos]

theorem kink_eq {c : ℝ} (hc : c ≠ 0) {s t : ℝ} (h : kink c s = kink c t) : ∃ k : ℤ, t = s + k :=
  exists_int_of_cos_sin (mul_left_cancel₀ hc (congrArg Prod.snd h))
    (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h)

/-- Two different points of the kink over one point of the plane lie at the angles `0` and `π`:
the only double point of the figure eight is the origin. -/
theorem kink_double {c s t : ℝ} (h : (kink c s).1 = (kink c t).1) (hne : kink c s ≠ kink c t) :
    sin (2 * π * s) = 0 ∧ sin (2 * π * t) = 0 ∧ cos (2 * π * t) = -cos (2 * π * s) ∧
      (cos (2 * π * s) = 1 ∨ cos (2 * π * s) = -1) := by
  have h1 : sin (2 * π * s) * cos (2 * π * s) = sin (2 * π * t) * cos (2 * π * t) :=
    congrArg Prod.fst h
  have h2 : sin (2 * π * s) = sin (2 * π * t) := congrArg Prod.snd h
  have hct : cos (2 * π * t) ≠ cos (2 * π * s) := fun e => hne (by simp only [kink, h2, e])
  have hs0 : sin (2 * π * s) = 0 := by
    by_contra h0
    rw [← h2] at h1
    exact hct (mul_left_cancel₀ h0 h1).symm
  have hcs := sin_sq_add_cos_sq (2 * π * s)
  have hct' := sin_sq_add_cos_sq (2 * π * t)
  rw [hs0] at hcs
  rw [← h2, hs0] at hct'
  refine ⟨hs0, h2 ▸ hs0, ?_, ?_⟩
  · have e : (cos (2 * π * t) - cos (2 * π * s)) * (cos (2 * π * t) + cos (2 * π * s)) = 0 := by
      nlinarith
    rcases mul_eq_zero.1 e with e | e
    · exact (hct (sub_eq_zero.1 e)).elim
    · linarith
  · have e : (cos (2 * π * s) - 1) * (cos (2 * π * s) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 e with e | e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

theorem kink_no_triple {c s t u : ℝ} (h : (kink c s).1 = (kink c t).1)
    (h' : (kink c s).1 = (kink c u).1) :
    kink c s = kink c t ∨ kink c s = kink c u ∨ kink c t = kink c u := by
  by_contra hn
  push Not at hn
  obtain ⟨-, ht0, ht, -⟩ := kink_double h hn.1
  obtain ⟨-, hu0, hu, -⟩ := kink_double h' hn.2.1
  exact hn.2.2 (by simp only [kink, ht, hu, ht0, hu0])

theorem kink_transverse {c s t : ℝ} (h : (kink c s).1 = (kink c t).1) (hne : kink c s ≠ kink c t) :
    (deriv (fun t => (kink c t).1) s).1 * (deriv (fun t => (kink c t).1) t).2 -
      (deriv (fun t => (kink c t).1) s).2 * (deriv (fun t => (kink c t).1) t).1 ≠ 0 := by
  obtain ⟨hs0, ht0, hct, hcs⟩ := kink_double h hne
  rw [deriv_kink, deriv_kink, hs0, ht0, hct]
  rcases hcs with hc1 | hc1 <;> rw [hc1]
  · exact ne_of_lt (by nlinarith [pi_pos])
  · exact ne_of_gt (by nlinarith [pi_pos])

/-- The double points of the kink: the origin only. -/
theorem kink_crossings {c : ℝ} (hc : c ≠ 0) :
    {x | ∃ s t, (kink c s).1 = x ∧ (kink c t).1 = x ∧ kink c s ≠ kink c t} = {((0 : ℝ), (0 : ℝ))} := by
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, hne⟩
    obtain ⟨hs0, -, -, -⟩ := kink_double (hs.trans ht.symm) hne
    rw [← hs]
    simp only [kink, hs0, zero_mul, mem_singleton_iff]
  · rintro rfl
    refine ⟨0, 1 / 2, by rw [kink_zero], by rw [kink_half], ?_⟩
    rw [kink_zero, kink_half]
    intro h
    have h' : c = -c := congrArg Prod.snd h
    exact hc (by linarith)

end Khovanov.SpaceCurve

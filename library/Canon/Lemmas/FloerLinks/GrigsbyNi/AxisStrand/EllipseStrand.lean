/-
A strand for the axis of the lifted slots of a resting closed braid.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.StaticLoop

/-!
# An elliptic strand round the lifted slots

Over the resting loop of a closed braid on `m` strands, lifted to the height `m + 2` outside the
distance `a` near the full turns, a flat ellipse winds once round the axis with increasing angle.
It meets no strand, however flat it is.

## Main definitions and results

* `FloerLinks.GrigsbyNi.ellipseCurve`: the family of ellipses.
* `FloerLinks.GrigsbyNi.ellipseRadius`, `ellipseHeight`: the ellipse as a strand.
* `FloerLinks.GrigsbyNi.ellipse_ne_strand`: the ellipses avoid the lifted strands.
* `FloerLinks.GrigsbyNi.isConfLoop_withEllipse`: the loop of all strands.
-/

noncomputable section

open Braid Braid.ClosedBraid Real
open scoped ContDiff

namespace FloerLinks.GrigsbyNi

/-- The length that turns the direction `(e cos θ, sin θ)` into a unit vector. -/
def ellipseNorm (e θ : ℝ) : ℝ := √(e ^ 2 * cos θ ^ 2 + sin θ ^ 2)

/-- The half axis of the flat ellipse, against the large one. -/
def flatness (m : ℕ) (θ₀ : ℝ) : ℝ := sin (θ₀ / 2) / (2 * ((m : ℝ) + 1))

/-- The ellipses of half axes `m + 1` and `η (m + 1)` in planes through a horizontal line at the
height `m + 2`, run through with the speed belonging to `e`. -/
def ellipseCurve (m : ℕ) (e η θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((m : ℝ) + 1) * (e * cos θ / ellipseNorm e θ),
    η * ((m : ℝ) + 1) * (sin θ / ellipseNorm e θ),
    (m : ℝ) + 2 - ((m : ℝ) + 1) * (sin θ / ellipseNorm e θ)]

variable {m : ℕ}

/-- The radius of the ellipse at an angle. -/
def ellipseRadius (m : ℕ) (θ₀ θ : ℝ) : ℝ :=
  flatness m θ₀ * ((m : ℝ) + 1) / ellipseNorm (flatness m θ₀) θ

/-- The height of the ellipse at an angle. -/
def ellipseHeight (m : ℕ) (θ₀ θ : ℝ) : ℝ :=
  (m : ℝ) + 2 - ((m : ℝ) + 1) * (sin θ / ellipseNorm (flatness m θ₀) θ)

variable {e η θ₀ θ : ℝ}

/-- The length is positive. -/
theorem ellipseNorm_pos (he : e ≠ 0) : 0 < ellipseNorm e θ := by
  refine sqrt_pos.2 ?_
  rcases eq_or_ne (cos θ) 0 with h | h
  · have := sin_sq_add_cos_sq θ
    rw [h] at this ⊢
    nlinarith
  · have := mul_pos (pow_two_pos_of_ne_zero he) (pow_two_pos_of_ne_zero h)
    linarith [sq_nonneg (sin θ)]

/-- The square of the length. -/
theorem ellipseNorm_sq : ellipseNorm e θ ^ 2 = e ^ 2 * cos θ ^ 2 + sin θ ^ 2 :=
  sq_sqrt (by positivity)

/-- The length is at least the sine. -/
theorem abs_sin_le_ellipseNorm : |sin θ| ≤ ellipseNorm e θ :=
  abs_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg (cos θ))])

/-- The direction is a unit vector. -/
theorem ellipse_unit (he : e ≠ 0) :
    (e * cos θ / ellipseNorm e θ) ^ 2 + (sin θ / ellipseNorm e θ) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, mul_pow, ← ellipseNorm_sq,
    div_self (pow_ne_zero 2 (ellipseNorm_pos he).ne')]

/-- The length depends smoothly on both arguments. -/
theorem contDiff_ellipseNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fe ft : E → ℝ} (he : ContDiff ℝ ∞ fe) (ht : ContDiff ℝ ∞ ft) (h : ∀ v, fe v ≠ 0) :
    ContDiff ℝ ∞ fun v => ellipseNorm (fe v) (ft v) := by
  refine ContDiff.sqrt (by fun_prop) fun v => ?_
  have := pow_pos (ellipseNorm_pos (θ := ft v) (h v)) 2
  rw [ellipseNorm_sq] at this
  exact this.ne'

/-- The half axis is positive. -/
theorem flatness_pos (hθ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) : 0 < flatness m θ₀ :=
  div_pos (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_gt_three]))
    (by positivity)

/-- The half axis times the large one. -/
theorem flatness_mul : flatness m θ₀ * ((m : ℝ) + 1) = sin (θ₀ / 2) / 2 := by
  rw [flatness]
  field_simp

/-- The flat ellipse is a strand. -/
theorem cyl_ellipse :
    cyl (ellipseRadius m θ₀ θ, ellipseHeight m θ₀ θ) θ =
      ellipseCurve m (flatness m θ₀) (flatness m θ₀) θ := by
  ext i
  fin_cases i <;>
    simp [cyl, ellipseRadius, ellipseHeight, ellipseCurve] <;> ring

/-- The angles of `[θ₀ / 2, 2π - θ₀ / 2]` have sine of absolute value at least that of `θ₀ / 2`,
unless their cosine is below minus one half. -/
theorem sin_half_le_abs_sin (hθ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) (h₁ : cos θ ≤ cos (θ₀ / 2))
    (h₂ : -(1 / 2) ≤ cos θ) : sin (θ₀ / 2) ≤ |sin θ| := by
  have hc : 1 / 2 ≤ cos (θ₀ / 2) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [pi_pos])
      (by linarith [hθ.2, pi_gt_three])
  refine (le_abs_self _).trans (sq_le_sq.1 ?_)
  rw [sin_sq, sin_sq]
  nlinarith

/-- The positivity of the cosine of the resting angle. -/
theorem cos_rest_nonneg (hθ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ cos θ₀ :=
  cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_gt_three]⟩

/-- The lift is trivial where the cosine is at most that of the resting angle. -/
theorem liftHeight_of_le {a D : ℝ} {r z : Fin m → ℝ → ℝ} (hθ : θ₀ ∈ Set.Ioc (0 : ℝ) 1)
    (h : cos θ ≤ cos θ₀) (k : Fin m) : liftHeight a D θ₀ r z k θ = z k θ := by
  have hle : cos θ₀ ≤ cos (θ₀ / 2) := cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1])
    (by linarith [hθ.2, pi_gt_three]) (by linarith [hθ.1])
  rw [liftHeight, plateau_of_le hle h, zero_mul, mul_zero, add_zero]

/-- The lifted height of a slot outside, in the middle of the rest. -/
theorem liftHeight_of_ge {a D : ℝ} {r z : Fin m → ℝ → ℝ} (hθ : θ₀ ∈ Set.Ioc (0 : ℝ) 1)
    (h : cos (θ₀ / 2) ≤ cos θ) (k : Fin m) :
    liftHeight a D θ₀ r z k θ = z k θ + D * liftLevel a (r k θ) := by
  have hlt : cos θ₀ < cos (θ₀ / 2) := cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ.1])
    (by linarith [hθ.2, pi_gt_three]) (by linarith [hθ.1])
  rw [liftHeight, plateau_of_ge hlt h, one_mul]

/-- In a slot the share of the lift is none or all. -/
theorem liftLevel_slot {n : ℕ} (j : Fin m) :
    liftLevel ((m : ℝ) - n + 1 / 2) ((m : ℝ) - (j : ℕ)) = if (j : ℕ) < n then 1 else 0 := by
  split_ifs with h
  · have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact liftLevel_of_ge (by linarith)
  · have : (n : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 h
    exact liftLevel_of_le (by linarith)

/-- The lifted loop. -/
theorem IsRestingLoop.isConfLoop_liftHeight {σ : Equiv.Perm (Fin m)} {r z : Fin m → ℝ → ℝ}
    (h : IsRestingLoop σ θ₀ r z) (a D : ℝ) : IsConfLoop σ r (liftHeight a D θ₀ r z) where
  contDiff_r := h.conf.contDiff_r
  contDiff_z k := (h.conf.contDiff_z k).add (contDiff_const.mul
    ((contDiff_plateau _ _).mul ((contDiff_liftLevel a).comp (h.conf.contDiff_r k))))
  pos := h.conf.pos
  inj θ k l hr hz := h.conf.inj θ k l hr (by simpa [liftHeight, hr] using hz)
  shift_r := h.conf.shift_r
  shift_z k θ := by simp only [liftHeight, h.conf.shift_r, h.conf.shift_z, plateau_add_two_pi]

variable {n : ℕ} {σ : Equiv.Perm (Fin m)} {r z : Fin m → ℝ → ℝ}

/-- **The ellipses avoid the lifted strands.** -/
theorem ellipse_ne_strand (h : IsRestingLoop σ θ₀ r z) (hη : η ∈ Set.Icc 0 (flatness m θ₀))
    {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (k : Fin m) (θ : ℝ) :
    (!₂[((m : ℝ) + 1) * u, η * ((m : ℝ) + 1) * v, (m : ℝ) + 2 - ((m : ℝ) + 1) * v] :
        EuclideanSpace ℝ (Fin 3)) ≠
      cyl (r k θ, liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z k θ) θ := by
  intro he
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) he
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) he
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) he
  simp only [cyl_apply_zero, cyl_apply_one, cyl_apply_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hv : |v| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hr1 := h.one_le k θ
  have hr2 := h.le_nat k θ
  by_cases hθ : cos θ ≤ cos θ₀
  · rw [liftHeight_of_le h.angle hθ] at h2
    have := (abs_le.1 (h.abs_le k θ)).2
    nlinarith
  rw [not_le] at hθ
  by_cases hθ' : cos (θ₀ / 2) ≤ cos θ
  · rw [liftHeight_of_ge h.angle hθ'] at h2
    obtain ⟨j, hj, hz⟩ := h.exists_slot k hθ.le
    rw [hz, hj, liftLevel_slot] at h2
    split_ifs at h2 with hjn
    · have hv0 : v = 0 := mul_left_cancel₀ (show ((m : ℝ) + 1) ≠ 0 by positivity) (by linarith)
      subst hv0
      simp only [mul_zero] at h1
      have hs : sin θ = 0 := (mul_eq_zero.1 h1.symm).resolve_left (by linarith)
      have hu : u = 1 ∨ u = -1 := sq_eq_one_iff.1 (by simpa using huv)
      rcases sin_eq_zero_iff_cos_eq.1 hs with hc | hc <;> rw [hc] at h0 <;>
        rcases hu with rfl | rfl <;> linarith
    · nlinarith
  · rw [not_le] at hθ'
    have hs := sin_half_le_abs_sin h.angle hθ'.le (by linarith [cos_rest_nonneg h.angle])
    have hs0 : 0 < sin (θ₀ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [h.angle.1])
      (by linarith [h.angle.2, pi_gt_three])
    have habs : r k θ * |sin θ| ≤ flatness m θ₀ * ((m : ℝ) + 1) := by
      rw [← abs_of_pos (lt_of_lt_of_le one_pos hr1), ← abs_mul, ← h1, abs_mul, abs_mul,
        abs_of_nonneg hη.1, abs_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
      calc η * ((m : ℝ) + 1) * |v| ≤ η * ((m : ℝ) + 1) * 1 :=
            mul_le_mul_of_nonneg_left hv (mul_nonneg hη.1 (by positivity))
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hη.2 (by positivity)
    rw [flatness_mul] at habs
    nlinarith

/-- The radii of all strands: the ellipse is `none`. -/
def withEllipseRadius (m : ℕ) (θ₀ : ℝ) (r : Fin m → ℝ → ℝ) : Option (Fin m) → ℝ → ℝ
  | none => ellipseRadius m θ₀
  | some k => r k

/-- The heights of all strands: the ellipse is `none`. -/
def withEllipseHeight (m n : ℕ) (θ₀ : ℝ) (r z : Fin m → ℝ → ℝ) : Option (Fin m) → ℝ → ℝ
  | none => ellipseHeight m θ₀
  | some k => liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z k

/-- The radius of the ellipse is smooth. -/
theorem contDiff_ellipseRadius (hθ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (ellipseRadius m θ₀) :=
  contDiff_const.div (contDiff_ellipseNorm contDiff_const contDiff_id
    fun _ => (flatness_pos hθ).ne') fun _ => (ellipseNorm_pos (flatness_pos hθ).ne').ne'

/-- The height of the ellipse is smooth. -/
theorem contDiff_ellipseHeight (hθ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (ellipseHeight m θ₀) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_sin.div
    (contDiff_ellipseNorm contDiff_const contDiff_id fun _ => (flatness_pos hθ).ne')
    fun _ => (ellipseNorm_pos (flatness_pos hθ).ne').ne'))

/-- The radius of the ellipse is positive. -/
theorem ellipseRadius_pos (hθ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) : 0 < ellipseRadius m θ₀ θ :=
  div_pos (mul_pos (flatness_pos hθ) (by positivity)) (ellipseNorm_pos (flatness_pos hθ).ne')

/-- The ellipse is periodic. -/
theorem ellipse_add_two_pi : ellipseRadius m θ₀ (θ + 2 * π) = ellipseRadius m θ₀ θ ∧
    ellipseHeight m θ₀ (θ + 2 * π) = ellipseHeight m θ₀ θ := by
  simp [ellipseRadius, ellipseHeight, ellipseNorm]

/-- The strand of the ellipse meets no lifted strand at its angle. -/
theorem ellipse_apart (h : IsRestingLoop σ θ₀ r z) (k : Fin m) (θ : ℝ)
    (hr : ellipseRadius m θ₀ θ = r k θ) :
    ellipseHeight m θ₀ θ ≠ liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z k θ := fun hz =>
  ellipse_ne_strand (n := n) h ⟨(flatness_pos h.angle).le, le_rfl⟩
    (ellipse_unit (θ := θ) (flatness_pos (m := m) h.angle).ne') k θ
    (by rw [← hr, ← hz, cyl_ellipse]; rfl)

/-- **All strands together form a loop of configurations.** -/
theorem isConfLoop_withEllipse (h : IsRestingLoop σ θ₀ r z) :
    IsConfLoop (Equiv.optionCongr σ) (withEllipseRadius m θ₀ r)
      (withEllipseHeight m n θ₀ r z) where
  contDiff_r
    | none => contDiff_ellipseRadius h.angle
    | some k => h.conf.contDiff_r k
  contDiff_z
    | none => contDiff_ellipseHeight h.angle
    | some k => (h.isConfLoop_liftHeight _ _).contDiff_z k
  pos
    | none, _ => ellipseRadius_pos h.angle
    | some k, θ => h.conf.pos k θ
  inj θ a b hr hz := by
    rcases a with - | a <;> rcases b with - | b
    · rfl
    · exact absurd hz (ellipse_apart h b θ hr)
    · exact absurd hz.symm (ellipse_apart h a θ hr.symm)
    · exact congrArg some ((h.isConfLoop_liftHeight _ _).inj θ a b hr hz)
  shift_r
    | none, _ => ellipse_add_two_pi.1
    | some k, θ => h.conf.shift_r k θ
  shift_z
    | none, _ => ellipse_add_two_pi.2
    | some k, θ => (h.isConfLoop_liftHeight _ _).shift_z k θ

end FloerLinks.GrigsbyNi

/-
Cone charts unrolled onto the cone of infinite angle.
-/
import Canon.Lemmas.Hyperbolic.ConeHolonomy
import Canon.Lemmas.Hyperbolic.InfiniteCone.Punctured

/-!
# Cone charts unrolled

About a singular point of a cone manifold a ball is the quotient of a ball of the cone of infinite
angle about an axis point by the rotations through the multiples of the cone angle.

## Main definitions

* `Hyperbolic.Branched.AxisChart`, the quotient map, with `exists_axisChart`.
-/

open Real Set Metric Filter Topology

noncomputable section

namespace Hyperbolic

open ConeModel InfiniteCone

/-- For angles differing by at most half the cone angle, the angle of the model cone is the gap
of the cone of infinite angle. -/
theorem angle_conePolar_eq_gap {α : ℝ} (hα : 0 < α) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {θ θ' : ℝ} (h : |θ - θ'| ≤ α / 2) (ζ ζ' : ℝ) :
    angle α (conePolar α r θ ζ).1 (conePolar α r' θ' ζ').1 = gap θ θ' := by
  have hφ : |2 * π * (θ - θ') / α| ≤ π := by
    rw [abs_div, abs_mul, abs_of_pos hα, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      div_le_iff₀ hα]
    nlinarith [pi_pos]
  have hprod : (conePolar α r θ ζ).1 * starRingEnd ℂ (conePolar α r' θ' ζ').1 =
      ((r * r' : ℝ) : ℂ) * Complex.exp (((2 * π * (θ - θ') / α : ℝ) : ℂ) * Complex.I) := by
    simp only [conePolar, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [angle, hprod, abs_arg_ofReal_mul_exp (mul_pos hr hr') hφ, abs_div, abs_mul, abs_of_pos hα,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π), gap]
  congr 1
  have := pi_pos
  field_simp

/-- In polar coordinates the distance of the model cone is that of the cone of infinite angle, for
angles differing by at most half the cone angle or a point on the axis. -/
theorem rawDist_conePolar_eq_dist {α : ℝ} (hα : 0 < α) {p q : InfiniteCone}
    (h : p.rad = 0 ∨ q.rad = 0 ∨ |p.ang - q.ang| ≤ α / 2) (c : ℝ) :
    rawDist α (conePolar α p.rad p.ang (c + p.height)) (conePolar α q.rad q.ang (c + q.height)) =
      dist p q := by
  rw [rawDist, InfiniteCone.dist_def]
  congr 1
  simp only [ConeModel.coshDist, InfiniteCone.coshDist, norm_conePolar_fst α p.rad_nonneg,
    norm_conePolar_fst α q.rad_nonneg, conePolar_snd, add_sub_add_left_eq_sub]
  by_cases h0 : p.rad = 0
  · simp [cylCosh, h0]
  by_cases h1 : q.rad = 0
  · simp [cylCosh, h1]
  rw [angle_conePolar_eq_gap hα (lt_of_le_of_ne p.rad_nonneg (Ne.symm h0))
    (lt_of_le_of_ne q.rad_nonneg (Ne.symm h1)) ((h.resolve_left h0).resolve_left h1)]

/-- The angle may be chosen within half a period of any given one. -/
theorem exists_int_abs_sub_le {α : ℝ} (hα : 0 < α) (θ θ₀ : ℝ) :
    ∃ k : ℤ, |θ + k * α - θ₀| ≤ α / 2 := by
  refine ⟨round ((θ₀ - θ) / α), ?_⟩
  have h := abs_sub_round ((θ₀ - θ) / α)
  rw [show θ + round ((θ₀ - θ) / α) * α - θ₀ =
    -(((θ₀ - θ) / α - round ((θ₀ - θ) / α)) * α) by field_simp; ring, abs_neg, abs_mul,
    abs_of_pos hα]
  linarith [mul_le_mul_of_nonneg_right h hα.le]

namespace Branched

/-- A ball about `y` as the quotient of a ball of the cone of infinite angle about `axisPt 0` by
the rotations through the multiples of `angle`, the axis giving the points of `Sing`. -/
structure AxisChart (Y : Type*) [MetricSpace Y] (Sing : Set Y) (y : Y) where
  /-- The cone angle. -/
  angle : ℝ
  /-- The radius of the balls. -/
  radius : ℝ
  /-- The quotient map. -/
  fold : InfiniteCone → Y
  angle_pos : 0 < angle
  radius_pos : 0 < radius
  fold_center : fold (axisPt 0) = y
  fold_shift : ∀ p, fold (shift angle p) = fold p
  mem_sing_iff : ∀ {p}, p ∈ ball (axisPt 0) radius → (fold p ∈ Sing ↔ p.rad = 0)
  dist_fold : ∀ {p q}, p ∈ ball (axisPt 0) radius → q ∈ ball (axisPt 0) radius →
    (p.rad = 0 ∨ q.rad = 0 ∨ |p.ang - q.ang| ≤ angle / 2) → dist (fold p) (fold q) = dist p q
  exists_fold : ∀ {x}, x ∈ ball y radius → ∀ θ : ℝ, ∃ p ∈ ball (axisPt 0) radius,
    fold p = x ∧ (p.rad = 0 ∨ |p.ang - θ| ≤ angle / 2)

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} {y : Y}

/-- A cone chart unrolls. -/
theorem exists_axisChart {α : ℝ} (hα : 0 < α) (hy : y ∈ Sing) (h : HasConeChart Y Sing α y) :
    ∃ C : AxisChart Y Sing y, C.angle = α := by
  classical
  obtain ⟨ε, hε, ψ, hS, hiso, himg⟩ := h
  have hyb := mem_ball_self (x := y) hε
  set ζ₀ := (ψ y).2
  set c : InfiniteCone → ℂ × ℝ := fun p => conePolar α p.rad p.ang (ζ₀ + p.height)
  have hcy : c (axisPt 0) = ψ y :=
    Prod.ext (by simp [c, conePolar, axisPt, (hS y hyb).2 hy]) (by simp [c, axisPt, conePolar, ζ₀])
  have hball : ∀ p, rawDist α (ψ y) (c p) = dist p (axisPt 0) := fun p => by
    rw [← hcy, rawDist_comm]
    exact rawDist_conePolar_eq_dist hα (Or.inr (Or.inl rfl)) ζ₀
  have hex : ∀ p ∈ ball (axisPt 0) ε, ∃ a ∈ ball y ε, ψ a = c p := fun p hp =>
    (himg.symm ▸ (show c p ∈ {v | rawDist α (ψ y) v < ε} by rw [mem_ofPred_eq, hball]; exact hp) :
      c p ∈ ψ '' ball y ε)
  set f : InfiniteCone → Y := fun p =>
    if h : ∃ a ∈ ball y ε, ψ a = c p then h.choose else y with hf
  have hf' : ∀ p ∈ ball (axisPt 0) ε, f p ∈ ball y ε ∧ ψ (f p) = c p := fun p hp => by
    simp only [hf, dif_pos (hex p hp)]
    exact (hex p hp).choose_spec
  have hinj : ∀ a ∈ ball y ε, ∀ b ∈ ball y ε, ψ a = ψ b → a = b := fun a ha b hb hab =>
    dist_eq_zero.1 (by rw [← hiso a ha b hb, hab, rawDist_self])
  have hshift : ∀ p, c (shift α p) = c p := fun p => by
    by_cases h0 : p.rad = 0
    · rw [eq_axisPt h0, shift_axisPt]
    · simp only [c, rad_shift, height_shift, ang_shift h0]
      exact conePolar_add hα.ne' _ _ _
  have ho := mem_ball_self (x := axisPt 0) hε
  refine ⟨⟨α, ε, f, hα, hε, hinj _ (hf' _ ho).1 _ hyb ((hf' _ ho).2.trans hcy), fun p => ?_,
    fun {p} hp => ?_, fun {p q} hp hq h => ?_, fun {x} hx θ => ?_⟩, rfl⟩
  · simp only [hf, hshift]
  · rw [← hS _ (hf' p hp).1, (hf' p hp).2]
    exact conePolar_fst_eq_zero_iff α _ _ _
  · rw [← hiso _ (hf' p hp).1 _ (hf' q hq).1, (hf' p hp).2, (hf' q hq).2]
    exact rawDist_conePolar_eq_dist hα h ζ₀
  · obtain ⟨θ₁, hθ₁⟩ := exists_conePolar_eq hα (ψ x)
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le hα θ₁ θ
    set p := ofPolar ‖(ψ x).1‖ (θ₁ + k * α) ((ψ x).2 - ζ₀) (norm_nonneg _)
    have hcp : c p = ψ x := by
      rw [← hθ₁]
      by_cases h0 : ‖(ψ x).1‖ = 0
      · simp [c, p, ofPolar, h0, conePolar]
      · simp only [c, p, ofPolar, if_neg h0, conePolar, add_sub_cancel]
        rw [show 2 * π * (θ₁ + k * α) / α = 2 * π * θ₁ / α + k * (2 * π) by field_simp]
        push_cast
        rw [add_mul, Complex.exp_add,
          show (k : ℂ) * (2 * π) * Complex.I = k * (2 * π * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hp : p ∈ ball (axisPt 0) ε := by
      rw [mem_ball, ← hball, hcp, hiso y hyb x hx, dist_comm]
      exact hx
    refine ⟨p, hp, hinj _ (hf' p hp).1 _ hx ((hf' p hp).2.trans hcp), ?_⟩
    by_cases h0 : ‖(ψ x).1‖ = 0
    · exact Or.inl h0
    · exact Or.inr (by simpa [p, ofPolar, h0] using hk)

namespace AxisChart

variable (C : AxisChart Y Sing y)

/-- Rotations through integer multiples of the angle do not change the image. -/
theorem fold_shift_int (k : ℤ) (p : InfiniteCone) : C.fold (shift (k * C.angle) p) = C.fold p := by
  have hadd : ∀ a b q, shift a (shift b q) = shift (b + a) q := shiftFun_shiftFun
  induction k with
  | zero => rw [Int.cast_zero, zero_mul, shift_apply, add_zero, ofPolar_rad_ang_height]
  | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← hadd, C.fold_shift, ih]
  | pred k ih =>
    rw [← ih, ← C.fold_shift (shift _ p), hadd]
    congr 3
    push_cast
    ring

/-- The distance to the centre. -/
theorem dist_fold_center {p : InfiniteCone} (hp : p ∈ ball (axisPt 0) C.radius) :
    dist (C.fold p) y = dist p (axisPt 0) := by
  exact (congrArg (dist (C.fold p)) C.fold_center).symm.trans
    (C.dist_fold hp (mem_ball_self C.radius_pos) (Or.inr (Or.inl rfl)))

/-- The fold lands in the ball. -/
theorem fold_mem_ball {p : InfiniteCone} (hp : p ∈ ball (axisPt 0) C.radius) :
    C.fold p ∈ ball y C.radius := by
  rw [mem_ball, C.dist_fold_center hp]
  exact hp

/-- Two points with the same image differ by a rotation through a multiple of the angle. -/
theorem exists_shift_eq {p q : InfiniteCone} (hp : p ∈ ball (axisPt 0) C.radius)
    (hq : q ∈ ball (axisPt 0) C.radius) (h : C.fold p = C.fold q) :
    ∃ k : ℤ, q = shift (k * C.angle) p := by
  obtain ⟨k, hk⟩ := exists_int_abs_sub_le C.angle_pos p.ang q.ang
  refine ⟨k, (dist_eq_zero.1 ?_).symm⟩
  have hp' : shift (k * C.angle) p ∈ ball (axisPt 0) C.radius := by
    rw [mem_ball, dist_shift_axisPt]
    exact hp
  rw [← C.dist_fold hp' hq ?_, C.fold_shift_int, h, dist_self]
  by_cases h0 : p.rad = 0
  · exact Or.inl h0
  · exact Or.inr (Or.inr (by rwa [ang_shift h0]))

/-- The fold is isometric near a point of the punctured ball. -/
theorem exists_ball_dist_fold {p : InfiniteCone} (hp : p ∈ punctured C.radius) :
    ∃ η > 0, ball p η ⊆ punctured C.radius ∧
      ∀ a ∈ ball p η, ∀ b ∈ ball p η, dist (C.fold a) (C.fold b) = dist a b := by
  obtain ⟨η₁, hη₁, h₁⟩ := Metric.isOpen_iff.1 (isOpen_punctured C.radius) p hp
  obtain ⟨η₂, hη₂, h₂⟩ := Metric.continuousAt_iff.1 (continuousAt_ang hp.2.ne') (C.angle / 4)
    (by linarith [C.angle_pos])
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, (ball_subset_ball (min_le_left _ _)).trans h₁,
    fun a ha b hb => C.dist_fold (h₁ ((mem_ball.1 ha).trans_le (min_le_left _ _))).1
      (h₁ ((mem_ball.1 hb).trans_le (min_le_left _ _))).1 (Or.inr (Or.inr ?_))⟩
  have ea := h₂ ((mem_ball.1 ha).trans_le (min_le_right _ _))
  have eb := h₂ ((mem_ball.1 hb).trans_le (min_le_right _ _))
  rw [Real.dist_eq] at ea eb
  linarith [abs_sub_le a.ang p.ang b.ang, abs_sub_comm b.ang p.ang]

/-- Off the axis the fold is continuous. -/
theorem continuousOn_fold : ContinuousOn C.fold (punctured C.radius) := fun p hp => by
  obtain ⟨η, hη, -, h⟩ := C.exists_ball_dist_fold hp
  exact ((LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => by
    rw [h a ha b hb, NNReal.coe_one, one_mul]).continuousOn.continuousAt
      (ball_mem_nhds p hη)).continuousWithinAt

/-- A point near the image of a point lifts to a point as near. -/
theorem exists_fold_near {p : InfiniteCone} (hp : p ∈ ball (axisPt 0) C.radius) {x : Y}
    (hx : x ∈ ball y C.radius) :
    ∃ q ∈ ball (axisPt 0) C.radius, C.fold q = x ∧ dist p q = dist (C.fold p) x := by
  obtain ⟨q, hq, hqx, hq'⟩ := C.exists_fold hx p.ang
  refine ⟨q, hq, hqx, ?_⟩
  rw [← hqx, C.dist_fold hp hq]
  rcases hq' with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by rwa [abs_sub_comm]))

/-- The fold carries the punctured ball onto the ball less the singular points. -/
theorem image_fold_punctured :
    C.fold '' punctured C.radius = ball y C.radius ∩ Singᶜ := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨C.fold_mem_ball hp.1, fun h =>
    hp.2.ne' ((C.mem_sing_iff hp.1).1 h)⟩) fun x ⟨hx, hxS⟩ => ?_
  obtain ⟨p, hp, rfl, -⟩ := C.exists_fold hx 0
  exact ⟨p, ⟨hp, lt_of_le_of_ne p.rad_nonneg fun h => hxS ((C.mem_sing_iff hp).2 h.symm)⟩, rfl⟩

end AxisChart

end Branched

end Hyperbolic

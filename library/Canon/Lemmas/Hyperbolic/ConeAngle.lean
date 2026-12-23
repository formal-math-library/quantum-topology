/-
The cone angle of a hyperbolic cone is determined by its distance function.
-/
import Canon.Lemmas.Hyperbolic.ConeModel

/-!
# The cone angle is an invariant of the distance

In the model hyperbolic cone of cone angle `α`, consider the circle of radius `r` about an axis
point, in the plane perpendicular to the axis. On it there are `n` points that are seen from the
axis under pairwise angles at least `φ` exactly when `n φ ≤ α` (for `n ≥ 2` and `φ ≤ π`). The
circle and the condition on the angles are expressed by distances alone, so that two model cones
with isometric balls about axis points have the same cone angle.

## Main results

* `Hyperbolic.ConeModel.mul_le_two_pi_of_separated`: `n` directions in the plane with pairwise
  angular distances at least `δ` satisfy `n δ ≤ 2π`.
* `Hyperbolic.ConeModel.mul_le_of_coshDist_circle`, `exists_coshDist_circle`: the packing of
  points on the circles of the model cone.
* `Hyperbolic.ConeModel.eq_of_coneCharts`: a point of a metric space that is the centre of balls
  isometric to balls about axis points of the model cones of cone angles `α` and `β` forces
  `α = β`.
* `Hyperbolic.ConeModel.exists_ball_forall_eq_of_coneCharts`: cone angles given point by point
  along a singular set are locally constant.
-/

open Real ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace ConeModel

/-- Finitely many real numbers in the interval from `m` to `M` with pairwise distances at least
`δ`: their number `n` satisfies `(n - 1) δ ≤ M - m`. -/
theorem card_sub_one_mul_le {δ m : ℝ} (s : Finset ℝ) :
    ∀ M : ℝ, s.Nonempty → (∀ x ∈ s, m ≤ x) → (∀ x ∈ s, x ≤ M) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y|) → ((s.card : ℝ) - 1) * δ ≤ M - m := by
  induction s using Finset.induction_on_max with
  | empty => intro M h; exact absurd h Finset.not_nonempty_empty
  | insert a s ha ih =>
    intro M _ hm hM hsep
    have hane : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem hane]
    push_cast
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have h1 := hm a (Finset.mem_insert_self a _)
      have h2 := hM a (Finset.mem_insert_self a _)
      simp only [Finset.card_empty, Nat.cast_zero, zero_add, sub_self, zero_mul]
      linarith
    · have hle : ∀ x ∈ s, x ≤ a - δ := fun x hx => by
        have h1 := hsep x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a _)
          (ne_of_lt (ha x hx))
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 (ha x hx))] at h1
        linarith
      have h3 := ih (a - δ) hs (fun x hx => hm x (Finset.mem_insert_of_mem hx)) hle
        (fun x hx y hy hxy => hsep x (Finset.mem_insert_of_mem hx) y
          (Finset.mem_insert_of_mem hy) hxy)
      have h2 := hM a (Finset.mem_insert_self a _)
      linarith

/-- The arguments of two non-zero complex numbers whose angular distance is at least `δ > 0`
differ by at least `δ` and by at most `2π - δ`. -/
theorem abs_arg_sub_arg_mem {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (h : δ ≤ |Complex.arg (z * conj z')|) :
    δ ≤ |Complex.arg z - Complex.arg z'| ∧ |Complex.arg z - Complex.arg z'| ≤ 2 * π - δ := by
  have hπ := pi_pos
  have hc : conj z' ≠ 0 := by simpa using hz'
  have h1 : ((Complex.arg (z * conj z') : ℝ) : Real.Angle) =
      ((Complex.arg z - Complex.arg z' : ℝ) : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle hz hc, Complex.arg_conj_coe_angle, Real.Angle.coe_sub,
      sub_eq_add_neg]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
  have hb1 := Complex.neg_pi_lt_arg (z * conj z')
  have hb2 := Complex.arg_le_pi (z * conj z')
  have ha1 := Complex.neg_pi_lt_arg z
  have ha2 := Complex.arg_le_pi z
  have ha1' := Complex.neg_pi_lt_arg z'
  have ha2' := Complex.arg_le_pi z'
  have hk1 : (-2 : ℝ) < k := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have hk2 : (k : ℝ) < 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have hk1' : -2 < k := by exact_mod_cast hk1
  have hk2' : k < 2 := by exact_mod_cast hk2
  have hbδ : δ ≤ π := h.trans (abs_le.2 ⟨hb1.le, hb2⟩)
  interval_cases k
  · -- k = -1
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hk
    have hneg : Complex.arg (z * conj z') < 0 := by linarith
    rw [abs_of_neg hneg] at h
    have hd : 0 < Complex.arg z - Complex.arg z' := by linarith
    rw [abs_of_pos hd]
    constructor <;> linarith
  · -- k = 0
    simp only [Int.cast_zero, mul_zero] at hk
    have hd : Complex.arg z - Complex.arg z' = Complex.arg (z * conj z') := by linarith
    rw [hd]
    exact ⟨h, by linarith [abs_le.2 ⟨hb1.le, hb2⟩]⟩
  · -- k = 1
    simp only [Int.cast_one, mul_one] at hk
    have hpos : 0 < Complex.arg (z * conj z') := by linarith
    rw [abs_of_pos hpos] at h
    have hd : Complex.arg z - Complex.arg z' < 0 := by linarith
    rw [abs_of_neg hd]
    constructor <;> linarith

/-- At least two non-zero complex numbers whose pairwise angular distances are at least `δ > 0`:
their number `n` satisfies `n δ ≤ 2π`. -/
theorem mul_le_two_pi_of_separated {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ i j, i ≠ j → δ ≤ |Complex.arg (z i * conj (z j))|) :
    (n : ℝ) * δ ≤ 2 * π := by
  have hπ := pi_pos
  have key : ∀ i j, i ≠ j → δ ≤ |Complex.arg (z i) - Complex.arg (z j)| ∧
      |Complex.arg (z i) - Complex.arg (z j)| ≤ 2 * π - δ := fun i j hij =>
    abs_arg_sub_arg_mem (hz i) (hz j) hδ (h i j hij)
  have hinj : Function.Injective fun i => Complex.arg (z i) := by
    intro i j hij
    by_contra hne
    have h1 := (key i j hne).1
    simp only at hij
    rw [hij, sub_self, abs_zero] at h1
    linarith
  set s : Finset ℝ := Finset.univ.image fun i => Complex.arg (z i) with hs
  have hcard : s.card = n := by
    rw [hs, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hne : s.Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.1 (s.max'_mem hne)
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.1 (s.min'_mem hne)
  have hδπ : δ ≤ π := by
    have h1 := h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    exact h1.trans (abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
  have hwidth : s.max' hne - s.min' hne ≤ 2 * π - δ := by
    by_cases hij : i₀ = j₀
    · rw [← hi₀, ← hj₀, hij, sub_self]
      linarith
    · have h1 := (key i₀ j₀ hij).2
      rw [← hi₀, ← hj₀]
      exact (le_abs_self _).trans h1
  have h2 := card_sub_one_mul_le (δ := δ) (m := s.min' hne) s (s.max' hne) hne
    (fun x hx => s.min'_le x hx) (fun x hx => s.le_max' x hx) (by
      intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact (key i j fun hij => hxy (by rw [hij])).1)
  rw [hcard] at h2
  linarith

/-- The hyperbolic cosine of the distance of two points of the model cone at the same height and
at the same distance `r` from the axis. -/
theorem coshDist_circle (α : ℝ) (w w' : ℂ) (ζ₀ : ℝ) {r : ℝ} (hw : ‖w‖ = r) (hw' : ‖w'‖ = r) :
    coshDist α (w, ζ₀) (w', ζ₀) = cosh r ^ 2 - sinh r ^ 2 * cos (angle α w w') := by
  unfold coshDist cylCosh
  simp only [sub_self, cosh_zero, one_mul, hw, hw']
  ring

/-- In the model cone of cone angle `α`, at least two points on the circle of radius `r` about an
axis point, in the plane perpendicular to the axis, that are seen from the axis under pairwise
angles at least `φ`: their number `n` satisfies `n φ ≤ α`. -/
theorem mul_le_of_coshDist_circle {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r) {φ : ℝ} (hφ : 0 < φ)
    (hφπ : φ ≤ π) {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℂ) (hw : ∀ i, ‖w i‖ = r) (ζ₀ : ℝ)
    (h : ∀ i j, i ≠ j →
      cosh r ^ 2 - sinh r ^ 2 * cos φ ≤ coshDist α (w i, ζ₀) (w j, ζ₀)) :
    (n : ℝ) * φ ≤ α := by
  have hπ := pi_pos
  have hs : 0 < sinh r ^ 2 := pow_pos (sinh_pos_iff.2 hr) 2
  have hz : ∀ i, w i ≠ 0 := fun i h0 => by
    have := hw i
    rw [h0, norm_zero] at this
    linarith
  have hδ : 0 < 2 * π * φ / α := by positivity
  have key : ∀ i j, i ≠ j → 2 * π * φ / α ≤ |Complex.arg (w i * conj (w j))| := by
    intro i j hij
    have h1 := h i j hij
    rw [coshDist_circle α _ _ ζ₀ (hw i) (hw j)] at h1
    have h2 : cos (angle α (w i) (w j)) ≤ cos φ := by nlinarith
    have h3 : φ ≤ angle α (w i) (w j) := by
      by_contra hlt
      rw [not_le] at hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg hα.le (w i) (w j)) hφπ hlt
      linarith
    have h4 : φ ≤ α / (2 * π) * |Complex.arg (w i * conj (w j))| :=
      h3.trans (min_le_left _ _)
    rw [div_le_iff₀ hα]
    have h5 : α / (2 * π) * |Complex.arg (w i * conj (w j))| * (2 * π) =
        |Complex.arg (w i * conj (w j))| * α := by
      field_simp
    nlinarith
  have h6 := mul_le_two_pi_of_separated hn w hz hδ key
  have h7 : (n : ℝ) * (2 * π * φ / α) = (n * φ) * (2 * π) / α := by ring
  rw [h7, div_le_iff₀ hα] at h6
  nlinarith

/-- In the model cone of cone angle `α`, for `n φ ≤ α` there are `n` points on the circle of
radius `r` about an axis point, in the plane perpendicular to the axis, that are seen from the
axis under pairwise angles at least `φ`. -/
theorem exists_coshDist_circle {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r) {φ : ℝ} (hφ : 0 < φ)
    (hφπ : φ ≤ π) {n : ℕ} (hn : 2 ≤ n) (hnφ : (n : ℝ) * φ ≤ α) (ζ₀ : ℝ) :
    ∃ w : Fin n → ℂ, (∀ i, ‖w i‖ = r) ∧ ∀ i j, i ≠ j →
      cosh r ^ 2 - sinh r ^ 2 * cos φ ≤ coshDist α (w i, ζ₀) (w j, ζ₀) := by
  have hπ := pi_pos
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnorm : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := fun θ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs,
      abs_of_pos hr]
  refine ⟨fun k => (r : ℂ) * Complex.exp (((2 * π * k / n : ℝ) : ℂ) * Complex.I),
    fun i => hnorm _, fun i j hij => ?_⟩
  rw [coshDist_circle α _ _ ζ₀ (hnorm _) (hnorm _)]
  have hs : 0 < sinh r ^ 2 := pow_pos (sinh_pos_iff.2 hr) 2
  suffices hang : φ ≤ angle α ((r : ℂ) * Complex.exp (((2 * π * i / n : ℝ) : ℂ) * Complex.I))
      ((r : ℂ) * Complex.exp (((2 * π * j / n : ℝ) : ℂ) * Complex.I)) by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hφ.le (angle_le_pi α _ _) hang
    nlinarith
  -- the product of the first point and the conjugate of the second
  set θ : ℝ := 2 * π * i / n - 2 * π * j / n with hθ
  have hprod : (r : ℂ) * Complex.exp (((2 * π * i / n : ℝ) : ℂ) * Complex.I) *
      conj ((r : ℂ) * Complex.exp (((2 * π * j / n : ℝ) : ℂ) * Complex.I)) =
      ((r ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, hθ]
    push_cast
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 1
    · ring
    · congr 1
      ring
  have hne : ((r ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (pow_pos hr 2).ne') (Complex.exp_ne_zero _)
  have hcos : cos (Complex.arg (((r ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      cos θ := by
    rw [Complex.cos_arg hne, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, norm_eq_abs, abs_of_pos (pow_pos hr 2), Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    field_simp
  -- the angular distance is at least `2π / n`
  have hsep : 2 * π / n ≤ |Complex.arg (((r ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| := by
    have hi : (i : ℕ) < n := i.2
    have hj : (j : ℕ) < n := j.2
    have hijn : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have hn2 : 2 * π / n ≤ π := by
      rw [div_le_iff₀ hn0]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hn1 : 0 ≤ 2 * π / n := by positivity
    -- the cosine of `θ` is at most that of `2π / n`
    have hcosθ : cos θ ≤ cos (2 * π / n) := by
      have habs : 2 * π / n ≤ |θ| ∧ |θ| ≤ 2 * π - 2 * π / n := by
        have hθ' : θ = 2 * π / n * ((i : ℝ) - j) := by rw [hθ]; ring
        have hd1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
          have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hijn))
          exact_mod_cast this
        have hd2 : |(i : ℝ) - j| ≤ n - 1 := by
          rw [abs_le]
          have hi' : (i : ℝ) ≤ n - 1 := by
            have : (i : ℕ) + 1 ≤ n := hi
            have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
            linarith
          have hj' : (j : ℝ) ≤ n - 1 := by
            have : (j : ℕ) + 1 ≤ n := hj
            have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
            linarith
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          constructor <;> linarith
        rw [hθ', abs_mul, abs_of_nonneg hn1]
        constructor
        · nlinarith
        · have h1 : 2 * π / n * |(i : ℝ) - j| ≤ 2 * π / n * (n - 1) :=
            mul_le_mul_of_nonneg_left hd2 hn1
          have h2 : 2 * π / n * ((n : ℝ) - 1) = 2 * π - 2 * π / n := by
            field_simp
          linarith
      rw [← cos_abs θ]
      by_cases hle : |θ| ≤ π
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hn1 hle habs.1
      · rw [not_le] at hle
        have h1 : cos |θ| = cos (2 * π - |θ|) := by
          rw [Real.cos_two_pi_sub]
        rw [h1]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hn1 (by linarith) (by linarith [habs.2])
    rw [← hcos, ← cos_abs (Complex.arg _)] at hcosθ
    by_contra hlt
    rw [not_le] at hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hn2 hlt
    linarith
  rw [angle, hprod]
  refine le_min ?_ hφπ
  calc φ ≤ α / n := by rw [le_div_iff₀ hn0]; linarith
    _ = α / (2 * π) * (2 * π / n) := by field_simp
    _ ≤ α / (2 * π) * |Complex.arg (((r ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| :=
        mul_le_mul_of_nonneg_left hsep (by positivity)

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} {α : ℝ}

/-- In a ball of `Y` isometric to a ball about an axis point of a model cone, a point at distance
`r` from the centre `y` and at distance at least `r` from the nearby points of `Sing` has
coordinates `(w, ζ₀)` with `|w| = r`, where `ζ₀` is the height of `y`: it lies on the circle of
radius `r` about `y` in the plane perpendicular to the axis. -/
theorem circle_coords {y : Y} {ε : ℝ} {ψ : Y → ℂ × ℝ}
    (h1 : ∀ a ∈ Metric.ball y ε, (ψ a).1 = 0 ↔ a ∈ Sing)
    (h2 : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b)
    (h3 : ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε}) (hy : y ∈ Sing) {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ ≤ ε) {p : Y} (hp : dist p y = r)
    (hp' : ∀ s ∈ Sing, dist s y < ρ → r ≤ dist p s) :
    (ψ p).2 = (ψ y).2 ∧ ‖(ψ p).1‖ = r := by
  have hε : 0 < ε := by linarith
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  have hpb : p ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, hp]
    linarith
  have hψy : ψ y = ((0 : ℂ), (ψ y).2) := Prod.ext ((h1 y hyb).2 hy) rfl
  have hψp : ψ p = ((ψ p).1, (ψ p).2) := rfl
  have hcosh : cosh r = cosh ((ψ p).2 - (ψ y).2) * cosh ‖(ψ p).1‖ := by
    rw [← hp, ← h2 p hpb y hyb, cosh_rawDist, hψy, coshDist_axis_right]
  have hB : 1 ≤ cosh ‖(ψ p).1‖ := one_le_cosh _
  have hA : 1 ≤ cosh ((ψ p).2 - (ψ y).2) := one_le_cosh _
  -- the foot of `p` on the axis is a point of `Sing` near `y`
  have hζ : |(ψ p).2 - (ψ y).2| ≤ r := by
    have h4 : cosh ((ψ p).2 - (ψ y).2) ≤ cosh r := by nlinarith
    have h5 := Real.cosh_le_cosh.1 h4
    rwa [abs_of_pos hr] at h5
  have hfoot : ((0 : ℂ), (ψ p).2) ∈ ψ '' Metric.ball y ε := by
    rw [h3]
    show rawDist α (ψ y) ((0 : ℂ), (ψ p).2) < ε
    rw [hψy, rawDist_axis, abs_sub_comm]
    linarith
  obtain ⟨s, hs, hsψ⟩ := hfoot
  have hsS : s ∈ Sing := (h1 s hs).1 (by rw [hsψ])
  have hsy : dist s y < ρ := by
    rw [← h2 s hs y hyb, hsψ, hψy, rawDist_axis]
    linarith
  have h6 : r ≤ ‖(ψ p).1‖ := by
    have h7 := hp' s hsS hsy
    rwa [← h2 p hpb s hs, hsψ, hψp, rawDist_axis_foot] at h7
  have h8 : cosh r ≤ cosh ‖(ψ p).1‖ := by
    rw [Real.cosh_le_cosh, abs_of_pos hr, abs_of_nonneg (norm_nonneg _)]
    exact h6
  have h9 : cosh ((ψ p).2 - (ψ y).2) = 1 := by
    have hpos : 0 < cosh ‖(ψ p).1‖ := cosh_pos _
    nlinarith
  have h10 : (ψ p).2 - (ψ y).2 = 0 := eq_zero_of_cosh_eq_one h9
  refine ⟨by linarith, ?_⟩
  rw [h9, one_mul] at hcosh
  exact (eq_of_cosh_dist_eq hr.le (norm_nonneg _) hcosh).symm

/-- In a ball of `Y` isometric to a ball about an axis point of a model cone, every point `(w, ζ₀)`
with `|w| = r`, where `ζ₀` is the height of the centre `y`, is the coordinate of a point of `Y` at
distance `r` from `y` and at distance at least `r` from the nearby points of `Sing`. -/
theorem exists_circle_point {y : Y} {ε : ℝ} {ψ : Y → ℂ × ℝ}
    (h1 : ∀ a ∈ Metric.ball y ε, (ψ a).1 = 0 ↔ a ∈ Sing)
    (h2 : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b)
    (h3 : ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε}) (hy : y ∈ Sing) {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ ≤ ε) {w : ℂ} (hw : ‖w‖ = r) :
    ∃ p : Y, ψ p = (w, (ψ y).2) ∧ p ∈ Metric.ball y ε ∧ dist p y = r ∧
      ∀ s ∈ Sing, dist s y < ρ → r ≤ dist p s := by
  have hε : 0 < ε := by linarith
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  have hψy : ψ y = ((0 : ℂ), (ψ y).2) := Prod.ext ((h1 y hyb).2 hy) rfl
  have hmem : (w, (ψ y).2) ∈ ψ '' Metric.ball y ε := by
    rw [h3]
    show rawDist α (ψ y) (w, (ψ y).2) < ε
    rw [rawDist_comm, hψy, rawDist_axis_foot, hw]
    linarith
  obtain ⟨p, hpb, hpψ⟩ := hmem
  have hpy : dist p y = r := by
    rw [← h2 p hpb y hyb, hpψ, hψy, rawDist_axis_foot, hw]
  refine ⟨p, hpψ, hpb, hpy, fun s hsS hsy => ?_⟩
  have hsb : s ∈ Metric.ball y ε := by
    rw [Metric.mem_ball]
    linarith
  have hψs : ψ s = ((0 : ℂ), (ψ s).2) := Prod.ext ((h1 s hsb).2 hsS) rfl
  have h4 : cosh r ≤ cosh (dist p s) := by
    rw [← h2 p hpb s hsb, cosh_rawDist, hpψ, hψs, coshDist_axis_right]
    simp only [hw]
    have hA : 1 ≤ cosh ((ψ y).2 - (ψ s).2) := one_le_cosh _
    have hB : 0 < cosh r := cosh_pos r
    nlinarith
  have h5 := Real.cosh_le_cosh.1 h4
  rwa [abs_of_pos hr, abs_of_nonneg dist_nonneg] at h5

/-- If a point of `Sing` is the centre of balls of `Y` isometric to balls about axis points of the
model cones of cone angles `α` and `β`, then `β ≤ α`: as many points as fit on a small circle
about the axis of the second cone, seen from the axis under pairwise angles at least `φ`, fit on
the circle of the same radius of the first. -/
theorem le_of_coneCharts {β : ℝ} (hα : 0 < α) (hβ : 0 < β) {y : Y} (hy : y ∈ Sing)
    (hc : HasConeChart Y Sing α y) (hc' : HasConeChart Y Sing β y) : β ≤ α := by
  have hπ := pi_pos
  obtain ⟨ε₁, hε₁, ψ₁, a1, a2, a3⟩ := hc
  obtain ⟨ε₂, hε₂, ψ₂, b1, b2, b3⟩ := hc'
  have hρ : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hr : 0 < min ε₁ ε₂ / 2 := by positivity
  have hrρ : min ε₁ ε₂ / 2 < min ε₁ ε₂ := by linarith
  -- the number of points and the angle
  obtain ⟨n, hn2, hnβ⟩ : ∃ n : ℕ, 2 ≤ n ∧ β ≤ n * π := by
    refine ⟨⌈β / π⌉₊ + 2, by omega, ?_⟩
    have h1 : β / π ≤ ⌈β / π⌉₊ := Nat.le_ceil _
    have h2 : β ≤ ⌈β / π⌉₊ * π := by rwa [div_le_iff₀ hπ] at h1
    push_cast
    nlinarith
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hφ : 0 < β / n := by positivity
  have hφπ : β / n ≤ π := by rwa [div_le_iff₀ hn0, mul_comm]
  have hnφ : (n : ℝ) * (β / n) = β := by field_simp
  -- the points, by the second chart
  obtain ⟨w, hw, hsep⟩ := exists_coshDist_circle hβ hr hφ hφπ hn2 hnφ.le (ψ₂ y).2
  choose p hp using fun i =>
    exists_circle_point b1 b2 b3 hy hr hrρ (min_le_right _ _) (hw i)
  -- their coordinates in the first chart
  have hc1 := fun i =>
    circle_coords a1 a2 a3 hy hr hrρ (min_le_left _ _) (hp i).2.2.1 (hp i).2.2.2
  have hb1 : ∀ i, p i ∈ Metric.ball y ε₁ := fun i => by
    rw [Metric.mem_ball, (hp i).2.2.1]
    exact lt_of_lt_of_le hrρ (min_le_left _ _)
  have h := mul_le_of_coshDist_circle hα hr hφ hφπ hn2 (fun i => (ψ₁ (p i)).1)
    (fun i => (hc1 i).2) (ψ₁ y).2 (fun i j hij => by
      have e1 : ((ψ₁ (p i)).1, (ψ₁ y).2) = ψ₁ (p i) := Prod.ext rfl (hc1 i).1.symm
      have e2 : ((ψ₁ (p j)).1, (ψ₁ y).2) = ψ₁ (p j) := Prod.ext rfl (hc1 j).1.symm
      rw [e1, e2, ← cosh_rawDist, a2 _ (hb1 i) _ (hb1 j), ← b2 _ (hp i).2.1 _ (hp j).2.1,
        cosh_rawDist, (hp i).1, (hp j).1]
      exact hsep i j hij)
  rwa [hnφ] at h

/-- **The cone angle is determined by the distance.** If a point of `Sing` is the centre of balls
of `Y` isometric to balls about axis points of the model cones of cone angles `α` and `β`, the
points of `Sing` going to the axis, then `α = β`. -/
theorem eq_of_coneCharts {β : ℝ} (hα : 0 < α) (hβ : 0 < β) {y : Y} (hy : y ∈ Sing)
    (hc : HasConeChart Y Sing α y) (hc' : HasConeChart Y Sing β y) : α = β :=
  le_antisymm (le_of_coneCharts hβ hα hy hc' hc) (le_of_coneCharts hα hβ hy hc hc')

/-- **The cone angle is locally constant along the singular set.** When every point `y` of `Sing`
is the centre of a ball isometric to a ball about an axis point of the model cone of cone angle
`α y > 0`, the points of `Sing` going to the axis, the function `α` is constant on the part of
`Sing` in a ball about each point of `Sing`. -/
theorem exists_ball_forall_eq_of_coneCharts {α : Y → ℝ} (hα : ∀ y, y ∈ Sing → 0 < α y)
    (hc : ∀ y, y ∈ Sing → HasConeChart Y Sing (α y) y) {y : Y} (hy : y ∈ Sing) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, a ∈ Sing → a ∈ Metric.ball y ε → α a = α y := by
  obtain ⟨ε, hε, ψ, h1, h2, h3⟩ := hc y hy
  exact ⟨ε, hε, fun a haS ha => eq_of_coneCharts (hα a haS) (hα y hy) haS (hc a haS)
    (HasConeChart.of_mem_ball (hα y hy).le h1 h2 h3 ha)⟩

end ConeModel

end Hyperbolic

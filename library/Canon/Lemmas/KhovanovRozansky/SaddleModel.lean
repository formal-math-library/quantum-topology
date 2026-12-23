import Canon.Lemmas.KhovanovRozansky.TangencyModel
import Canon.Lemmas.KhovanovRozansky.TriangleModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two arcs and the saddle between them

Two arcs of the ball, above and below the centre of the plane of the great circle, the two arcs
with the same ends left and right of it, and diffeomorphisms of space that carry the standard
saddle `x² - y² = 2 t - 1` to a surface running from the one pair to the other with fixed ends.
They keep the distance from the vertical axis, up to the factor `1 / 2`, and turn the points of a
circle by an angle that depends on their position on it.
-/

open Set Topology OneCobordism

noncomputable section

namespace KhovanovRozansky.SaddleModel

open FlatStrip TangencyModel

/-! ### The turning -/

/-- The square of the distance from the vertical axis. -/
def rho (v : (ℝ × ℝ) × ℝ) : ℝ := v.1.1 ^ 2 + v.1.2 ^ 2

/-- The common denominator of the two factors of the turning with parameter `k`. -/
def den (k : ℝ) (v : (ℝ × ℝ) × ℝ) : ℝ := 8 + (2 + k) * v.1.1 ^ 2 + (2 - k) * v.1.2 ^ 2

/-- The turning with parameter `k` multiplies the squares of the two coordinates by `num k v` and
`num (-k) v`, divided by `den k v`. -/
def num (k : ℝ) (v : (ℝ × ℝ) × ℝ) : ℝ := 8 + (2 + k) * rho v

theorem rho_nonneg (v : (ℝ × ℝ) × ℝ) : 0 ≤ rho v := by unfold rho; positivity

theorem num_pos {k : ℝ} (hk : |k| ≤ 2) (v : (ℝ × ℝ) × ℝ) : 0 < num k v := by
  have := mul_nonneg (show 0 ≤ 2 + k by linarith [(abs_le.1 hk).1]) (rho_nonneg v)
  unfold num
  linarith

theorem den_pos {k : ℝ} (hk : |k| ≤ 2) (v : (ℝ × ℝ) × ℝ) : 0 < den k v := by
  have h1 := mul_nonneg (show 0 ≤ 2 + k by linarith [(abs_le.1 hk).1]) (sq_nonneg v.1.1)
  have h2 := mul_nonneg (show 0 ≤ 2 - k by linarith [(abs_le.1 hk).2]) (sq_nonneg v.1.2)
  unfold den
  linarith

/-- The turning of the horizontal plane with parameter `k`. -/
def turn (k : ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((v.1.1 * √(num k v / den k v), v.1.2 * √(num (-k) v / den k v)), v.2)

/-- The squares of the coordinates of a turned point. -/
theorem sq_turn {k : ℝ} (hk : |k| ≤ 2) (v : (ℝ × ℝ) × ℝ) :
    (turn k v).1.1 ^ 2 = v.1.1 ^ 2 * (num k v / den k v) ∧
      (turn k v).1.2 ^ 2 = v.1.2 ^ 2 * (num (-k) v / den k v) := by
  have hd := den_pos hk v
  have h1 := num_pos hk v
  have h2 := num_pos (k := -k) (by rwa [abs_neg]) v
  constructor
  · rw [turn, mul_pow, Real.sq_sqrt (by positivity)]
  · rw [turn, mul_pow, Real.sq_sqrt (by positivity)]

/-- The turning keeps the distance from the axis. -/
theorem rho_turn {k : ℝ} (hk : |k| ≤ 2) (v : (ℝ × ℝ) × ℝ) : rho (turn k v) = rho v := by
  have hd := den_pos hk v
  obtain ⟨h1, h2⟩ := sq_turn hk v
  rw [rho, h1, h2]
  simp only [num, rho]
  field_simp
  simp only [den]
  ring

/-- The denominator of the opposite turning at a turned point. -/
theorem den_neg_turn {k : ℝ} (hk : |k| ≤ 2) (v : (ℝ × ℝ) × ℝ) :
    den (-k) (turn k v) = num k v * num (-k) v / den k v := by
  have hd := den_pos hk v
  obtain ⟨h1, h2⟩ := sq_turn hk v
  rw [den, h1, h2]
  simp only [num, rho]
  field_simp
  simp only [den]
  ring

/-- Opposite turnings undo each other. -/
theorem turn_neg_turn {k : ℝ} (hk : |k| ≤ 2) (v : (ℝ × ℝ) × ℝ) : turn (-k) (turn k v) = v := by
  have hd := den_pos hk v
  have h1 := num_pos hk v
  have h2 := num_pos (k := -k) (by rwa [abs_neg]) v
  have e1 : num (-k) (turn k v) / den (-k) (turn k v) = (num k v / den k v)⁻¹ := by
    rw [den_neg_turn hk, num, rho_turn hk, ← num]
    field_simp
  have e2 : num k (turn k v) / den (-k) (turn k v) = (num (-k) v / den k v)⁻¹ := by
    rw [den_neg_turn hk, num, rho_turn hk, ← num]
    field_simp
  have s1 : √(num k v / den k v) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have s2 : √(num (-k) v / den k v) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [turn, neg_neg, e1, e2, Real.sqrt_inv, Real.sqrt_inv]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · show v.1.1 * √(num k v / den k v) * (√(num k v / den k v))⁻¹ = v.1.1
    rw [mul_assoc, mul_inv_cancel₀ s1, mul_one]
  · show v.1.2 * √(num (-k) v / den k v) * (√(num (-k) v / den k v))⁻¹ = v.1.2
    rw [mul_assoc, mul_inv_cancel₀ s2, mul_one]

/-! ### The time dependence -/

/-- The parameter of the turning at the time `t`: it is `1 - 2 t` between `0` and `1`. -/
def slope (t : ℝ) : ℝ :=
  (1 - 2 * t) * (Real.smoothTransition (2 * t + 1) * Real.smoothTransition (3 - 2 * t))

theorem abs_slope_le (t : ℝ) : |slope t| ≤ 2 := by
  have h0 := mul_nonneg (Real.smoothTransition.nonneg (2 * t + 1))
    (Real.smoothTransition.nonneg (3 - 2 * t))
  have h1 := mul_le_one₀ (Real.smoothTransition.le_one (2 * t + 1))
    (Real.smoothTransition.nonneg (3 - 2 * t)) (Real.smoothTransition.le_one (3 - 2 * t))
  by_cases h : 2 * t + 1 ≤ 0
  · simp [slope, Real.smoothTransition.zero_of_nonpos h]
  by_cases h' : 3 - 2 * t ≤ 0
  · simp [slope, Real.smoothTransition.zero_of_nonpos h']
  push Not at h h'
  have h2 : |1 - 2 * t| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [slope, abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg (1 - 2 * t)]

theorem abs_neg_slope_le (t : ℝ) : |-slope t| ≤ 2 := by rw [abs_neg]; exact abs_slope_le t

theorem slope_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : slope t = 1 - 2 * t := by
  rw [slope, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), one_mul, mul_one]

theorem contDiff_slope : ContDiff ℝ 1 slope :=
  (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 1 - 2 * t).mul
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The turning is continuously differentiable in the parameter and the point. -/
theorem contDiff_turn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : X → ℝ}
    {f : X → (ℝ × ℝ) × ℝ} (hk : ContDiff ℝ 1 k) (hk2 : ∀ x, |k x| ≤ 2) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 fun x => turn (k x) (f x) := by
  have hx : ContDiff ℝ 1 fun x => (f x).1.1 := contDiff_fst.comp (contDiff_fst.comp hf)
  have hy : ContDiff ℝ 1 fun x => (f x).1.2 := contDiff_snd.comp (contDiff_fst.comp hf)
  have hz : ContDiff ℝ 1 fun x => (f x).2 := contDiff_snd.comp hf
  have hd : ContDiff ℝ 1 fun x => den (k x) (f x) := by unfold den; fun_prop
  have hn : ∀ {l : X → ℝ}, ContDiff ℝ 1 l → ContDiff ℝ 1 fun x => num (l x) (f x) := by
    intro l hl
    unfold num rho
    fun_prop
  have hd0 : ∀ x, den (k x) (f x) ≠ 0 := fun x => (den_pos (hk2 x) _).ne'
  have h1 : ContDiff ℝ 1 fun x => √(num (k x) (f x) / den (k x) (f x)) :=
    ((hn hk).div hd hd0).sqrt fun x =>
      (div_pos (num_pos (hk2 x) _) (den_pos (hk2 x) _)).ne'
  have h2 : ContDiff ℝ 1 fun x => √(num (-k x) (f x) / den (k x) (f x)) :=
    ((hn hk.neg).div hd hd0).sqrt fun x =>
      (div_pos (num_pos (by rw [abs_neg]; exact hk2 x) _) (den_pos (hk2 x) _)).ne'
  exact ((hx.mul h1).prodMk (hy.mul h2)).prodMk hz

/-! ### The diffeomorphisms of the saddle -/

/-- The horizontal homothety by `c`. -/
def scale (c : ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := ((c * v.1.1, c * v.1.2), v.2)

theorem contDiff_scale (c : ℝ) : ContDiff ℝ 1 (scale c) := by unfold scale; fun_prop

/-- The diffeomorphism at the time `t`: the turning, followed by the horizontal homothety by
`1 / 2`. -/
def move (t : ℝ) : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun v := scale (1 / 2) (turn (slope t) v)
  invFun v := turn (-slope t) (scale 2 v)
  left_inv v := by
    have e : ∀ w, scale 2 (scale (1 / 2) w) = w := fun w =>
      Prod.ext (Prod.ext (by simp [scale]) (by simp [scale])) rfl
    simp only [e]
    exact turn_neg_turn (abs_slope_le t) v
  right_inv v := by
    have h := turn_neg_turn (abs_neg_slope_le t) (scale 2 v)
    rw [neg_neg] at h
    simp only [h]
    exact Prod.ext (Prod.ext (by simp [scale]) (by simp [scale])) rfl
  continuous_toFun := ((contDiff_scale _).comp
    (contDiff_turn contDiff_const (fun _ => abs_slope_le t) contDiff_id)).continuous
  continuous_invFun :=
    (contDiff_turn contDiff_const (fun _ => abs_neg_slope_le t) (contDiff_scale 2)).continuous

theorem contDiff_move : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => move q.1 q.2 :=
  (contDiff_scale _).comp
    (contDiff_turn (contDiff_slope.comp contDiff_fst) (fun q => abs_slope_le q.1) contDiff_snd)

theorem contDiff_move_symm : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => (move q.1).symm q.2 :=
  contDiff_turn (contDiff_slope.comp contDiff_fst).neg (fun q => abs_neg_slope_le q.1)
    ((contDiff_scale 2).comp contDiff_snd)

/-- The diffeomorphisms halve the distance from the axis. -/
theorem rho_move (t : ℝ) (v : (ℝ × ℝ) × ℝ) : rho (move t v) = rho v / 4 := by
  rw [← rho_turn (abs_slope_le t) v]
  show rho (scale (1 / 2) _) = _
  simp only [rho, scale]
  ring

/-- On the rim the diffeomorphism at the time `t` takes the points of the saddle to the four
corners `(±√(1/2), ±√(1/2))`. -/
theorem sq_move_rim (t : ℝ) {v : (ℝ × ℝ) × ℝ} (hv : rho v = 4) :
    (move t v).1.1 ^ 2 = 1 / 2 ↔ v.1.1 ^ 2 - v.1.2 ^ 2 = -slope t := by
  have hk := abs_slope_le t
  have hd := den_pos hk v
  have e : (move t v).1.1 ^ 2 = (turn (slope t) v).1.1 ^ 2 / 4 := by
    show (1 / 2 * (turn (slope t) v).1.1) ^ 2 = _
    ring
  have hv' : v.1.1 ^ 2 + v.1.2 ^ 2 = 4 := hv
  rw [e, (sq_turn hk v).1, num, hv, div_eq_iff (by norm_num : (4 : ℝ) ≠ 0), mul_div_assoc',
    div_eq_iff hd.ne', den]
  constructor <;> intro h <;> nlinarith

/-! ### The two pairs of arcs -/

/-- The sign of a row. -/
def sgn (a : Bool) : ℝ := if a then 1 else -1

theorem sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by cases a <;> norm_num [sgn]

/-- The four ends of the arcs: the plus points are the `(a, true)`. -/
def corners : Bool × Bool ↪ ℝ × ℝ where
  toFun i := (sgn i.1 * sgn i.2 * √(1 / 2), sgn i.1 * √(1 / 2))
  inj' := by
    have h0 : (0 : ℝ) < √(1 / 2) := Real.sqrt_pos.2 (by norm_num)
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    cases a <;> cases a' <;> cases b <;> cases b' <;>
      simp only [sgn, Prod.ext_iff, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      first | exact ⟨rfl, rfl⟩ | (exfalso; linarith [h.1, h.2])

/-- Two arcs from the minus points to the plus points: to the one in the same row, or, for
`b = true`, to the one in the other row. -/
def obj (b : Bool) : OneManifold (Bool × Bool) signs signs_balanced where
  arc :=
    { toFun := fun t => .inr ⟨(xor (row t) b, true), by cases xor (row t) b <;> rfl⟩
      invFun := fun h => h.elim (fun x => isEmptyElim x.1) fun y =>
        .inr ⟨(xor y.1.1 b, false), by cases xor y.1.1 b <;> rfl⟩
      left_inv := fun t => by
        conv_rhs => rw [eq_of_row (t := t)]
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (by simp) rfl))
      right_inv := by
        rintro (x | ⟨⟨a, c⟩, hc⟩)
        · exact isEmptyElim x.1
        · cases c
          · cases a <;> exact absurd hc (by decide)
          · exact congrArg Sum.inr (Subtype.ext (Prod.ext (by simp [row]) rfl)) }
  circles := 0

/-- The abscissa in `[-√(3/2), √(3/2)]` of the point with parameter `u` of an arc. -/
def abscissa (u : ℝ) : ℝ := (2 * u - 1) * √(3 / 2)

theorem sq_abscissa (u : ℝ) : abscissa u ^ 2 = (2 * u - 1) ^ 2 * (3 / 2) := by
  rw [abscissa, mul_pow, Real.sq_sqrt (by norm_num)]

/-- The hyperbola `y² - x² = 1`, the upper branch for `a = true`, or, for `b = true`, its image
under the reflection that exchanges the two coordinates and their signs. -/
def branch (b a : Bool) (x : ℝ) : (ℝ × ℝ) × ℝ :=
  if b then ((-(sgn a * √(1 + x ^ 2)), -(sgn a * x)), 0) else ((sgn a * x, sgn a * √(1 + x ^ 2)), 0)

/-- The time at which the saddle is the pair `b` of arcs. -/
def time (b : Bool) : ℝ := if b then 1 else 0

theorem time_mem (b : Bool) : time b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [time]

theorem branch_spec (b a : Bool) (x : ℝ) : (branch b a x).2 = 0 ∧
    (branch b a x).1.1 ^ 2 - (branch b a x).1.2 ^ 2 = 2 * time b - 1 ∧
    rho (branch b a x) = 1 + 2 * x ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hs := sgn_mul_self a
  refine ⟨by cases b <;> rfl, ?_, ?_⟩ <;> cases b <;>
    simp only [branch, time, rho, Bool.false_eq_true, ↓reduceIte] <;> nlinarith

/-- Every point of the hyperbola is on a branch. -/
theorem exists_branch_eq (b : Bool) {v : (ℝ × ℝ) × ℝ} (hz : v.2 = 0)
    (hv : v.1.1 ^ 2 - v.1.2 ^ 2 = 2 * time b - 1) : ∃ a x, branch b a x = v := by
  obtain ⟨⟨x, y⟩, z⟩ := v
  obtain rfl : z = 0 := hz
  cases b <;> simp only [time, Bool.false_eq_true, ↓reduceIte] at hv
  · rcases le_total 0 y with h | h
    · have e : √(1 + x ^ 2) = y := by rw [show 1 + x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq h]
      exact ⟨true, x, by simp [branch, sgn, e]⟩
    · have e : √(1 + x ^ 2) = -y := by
        rw [show 1 + x ^ 2 = (-y) ^ 2 by linarith [neg_sq y], Real.sqrt_sq (neg_nonneg.2 h)]
      exact ⟨false, -x, by simp [branch, sgn, e]⟩
  · rcases le_total 0 x with h | h
    · have e : √(1 + y ^ 2) = x := by rw [show 1 + y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq h]
      exact ⟨false, y, by simp [branch, sgn, e]⟩
    · have e : √(1 + y ^ 2) = -x := by
        rw [show 1 + y ^ 2 = (-x) ^ 2 by linarith [neg_sq x], Real.sqrt_sq (neg_nonneg.2 h)]
      exact ⟨true, -y, by simp [branch, sgn, e]⟩

theorem branch_injective (b : Bool) {a a' : Bool} {x x' : ℝ} (h : branch b a x = branch b a' x') :
    a = a' ∧ x = x' := by
  have h1 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(1 + x' ^ 2) := Real.sqrt_pos.2 (by positivity)
  cases b <;> cases a <;> cases a' <;>
    simp only [branch, sgn, Prod.ext_iff, Bool.false_eq_true, ↓reduceIte] at h <;>
    first | exact ⟨rfl, by linarith [h.1.1, h.1.2]⟩ | (exfalso; linarith [h.1.1, h.1.2])

theorem contDiff_branch (b a : Bool) : ContDiff ℝ 1 fun u => branch b a (abscissa u) := by
  have hx : ContDiff ℝ 1 abscissa := by unfold abscissa; fun_prop
  have hs : ContDiff ℝ 1 fun u => √(1 + abscissa u ^ 2) :=
    (contDiff_const.add (hx.pow 2)).sqrt fun u => by positivity
  cases b <;> simp only [branch, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem deriv_branch_ne (b a : Bool) (u : ℝ) :
    deriv (fun u => branch b a (abscissa u)) u ≠ 0 := by
  intro h
  have hd := ((contDiff_branch b a).differentiable one_ne_zero u).hasDerivAt
  rw [h] at hd
  have hx : HasDerivAt (fun u => sgn a * abscissa u) (sgn a * (2 * √(3 / 2))) u := by
    have := ((((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const 1).mul_const √(3 / 2)).const_mul
      (sgn a)
    simpa [abscissa] using this
  have h0 : sgn a * (2 * √(3 / 2)) = 0 := by
    cases b
    · exact hx.unique ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt u hd)
    · have := (((-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt u hd)
      refine hx.unique ((this.congr_deriv (map_zero _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => ?_))
      exact (neg_neg (sgn a * abscissa u)).symm
  have h1 : (0 : ℝ) < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
  cases a <;> norm_num [sgn] at h0

theorem contDiff_move_at (t : ℝ) : ContDiff ℝ 1 (move t) ∧ ContDiff ℝ 1 (move t).symm :=
  ⟨(contDiff_scale _).comp
    (contDiff_turn contDiff_const (fun _ => abs_slope_le t) contDiff_id),
    contDiff_turn contDiff_const (fun _ => abs_neg_slope_le t) (contDiff_scale 2)⟩

/-- The ends of the saddle at the time `t` are taken to the corners with their signs. -/
theorem move_eq_corner {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : (ℝ × ℝ) × ℝ} (hz : v.2 = 0)
    (hd : v.1.1 ^ 2 - v.1.2 ^ 2 = 2 * t - 1) (hr : rho v = 4) {a c : Bool}
    (hx : 0 < sgn a * sgn c * v.1.1) (hy : 0 < sgn a * v.1.2) :
    move t v = (corners (a, c), 0) := by
  have hk := abs_slope_le t
  have hX : (move t v).1.1 ^ 2 = 1 / 2 :=
    (sq_move_rim t hr).2 (by rw [hd, slope_of_mem ht]; ring)
  have hY : (move t v).1.2 ^ 2 = 1 / 2 := by
    have h := rho_move t v
    rw [hr, rho, hX] at h
    linarith
  have key : ∀ {ε x s X : ℝ}, ε * ε = 1 → 0 < ε * x → 0 < s → X = 1 / 2 * (x * s) →
      X ^ 2 = 1 / 2 → X = ε * √(1 / 2) := by
    intro ε x s X hε h0 hs hX hX2
    have h1 : ε * X = √(1 / 2) := by
      rw [← hX2, ← one_mul (X ^ 2), ← hε, show ε * ε * X ^ 2 = (ε * X) ^ 2 by ring, Real.sqrt_sq]
      rw [hX]
      nlinarith [mul_pos h0 hs]
    rw [← h1, ← mul_assoc, hε, one_mul]
  have h1 : 0 < √(num (slope t) v / den (slope t) v) :=
    Real.sqrt_pos.2 (div_pos (num_pos hk v) (den_pos hk v))
  have h2 : 0 < √(num (-slope t) v / den (slope t) v) :=
    Real.sqrt_pos.2 (div_pos (num_pos (abs_neg_slope_le t) v) (den_pos hk v))
  refine Prod.ext (Prod.ext ?_ ?_) hz
  · exact key (ε := sgn a * sgn c)
      (by nlinarith [sgn_mul_self a, sgn_mul_self c]) hx h1 rfl hX
  · exact key (sgn_mul_self a) hy h2 rfl hY

/-- The branches of the hyperbola end at the corners. -/
theorem move_branch_end (b a c : Bool) :
    move (time b) (branch b (if c then xor a b else a) (abscissa (if c then 1 else 0))) =
      (corners (a, c), 0) := by
  obtain ⟨h1, h2, h3⟩ := branch_spec b (if c then xor a b else a) (abscissa (if c then 1 else 0))
  have hs : abscissa (if c then 1 else 0) ^ 2 = 3 / 2 := by
    rw [sq_abscissa]; cases c <;> norm_num
  have hp : (0 : ℝ) < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
  have hq : 0 < √(1 + abscissa (if c then 1 else 0) ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine move_eq_corner (time_mem b) h1 h2 (by rw [h3, hs]; norm_num) ?_ ?_
  · cases a <;> cases b <;> cases c <;> simp [branch, sgn] at hq ⊢ <;>
      first | exact hq | (norm_num [abscissa])
  · cases a <;> cases b <;> cases c <;> simp [branch, sgn] at hq ⊢ <;>
      first | exact hq | (norm_num [abscissa])

/-- The two arcs: above and below the centre, or, for `b = true`, left and right of it. -/
def pair (b : Bool) : BallTangle corners signs signs_balanced where
  onCircle i := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    show (sgn i.1 * sgn i.2 * √(1 / 2)) ^ 2 + (sgn i.1 * √(1 / 2)) ^ 2 = 1
    have h1 := sgn_mul_self i.1
    have h2 := sgn_mul_self i.2
    rw [mul_pow, mul_pow, mul_pow, h, sq, sq, h1, h2]
    norm_num
  N := obj b
  emb := arcMap (obj b) (fun t u => move (time b) (branch b (row t) (abscissa u))) 0
  isEmbedding := isEmbedding_arcMap (obj b) rfl _ _
    (fun t => (move (time b)).continuous.comp
      ((contDiff_branch b (row t)).continuous.comp continuous_subtype_val)) (by
      intro t t' u u' h
      obtain ⟨h1, h2⟩ := branch_injective b ((move (time b)).injective h)
      refine ⟨by rw [eq_of_row (t := t), eq_of_row (t := t')]; simp only [h1], Subtype.ext ?_⟩
      have h3 := mul_right_cancel₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3 / 2)).ne' h2
      linarith)
  boundary i := by
    rcases i with ⟨a, c⟩
    cases c
    · refine (congrArg _ (boundary_inr_of_not_isPlus (obj b)
        (y := ((a, false) : Bool × Bool)) rfl)).trans ?_
      exact move_branch_end b a false
    · refine (congrArg _ (boundary_inr_of_isPlus (obj b)
        (y := ((a, true) : Bool × Bool)) rfl)).trans ?_
      exact move_branch_end b a true
  interior x hx := by
    obtain ⟨t, u, rfl, h0, h1⟩ := exists_of_notMem_range_boundary (obj b) rfl hx
    rw [arcMap_inl]
    have h := rho_move (time b) (branch b (row t) (abscissa u))
    obtain ⟨hz, -, hr⟩ := branch_spec b (row t) (abscissa u)
    rw [hr, sq_abscissa, rho] at h
    rw [h, show (move (time b) (branch b (row t) (abscissa u))).2 = 0 from hz]
    nlinarith
  regular := ⟨fun t => ⟨fun u => move (time b) (branch b (row t) (abscissa u)),
    (contDiff_move_at _).1.comp (contDiff_branch b _),
    fun u => Twist.deriv_homeomorph_ne (contDiff_move_at _) (contDiff_branch b _)
      (deriv_branch_ne b _ u), fun _ => rfl⟩, fun j => j.elim0⟩

/-- The pair of arcs is the image of the part of the hyperbola in the disc of radius `2`. -/
theorem range_pair (b : Bool) : range (pair b).emb = move (time b) ''
    {v | v.2 = 0 ∧ v.1.1 ^ 2 - v.1.2 ^ 2 = 2 * time b - 1 ∧ rho v ≤ 4} := by
  have hp : (0 : ℝ) < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
  ext v
  constructor
  · rintro ⟨⟨t, u⟩ | ⟨j, -⟩, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := branch_spec b (row t) (abscissa u)
      refine ⟨_, ⟨h1, h2, ?_⟩, rfl⟩
      rw [h3, sq_abscissa]
      nlinarith [u.2.1, u.2.2]
    · exact j.elim0
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨a, x, rfl⟩ := exists_branch_eq b h1 h2
    rw [(branch_spec b a x).2.2] at h3
    have hx : (x / √(3 / 2)) ^ 2 ≤ 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), div_le_one (by norm_num)]
      linarith
    obtain ⟨h4, h5⟩ := abs_le.1 (sq_le_one_iff_abs_le_one _ |>.1 hx)
    refine ⟨.inl ⟨.inr ⟨(a, false), by cases a <;> rfl⟩,
      ⟨(x / √(3 / 2) + 1) / 2, by linarith, by linarith⟩⟩, ?_⟩
    show move (time b) (branch b a (abscissa ((x / √(3 / 2) + 1) / 2))) = _
    rw [show abscissa ((x / √(3 / 2) + 1) / 2) = x by rw [abscissa]; field_simp; ring]

/-! ### The surface -/

/-- The saddle between the two pairs of arcs. -/
def surface : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (move q.2 q.1, q.2)) '' {q : ((ℝ × ℝ) × ℝ) × ℝ |
    q.1.2 = 0 ∧ rho q.1 ≤ 4 ∧ q.2 ∈ Icc 0 1 ∧ q.1.1.1 ^ 2 - q.1.1.2 ^ 2 = 2 * q.2 - 1}

theorem isClosed_surface : IsClosed surface := by
  refine (IsCompact.image ?_ ?_).isClosed
  · refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((((-2 : ℝ), (-2 : ℝ)), (0 : ℝ)),
      (0 : ℝ))) (b := (((2, 2), 0), 1))) ?_ ?_
    · have h1 : IsClosed {q : ((ℝ × ℝ) × ℝ) × ℝ | q.1.2 = 0} :=
        isClosed_eq (by fun_prop) continuous_const
      have h2 : IsClosed {q : ((ℝ × ℝ) × ℝ) × ℝ | rho q.1 ≤ 4} :=
        isClosed_le (by unfold rho; fun_prop) continuous_const
      have h3 : IsClosed {q : ((ℝ × ℝ) × ℝ) × ℝ | q.1.1.1 ^ 2 - q.1.1.2 ^ 2 = 2 * q.2 - 1} :=
        isClosed_eq (by fun_prop) (by fun_prop)
      exact h1.inter (h2.inter ((isClosed_Icc.preimage continuous_snd).inter h3))
    · rintro ⟨⟨⟨x, y⟩, z⟩, t⟩ ⟨hz, hr, ⟨h0, h1⟩, -⟩
      have hr : x ^ 2 + y ^ 2 ≤ 4 := hr
      obtain rfl : z = 0 := hz
      exact ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, le_rfl⟩, h0⟩,
        ⟨⟨⟨by nlinarith, by nlinarith⟩, le_rfl⟩, h1⟩⟩
  · exact (contDiff_move.continuous.comp continuous_swap).prodMk continuous_snd

/-- The surface lies in the ball and starts and ends with the two pairs of arcs. -/
theorem surface_spec : surface ⊆ unitBall ×ˢ Icc 0 1 ∧
    Khovanov.levelSet surface 0 = range (pair false).emb ∧
      Khovanov.levelSet surface 1 = range (pair true).emb := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨q, ⟨hz, hr, ht, -⟩, rfl⟩
    refine ⟨?_, ht⟩
    have h := rho_move q.2 q.1
    show (move q.2 q.1).1.1 ^ 2 + (move q.2 q.1).1.2 ^ 2 + (move q.2 q.1).2 ^ 2 ≤ 1
    rw [show (move q.2 q.1).2 = 0 from hz]
    rw [rho] at h
    linarith
  · rw [range_pair]
    ext v
    constructor
    · rintro ⟨⟨w, t⟩, ⟨hz, hr, -, hd⟩, h⟩
      obtain ⟨h, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨w, ⟨hz, hd, hr⟩, h⟩
    · rintro ⟨w, ⟨hz, hd, hr⟩, rfl⟩
      exact ⟨(w, 0), ⟨hz, hr, by norm_num, hd⟩, rfl⟩
  · rw [range_pair]
    ext v
    constructor
    · rintro ⟨⟨w, t⟩, ⟨hz, hr, -, hd⟩, h⟩
      obtain ⟨h, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨w, ⟨hz, hd, hr⟩, h⟩
    · rintro ⟨w, ⟨hz, hd, hr⟩, rfl⟩
      exact ⟨(w, 1), ⟨hz, hr, by norm_num, hd⟩, rfl⟩

theorem interior_unitDisc :
    interior TriangleModel.unitDisc = {x | x.1 ^ 2 + x.2 ^ 2 < 1} := by
  ext x
  obtain ⟨h1, h2⟩ := TriangleModel.mem_unitDisc x
  rw [← self_sdiff_frontier, mem_sdiff, h1, h2]
  exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨le_of_lt h, ne_of_lt h⟩⟩

/-- A point on the rim of the disc that lies on the surface at one time does so at all times. -/
theorem exists_move_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    {v : (ℝ × ℝ) × ℝ} (hz : v.2 = 0) (hr : rho v = 4)
    (hd : v.1.1 ^ 2 - v.1.2 ^ 2 = 2 * t - 1) :
    ∃ w : (ℝ × ℝ) × ℝ, (w.2 = 0 ∧ rho w = 4 ∧ w.1.1 ^ 2 - w.1.2 ^ 2 = 2 * t' - 1) ∧
      move t' w = move t v := by
  obtain ⟨w, hw⟩ := (move t').surjective (move t v)
  have h4 : rho w = 4 := by
    have h1 := rho_move t' w
    rw [hw, rho_move, hr] at h1
    linarith
  refine ⟨w, ⟨(congrArg Prod.snd hw).trans hz, h4, ?_⟩, hw⟩
  have h1 := (sq_move_rim t hr).2 (by rw [hd, slope_of_mem ht]; ring)
  rw [← hw, sq_move_rim t' h4, slope_of_mem ht'] at h1
  linarith

/-- The surface is what the standard saddle sweeps out under the diffeomorphisms, together with
the fixed ends. -/
theorem trace_eq : {q : ((ℝ × ℝ) × ℝ) × ℝ | q.2 ∈ Icc 0 1 ∧ q.1 ∈ range (pair false).emb ∧
      q.1.1 ∉ interior TriangleModel.unitDisc} ∪
    (fun q => (move q.2 q.1, 0 + (1 - 0) * q.2)) '' Khovanov.standardHandle 1 (1 / 2) (1 / 2) =
      surface := by
  rw [range_pair, interior_unitDisc]
  ext q
  constructor
  · rintro (⟨ht, ⟨v, ⟨hz, hd, hr⟩, hv⟩, hi⟩ | ⟨v, ⟨hz, hr, ht, hd⟩, rfl⟩)
    · have h4 : rho v = 4 := by
        have h1 := rho_move (time false) v
        have h2 : 1 ≤ rho q.1 := le_of_not_gt hi
        rw [hv] at h1
        linarith
      obtain ⟨w, ⟨h1, h2, h3⟩, hw⟩ := exists_move_eq (time_mem false) ht hz h4 hd
      exact ⟨(w, q.2), ⟨h1, h2.le, ht, h3⟩, Prod.ext (hw.trans hv) rfl⟩
    · refine ⟨v, ⟨hz, hr.le, by norm_num at ht; exact ht, ?_⟩, Prod.ext rfl (by ring)⟩
      simp at hd
      linarith
  · rintro ⟨⟨v, t⟩, ⟨hz, hr, ht, hd⟩, rfl⟩
    rcases hr.lt_or_eq with h | h
    · refine Or.inr ⟨(v, t), ⟨hz, h, by norm_num; exact ht, ?_⟩, Prod.ext rfl (by ring)⟩
      simp
      linarith
    · obtain ⟨w, ⟨h1, h2, h3⟩, hw⟩ := exists_move_eq ht (time_mem false) hz h hd
      refine Or.inl ⟨ht, ⟨w, ⟨h1, h3, h2.le⟩, hw⟩, fun hlt => ?_⟩
      have h4 := rho_move t v
      rw [show rho v = 4 from h] at h4
      have h5 : rho (move t v) < 1 := hlt
      linarith

end KhovanovRozansky.SaddleModel

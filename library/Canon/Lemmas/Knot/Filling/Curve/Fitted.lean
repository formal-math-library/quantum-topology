/-
The filling of a polygon by a shifted curve that fits it.
-/
import Canon.Lemmas.Knot.Filling.Path
import Canon.Lemmas.Knot.Filling.Curve.Shift
import Canon.Lemmas.Knot.Filling.Cayley.Chart

/-!
# Polygons fitted by a shifted curve

Along a transverse link `K` of the boundary `h = 0` a complex curve through the lift of `K` has
slopes `A` with `A e = z' + i ⟨X, e⟩`, where `e` is the horizontal velocity and `z'` the vertical
one at the point over `X`.  If a shifted curve passes through a nearby polygon with nearly these
slopes, moving by `v` to the left of the polygon raises the fourth coordinate by nearly `v` times
the contact value.  So the shifted curve fills the polygon, and it is clear at the clockwise edges
because these rise.

* `Knot.Filling.HasSlopes`: bounds for a link and slopes along it.
* `Knot.Filling.IsFitted`: a polygon fitted by a shifted curve.
* `Knot.Filling.IsFitted.isFilledPath`: it is filled.
-/

open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open Topology PolyLink Filter

noncomputable section

namespace Knot.Filling

/-- The projection of a difference. -/
theorem proj_sub (X Y : R3) : proj (X - Y) = proj X - proj Y := by
  apply Complex.ext <;> simp [proj]

/-- The projection of a multiple. -/
theorem proj_smul (c : ℝ) (X : R3) : proj (c • X) = c * proj X := by
  apply Complex.ext <;> simp [proj]

/-- The projection shortens. -/
theorem norm_proj_le (X : R3) : ‖proj X‖ ≤ ‖X‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, proj, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (X 2)]

/-- The area in complex coordinates. -/
theorem area2_eq_im (A B : R3) (x : ℂ × ℂ) :
    area2 A B (drop x) = (conj (proj B - proj A) * (x.1 - proj A)).im := by
  simp [area2, proj]
  ring

/-- The position along a segment in complex coordinates. -/
theorem along_eq_re (A B P : R3) (x : ℂ × ℂ) :
    along A B P (drop x) = (conj (proj B - proj A) * (x.1 - proj P)).re := by
  simp [along, proj]
  ring

variable {n : ℕ}

/-- Bounds for a link and slopes `A` of a complex curve through its lift to the boundary. -/
structure HasSlopes (K : Link (𝓡 3) R3 n) (A : Fin n → ℝ → ℂ) (m D e M : ℝ) : Prop where
  /-- The contact values have a positive bound. -/
  contact_pos : 0 < m
  /-- The bound for the speed. -/
  one_le_speed : 1 ≤ D
  /-- The horizontal speeds have a positive bound. -/
  proj_pos : 0 < e
  /-- The bound for positions and slopes. -/
  one_le : 1 ≤ M
  /-- The contact values of the velocities. -/
  contact_le : ∀ i t, m ≤ ⟪deriv (K i) t, contactDir (K i t)⟫_ℝ
  /-- The speeds. -/
  speed_le : ∀ i t, ‖deriv (K i) t‖ ≤ D
  /-- The horizontal speeds. -/
  le_proj : ∀ i t, e ≤ ‖proj (deriv (K i) t)‖
  /-- The horizontal positions. -/
  pos_le : ∀ i t, ‖proj (K i t)‖ ≤ M
  /-- The slopes. -/
  slope_le : ∀ i t, ‖A i t‖ ≤ M
  /-- The velocity of the lift is along the slope. -/
  slope_mul : ∀ i t, A i t * proj (deriv (K i) t) =
    ⟨deriv (K i) t 2, (conj (proj (K i t)) * proj (deriv (K i) t)).re⟩

/-- The smallness of `θ` that fillings need. -/
structure IsSmall (m D e M : ℝ) (θ : ℝ) : Prop where
  /-- It is positive. -/
  pos : 0 < θ
  /-- Shifts with this Lipschitz constant are homeomorphisms. -/
  le_sixteenth : θ ≤ 1 / 16
  /-- It is small against the horizontal speed. -/
  proj_small : 4 * D * θ ≤ e ^ 2
  /-- It is small against the contact values. -/
  contact_small : θ * (2 * M + 5) * D ≤ m / 2
  /-- The clockwise edges rise and carry the curve with them. -/
  rise_small : θ + (M * D + m) * (16 * D * θ / e ^ 2) ≤ m / 4

/-- The polygon `q` near `K` lies on the preimage of the zero set of `G` under the shift by `a`
and `b`, which has nearly the slopes `A` within `r` of the lift of `K`. -/
structure IsFitted (K : Link (𝓡 3) R3 n) (A : Fin n → ℝ → ℂ) (e : ℝ) (θ : NNReal)
    (G : ℂ × ℂ → ℂ) (a b : R3 → ℝ) (B : Fin n → Set ℝ) (q : Fin n → ℝ → R3) (δ r : ℝ) :
    Prop where
  /-- The function is holomorphic. -/
  contDiff : ContDiff ℂ ∞ G
  /-- Its branch points are simple. -/
  simple : ∀ x, G x = 0 → fderiv ℂ G x (0, 1) = 0 →
    fderiv ℂ G x (1, 0) ≠ 0 ∧ fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x (0, 1) ≠ 0
  /-- The shifted curve is bounded, with finitely many branch points. -/
  bounded : ∃ R, (∀ y ∈ shiftedCurve G a b, ‖shift a b y‖ ≤ R) ∧
    {x | ‖x‖ ≤ R ∧ G x = 0 ∧ fderiv ℂ G x (0, 1) = 0}.Finite
  /-- The shift of the height has a small Lipschitz constant. -/
  lip_left : LipschitzWith θ a
  /-- The shift of the fourth coordinate has a small Lipschitz constant. -/
  lip_right : LipschitzWith θ b
  /-- The range of the parameters is positive. -/
  delta_pos : 0 < δ
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The radius is small. -/
  radius_le : r ≤ θ
  /-- The edges are short. -/
  gap_le : ∀ i u v, IsGap (B i) u v → v - u ≤ δ
  /-- The chords follow the velocities. -/
  chord : ∀ i t u u', |u - t| ≤ δ → |u' - t| ≤ δ →
    ‖q i u' - q i u - (u' - u) • deriv (K i) t‖ ≤ θ * |u' - u|
  /-- The polygon is near the link. -/
  near : ∀ i t u, |u - t| ≤ δ → ‖q i u - K i t‖ ≤ θ
  /-- The polygon is on the preimage of the zero set. -/
  eq_zero : ∀ i t, G (shift a b (lift (q i t))) = 0
  /-- The shifted polygon is near the lift of the link. -/
  near_curve : ∀ i t u, |u - t| ≤ δ →
    ‖shift a b (lift (q i u)) - halfspaceLift (K i t)‖ ≤ r / 2
  /-- The slopes. -/
  sub_le : ∀ i t x x', ‖x - halfspaceLift (K i t)‖ ≤ r → ‖x' - halfspaceLift (K i t)‖ ≤ r →
    G x = 0 → G x' = 0 → ‖x'.2 - x.2 - A i t * (x'.1 - x.1)‖ ≤ θ * ‖x'.1 - x.1‖
  /-- The vertical derivative near the link. -/
  deriv_ne : ∀ i t x, ‖x - halfspaceLift (K i t)‖ ≤ r → fderiv ℂ G x (0, 1) ≠ 0
  /-- The boundary points are near the link. -/
  exists_near : ∀ y, y.2.im = 0 → G (shift a b y) = 0 → ∃ i t,
    ‖shift a b y - halfspaceLift (K i t)‖ ≤ r ∧ ‖y.1 - proj (q i t)‖ ≤ e * δ / 4

variable {K : Link (𝓡 3) R3 n} {A : Fin n → ℝ → ℂ} {m D e M : ℝ} {θ : NNReal} {G : ℂ × ℂ → ℂ}
  {a b : R3 → ℝ} {B : Fin n → Set ℝ} {q : Fin n → ℝ → R3} {δ r : ℝ}

/-- The speed is at least the horizontal speed. -/
theorem HasSlopes.proj_le_speed (hA : HasSlopes K A m D e M) (i : Fin n) : e ≤ D :=
  (hA.le_proj i 0).trans ((norm_proj_le _).trans (hA.speed_le i 0))

/-- A small `θ` is at most a quarter of the horizontal speed. -/
theorem IsSmall.le_quarter (hs : IsSmall m D e M θ) (hA : HasSlopes K A m D e M) (i : Fin n) :
    (θ : ℝ) ≤ e / 4 := by
  have h1 := mul_le_mul_of_nonneg_left (hA.proj_le_speed i) hA.proj_pos.le
  have hD : 0 < D := one_pos.trans_le hA.one_le_speed
  nlinarith [hs.proj_small]

namespace IsFitted

/-- A chord in the plane. -/
theorem norm_proj_chord_le (h : IsFitted K A e θ G a b B q δ r) {i : Fin n} {t u u' : ℝ}
    (hu : |u - t| ≤ δ) (hu' : |u' - t| ≤ δ) :
    ‖proj (q i u') - proj (q i u) - (u' - u : ℝ) * proj (deriv (K i) t)‖ ≤ θ * |u' - u| := by
  rw [← proj_sub, ← proj_smul, ← proj_sub]
  exact (norm_proj_le _).trans (h.chord i t u u' hu hu')

/-- **The foot point.**  A point of the plane near the polygon is to the side of one of its
points, seen in the direction of the link. -/
theorem exists_foot (h : IsFitted K A e θ G a b B q δ r) (hA : HasSlopes K A m D e M)
    (hs : IsSmall m D e M θ) {i : Fin n} {t : ℝ} (hq : Continuous (q i)) {w : ℂ}
    (hw : ‖w - proj (q i t)‖ ≤ e * δ / 4) :
    ∃ u v : ℝ, |u - t| ≤ 2 * ‖w - proj (q i t)‖ / e ∧
      w = proj (q i u) + v * (Complex.I * proj (deriv (K i) t)) := by
  set E := proj (deriv (K i) t) with hE
  have heE : e ≤ ‖E‖ := hA.le_proj i t
  have hE0 : 0 < ‖E‖ := hA.proj_pos.trans_le heE
  set d := ‖w - proj (q i t)‖
  have he := hA.proj_pos
  set p := 2 * d / e with hp
  have hp0 : 0 ≤ p := by positivity
  have hpe : e / 2 * p = d := by rw [hp]; field_simp
  have hpδ : p ≤ δ := by rw [hp, div_le_iff₀ he]; linarith [mul_nonneg he.le h.delta_pos.le]
  set f : ℝ → ℝ := fun u => (conj E * (proj (q i u) - w)).re with hf
  have hlow : ∀ s, |s| ≤ δ → 0 ≤ s →
      s * ‖E‖ * (e / 2) ≤ (conj E * (proj (q i (t + s)) - proj (q i t))).re ∧
      (conj E * (proj (q i (t - s)) - proj (q i t))).re ≤ -(s * ‖E‖ * (e / 2)) := fun s hsδ hs0 =>
    by
    have key : ∀ u, |u - t| = s →
        |(conj E * (proj (q i u) - proj (q i t))).re - (u - t) * ‖E‖ ^ 2| ≤ ‖E‖ * (θ * s) :=
      fun u hu => by
      have h1 := h.norm_proj_chord_le (i := i) (t := t) (u := t) (u' := u)
        (by simpa using h.delta_pos.le) (by rw [hu]; exact (le_abs_self s).trans hsδ)
      rw [hu] at h1
      have h2 : (conj E * (proj (q i u) - proj (q i t))).re - (u - t) * ‖E‖ ^ 2 =
          (conj E * (proj (q i u) - proj (q i t) - (u - t : ℝ) * E)).re := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        ring
      rw [h2]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have k1 := abs_le.1 (key (t + s) (by simp [abs_of_nonneg hs0]))
    have k2 := abs_le.1 (key (t - s) (by simp [abs_of_nonneg hs0]))
    simp only [add_sub_cancel_left, sub_sub_cancel_left] at k1 k2
    have hθ := hs.le_quarter hA i
    have hsE : s * ‖E‖ * (e / 2) + ‖E‖ * (θ * s) ≤ s * ‖E‖ ^ 2 := by
      nlinarith [mul_nonneg hs0 hE0.le]
    constructor <;> linarith
  have hcont : ContinuousOn f (Set.Icc (t - p) (t + p)) := by
    have := continuous_proj
    have : Continuous f := by rw [hf]; fun_prop
    exact this.continuousOn
  have hwE : |(conj E * (w - proj (q i t))).re| ≤ ‖E‖ * d :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  obtain ⟨k1, k2⟩ := hlow p (by rwa [abs_of_nonneg hp0]) hp0
  have hpE : p * ‖E‖ * (e / 2) = ‖E‖ * d := by rw [← hpe]; ring
  rw [hpE] at k1 k2
  have hfsub : ∀ u, f u =
      (conj E * (proj (q i u) - proj (q i t))).re - (conj E * (w - proj (q i t))).re := fun u => by
    simp only [hf, mul_sub, Complex.sub_re]
    ring
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (by linarith) hcont
    (show (0 : ℝ) ∈ Set.Icc (f (t - p)) (f (t + p)) from
      ⟨by rw [hfsub]; linarith [(abs_le.1 hwE).1], by rw [hfsub]; linarith [(abs_le.1 hwE).2]⟩)
  refine ⟨u, (conj E * (w - proj (q i u))).im / ‖E‖ ^ 2,
    abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  have hre : (conj E * (w - proj (q i u))).re = 0 := by
    simp only [hf, mul_sub, Complex.sub_re] at hu0 ⊢
    linarith
  have hn : (‖E‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hE0 2).ne'
  have hz : conj E * (w - proj (q i u)) =
      ((conj E * (w - proj (q i u))).im : ℂ) * Complex.I :=
    Complex.ext (by simp [hre]) (by simp)
  have hEE : conj E * E = (‖E‖ : ℂ) ^ 2 := by rw [← Complex.mul_conj', mul_comm]
  have hc : conj E ≠ 0 := fun h0 => by
    rw [map_eq_zero] at h0
    rw [h0, norm_zero] at hE0
    exact lt_irrefl _ hE0
  refine eq_add_of_sub_eq' (mul_left_cancel₀ hc ?_)
  rw [Complex.ofReal_div, Complex.ofReal_pow]
  calc conj E * (w - proj (q i u))
      = ((conj E * (w - proj (q i u))).im : ℂ) * Complex.I * ((‖E‖ : ℂ) ^ 2 / (‖E‖ : ℂ) ^ 2) := by
        rw [div_self hn, mul_one]
        exact hz
    _ = _ := by
      rw [← hEE]
      ring

/-- **Beside the polygon.**  Moving by `v` to the left along the shifted curve changes the fourth
coordinate by a positive multiple of `v` and the height by at most a multiple of it. -/
theorem beside (h : IsFitted K A e θ G a b B q δ r) (hA : HasSlopes K A m D e M)
    (hs : IsSmall m D e M θ) {i : Fin n} {t u v : ℝ} (hu : |u - t| ≤ δ) {y : ℂ × ℂ}
    (hy0 : G (shift a b y) = 0) (hy : ‖shift a b y - halfspaceLift (K i t)‖ ≤ r)
    (hfst : y.1 = proj (q i u) + v * (Complex.I * proj (deriv (K i) t))) :
    (0 ≤ y.2.im ↔ 0 ≤ v) ∧ (y.2.im = 0 → y = lift (q i u)) ∧
      |y.2.re - q i u 2| ≤ (M * D + m) * |v| := by
  set E := proj (deriv (K i) t) with hE
  set W := proj (K i t) with hW
  set y₀ := lift (q i u) with hy₀def
  have hy₀ : ‖shift a b y₀ - halfspaceLift (K i t)‖ ≤ r :=
    (h.near_curve i t u hu).trans (by linarith [h.radius_pos])
  have hd := h.sub_le i t _ _ hy₀ hy (h.eq_zero i u) hy0
  simp only [shift_fst] at hd
  have hθ1 : θ ≤ 1 / 16 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact hs.le_sixteenth
  have hfst' : ∀ z : ℂ × ℂ, ‖shift a b z - halfspaceLift (K i t)‖ ≤ r → ‖z.1 - W‖ ≤ r :=
    fun z hz => (norm_fst_le (shift a b z - halfspaceLift (K i t))).trans hz
  obtain ⟨hre, him⟩ := abs_shift_sub_le hθ1 h.lip_left h.lip_right (hA.slope_le i t) (W := W)
    (k := θ) (by linarith [hs.le_sixteenth]) (hfst' y₀ hy₀) (hfst' y hy) hd
  have hu' : y.1 - y₀.1 = v * (Complex.I * E) := by rw [hfst]; simp [hy₀def, lift]
  rw [hu'] at hre him
  simp only [hy₀def, lift_snd_im, lift_snd_re, sub_zero] at hre him
  have hnorm : ‖(v : ℂ) * (Complex.I * E)‖ ≤ |v| * D := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_proj_le _).trans (hA.speed_le i t)) (abs_nonneg v)
  have hm := hA.contact_le i t
  have eAv : A i t * (v * (Complex.I * E)) = v * (Complex.I * (A i t * E)) := by ring
  have eim : (A i t * (v * (Complex.I * E))).im - (conj W * (v * (Complex.I * E))).re =
      v * ⟪deriv (K i) t, contactDir (K i t)⟫_ℝ := by
    rw [eAv, hA.slope_mul, inner_contactDir]
    simp [hE, hW, proj]
    ring
  rw [eim] at him
  have hM : 0 ≤ M := zero_le_one.trans hA.one_le
  have hθ0 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have hσ : θ + r + θ * (2 * M + 3) ≤ θ * (2 * M + 5) := by linarith [h.radius_le]
  have him' : |y.2.im - v * ⟪deriv (K i) t, contactDir (K i t)⟫_ℝ| ≤ m / 2 * |v| := by
    refine him.trans ((mul_le_mul hσ hnorm (norm_nonneg _) (by positivity)).trans ?_)
    have := mul_le_mul_of_nonneg_left hs.contact_small (abs_nonneg v)
    linarith
  obtain ⟨him1, him2⟩ := abs_le.1 him'
  have hm0 := hA.contact_pos
  have hre' : |y.2.re - q i u 2| ≤ (M * D + m) * |v| := by
    have hA1 : |(A i t * (v * (Complex.I * E))).re| ≤ M * (|v| * D) :=
      (Complex.abs_re_le_norm _).trans
        (by rw [norm_mul]; exact mul_le_mul (hA.slope_le i t) hnorm (norm_nonneg _) hM)
    have h1 : (θ + θ * (2 * M + 3)) * ‖(v : ℂ) * (Complex.I * E)‖ ≤ m * |v| := by
      refine (mul_le_mul (show θ + θ * (2 * M + 3) ≤ θ * (2 * M + 5) by linarith) hnorm
        (norm_nonneg _) (by positivity)).trans ?_
      have := mul_le_mul_of_nonneg_left hs.contact_small (abs_nonneg v)
      linarith [mul_nonneg hm0.le (abs_nonneg v)]
    have h2 := abs_sub_abs_le_abs_sub (y.2.re - q i u 2) (A i t * (v * (Complex.I * E))).re
    linarith
  refine ⟨?_, fun h0 => ?_, hre'⟩
  · rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at him1 him2
      exact ⟨fun _ => hv, fun _ => by nlinarith⟩
    · rw [abs_of_nonpos hv] at him1 him2
      constructor <;> intro h1 <;> nlinarith
  · have hv : v = 0 := by
      rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hv] at him1
        nlinarith
      · rw [abs_of_nonpos hv] at him2
        nlinarith
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [hfst, hv, hy₀def, lift]
    · rw [hv, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hre'
      simp [hy₀def, hre']
    · simp [hy₀def, h0]

/-- Near a point over the polygon the shifted curve is beside the polygon. -/
theorem eventually_beside (h : IsFitted K A e θ G a b B q δ r) (hA : HasSlopes K A m D e M)
    (hs : IsSmall m D e M θ) (i : Fin n) (t : ℝ) (hq : Continuous (q i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (lift (q i t)), G (shift a b y) = 0 → ∃ u v : ℝ,
      |u - t| < ε ∧ |u - t| ≤ δ ∧
      y.1 = proj (q i u) + v * (Complex.I * proj (deriv (K i) t)) ∧
      (0 ≤ y.2.im ↔ 0 ≤ v) ∧ |y.2.re - q i u 2| ≤ (M * D + m) * |v| := by
  have he := hA.proj_pos
  have hd := h.delta_pos
  have hθ1 : θ ≤ 1 / 16 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact hs.le_sixteenth
  have hcont : Continuous (shift a b) := by
    rw [← show (shiftHomeomorph hθ1 h.lip_left h.lip_right : ℂ × ℂ → ℂ × ℂ) = shift a b from
      funext (shiftHomeomorph_apply hθ1 h.lip_left h.lip_right)]
    exact Homeomorph.continuous _
  have h1 : ∀ᶠ y in 𝓝 (lift (q i t)), ‖shift a b y - halfspaceLift (K i t)‖ < r :=
    ((hcont.sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const
      ((h.near_curve i t t (by simpa using hd.le)).trans_lt (half_lt_self h.radius_pos))
  have h2 : ∀ᶠ y in 𝓝 (lift (q i t)), ‖y.1 - proj (q i t)‖ < min (e * δ / 4) (e * ε / 2) :=
    ((continuous_fst.sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const
      (by simpa [lift] using lt_min (by positivity : 0 < e * δ / 4) (by positivity))
  filter_upwards [h1, h2] with y hy1 hy2 hy0
  obtain ⟨g1, g2⟩ := lt_min_iff.1 hy2
  obtain ⟨u, v, hu, hfst⟩ := h.exists_foot hA hs hq g1.le
  have hue : |u - t| < ε := hu.trans_lt (by rw [div_lt_iff₀ he]; linarith)
  have hud : |u - t| ≤ δ := hu.trans (by rw [div_le_iff₀ he]; linarith [mul_pos he hd])
  obtain ⟨k1, -, k3⟩ := h.beside hA hs hud hy0 hy1.le hfst
  exact ⟨u, v, hue, hud, hfst, k1, k3⟩

end IsFitted

/-- The area and the position of a point beside an edge, per unit of the parameter: `f` is the
direction of the edge and `ρ` the offset of the foot point. -/
theorem side_bounds {E f ρ : ℂ} {x v θ D e : ℝ} (hE : ‖E‖ ≤ D) (he : e ≤ ‖E‖) (he0 : 0 ≤ e)
    (hθ : θ ≤ e / 4) (hf : ‖f - E‖ ≤ θ) (hρ : ‖ρ - x * E‖ ≤ θ * |x|) (hv : 0 ≤ v) :
    v * (e ^ 2 / 2) - 3 * D * θ * |x| ≤ (conj f * (ρ + v * (Complex.I * E))).im ∧
      |(conj f * (ρ + v * (Complex.I * E))).re| ≤ 4 * D ^ 2 * (|x| + v) := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hf
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hE
  have hf' : ‖f‖ ≤ D + θ := by linarith [norm_sub_norm_le f E]
  have hρ' : ‖ρ‖ ≤ (D + θ) * |x| := by
    have h1 := norm_sub_norm_le ρ (x * E)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [mul_le_mul_of_nonneg_left hE (abs_nonneg x)]
  have hθD : θ ≤ D / 4 := by linarith
  constructor
  · have e1 : (conj f * (ρ + v * (Complex.I * E))).im =
        (conj E * (ρ - x * E)).im + (conj (f - E) * ρ).im +
          v * (‖E‖ ^ 2 + (conj (f - E) * E).re) := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have b1 : |(conj E * (ρ - x * E)).im| ≤ D * (θ * |x|) :=
      (Complex.abs_im_le_norm _).trans (by
        rw [norm_mul, Complex.norm_conj]; exact mul_le_mul hE hρ (norm_nonneg _) hD0)
    have b2 : |(conj (f - E) * ρ).im| ≤ θ * ((D + θ) * |x|) :=
      (Complex.abs_im_le_norm _).trans (by
        rw [norm_mul, Complex.norm_conj]; exact mul_le_mul hf hρ' (norm_nonneg _) hθ0)
    have b3 : |(conj (f - E) * E).re| ≤ θ * ‖E‖ :=
      (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    have b4 : e ^ 2 / 2 ≤ ‖E‖ ^ 2 - θ * ‖E‖ := by nlinarith
    rw [e1]
    have b5 : v * (e ^ 2 / 2) ≤ v * (‖E‖ ^ 2 + (conj (f - E) * E).re) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 b3).1]) hv
    have b6 := mul_le_mul_of_nonneg_left hθD (mul_nonneg hθ0 (abs_nonneg x))
    linarith [(abs_le.1 b1).1, (abs_le.1 b2).1, mul_nonneg (mul_nonneg hD0 hθ0) (abs_nonneg x)]
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    refine (mul_le_mul hf' (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hv]
    have h1 : ‖ρ‖ + v * ‖E‖ ≤ (D + θ) * (|x| + v) := by
      linarith [mul_le_mul_of_nonneg_left hE hv, mul_nonneg hθ0 hv]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h2 : (D + θ) * (D + θ) ≤ 4 * D ^ 2 := by nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

namespace IsFitted

variable {γ μ C : ℝ}

/-- The direction of an edge is near the velocity of the link at each of its points. -/
theorem norm_edge_sub_le (h : IsFitted K A e θ G a b B q δ r) {i : Fin n} {u v : ℝ}
    (hg : IsGap (B i) u v) {t : ℝ} (ht : t ∈ Set.Icc u v) :
    ‖q i v - q i u - (v - u) • deriv (K i) t‖ ≤ θ * (v - u) := by
  have := h.gap_le i u v hg
  have h1 := h.chord i t u v (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1, h.delta_pos]⟩)
    (abs_le.2 ⟨by linarith [ht.2, h.delta_pos], by linarith [ht.1]⟩)
  rwa [abs_of_pos (sub_pos.2 hg.2.2.1)] at h1

/-- **Along a clockwise edge the link rises.** -/
theorem le_vertical (h : IsFitted K A e θ G a b B q δ r) (hA : HasSlopes K A m D e M)
    (hs : IsSmall m D e M θ) {i : Fin n} {u v : ℝ} (hg : IsGap (B i) u v)
    (hneg : cross2 (q i u) (q i v) < 0) {t : ℝ} (ht : t ∈ Set.Icc u v) :
    m / 2 ≤ deriv (K i) t 2 := by
  have hL := sub_pos.2 hg.2.2.1
  have h1 := h.norm_edge_sub_le hg ht
  have hnear : ‖q i u - K i t‖ ≤ θ := h.near i t u
    (abs_le.2 ⟨by linarith [ht.2, h.gap_le i u v hg], by linarith [ht.1, h.delta_pos]⟩)
  set V := deriv (K i) t
  have e1 : cross2 (q i u) (q i v) = (v - u) * cross2 (K i t) V +
      (v - u) * cross2 (q i u - K i t) V + cross2 (q i u) (q i v - q i u - (v - u) • V) := by
    simp [cross2]
    ring
  have hc2 : ∀ X Y : R3, |cross2 X Y| ≤ ‖proj X‖ * ‖Y‖ := fun X Y => by
    have e2 : cross2 X Y = (conj (proj X) * proj Y).im := by simp [cross2, proj]; ring
    rw [e2]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_proj_le Y) (norm_nonneg _)
  have b1 : |cross2 (q i u - K i t) V| ≤ θ * D :=
    (hc2 _ _).trans (mul_le_mul ((norm_proj_le _).trans hnear) (hA.speed_le i t) (norm_nonneg _)
      θ.coe_nonneg)
  have hqu : ‖proj (q i u)‖ ≤ M + θ := by
    have h2 := (norm_proj_le _).trans hnear
    rw [proj_sub] at h2
    linarith [norm_sub_norm_le (proj (q i u)) (proj (K i t)), hA.pos_le i t]
  have b2 : |cross2 (q i u) (q i v - q i u - (v - u) • V)| ≤ (M + θ) * (θ * (v - u)) :=
    (hc2 _ _).trans (mul_le_mul hqu h1 (norm_nonneg _) (by linarith [hA.one_le, θ.coe_nonneg]))
  have hc : cross2 (K i t) V < θ * D + (M + θ) * θ := by
    refine (mul_lt_mul_iff_right₀ hL).1 ?_
    linarith [mul_le_mul_of_nonneg_left (neg_abs_le (cross2 (q i u - K i t) V)) hL.le,
      mul_le_mul_of_nonneg_left b1 hL.le, (abs_le.1 b2).1]
  have e3 : ⟪V, contactDir (K i t)⟫_ℝ = V 2 + cross2 (K i t) V := by
    rw [inner_contactDir, cross2]
    ring
  have hm := hA.contact_le i t
  have hD := hA.one_le_speed
  have hM := hA.one_le
  have hbound : θ * D + (M + θ) * θ ≤ θ * (2 * M + 5) * D := by
    have hθ := hs.le_sixteenth
    have h3 := mul_le_mul_of_nonneg_left hD
      (mul_nonneg θ.coe_nonneg (by linarith : (0 : ℝ) ≤ 2 * M + 4))
    have h4 := mul_le_mul_of_nonneg_left hθ θ.coe_nonneg
    have h5 := mul_nonneg θ.coe_nonneg (by linarith : (0 : ℝ) ≤ M + 3)
    linarith
  linarith [hs.contact_small]

/-- A polygon fitted by a shifted curve has the preimage as a sheet along it. -/
theorem sheetAt (h : IsFitted K A e θ G a b B q δ r) (hs : IsSmall m D e M θ) (i : Fin n) (t : ℝ) :
    SheetAt (shift a b ⁻¹' {x | G x = 0}) (lift (q i t)) Set.univ :=
  sheetAt_preimage h.contDiff
    (by rw [← NNReal.coe_le_coe]; push_cast; exact hs.le_sixteenth)
    h.lip_left h.lip_right (h.eq_zero i t) (h.deriv_ne i t _
      ((h.near_curve i t t (by simpa using h.delta_pos.le)).trans (by linarith [h.radius_pos])))

/-- A point beside an edge, in the direction `f` of the edge per unit of the parameter. -/
theorem exists_edge_dir (h : IsFitted K A e θ G a b B q δ r) (htr : IsTransPath B γ μ C q)
    {i : Fin n} {c d t u : ℝ} (v : ℝ) {y : ℂ × ℂ} (hg : IsGap (B i) c d) (ht : t ∈ Set.Icc c d)
    (hy : y.1 = proj (q i u) + v * (Complex.I * proj (deriv (K i) t))) :
    ∃ f, ‖f - proj (deriv (K i) t)‖ ≤ θ ∧
      (u ∈ Set.Icc c d → proj (q i u) - proj (q i t) = (u - t : ℝ) * f) ∧
      area2 (q i c) (q i d) (drop y) = (d - c) * (conj f *
        (proj (q i u) - proj (q i t) + v * (Complex.I * proj (deriv (K i) t)))).im ∧
      along (q i c) (q i d) (q i t) (drop y) = (d - c) * (conj f *
        (proj (q i u) - proj (q i t) + v * (Complex.I * proj (deriv (K i) t)))).re := by
  have hL := sub_pos.2 hg.2.2.1
  set f := (proj (q i d) - proj (q i c)) / (d - c : ℝ) with hf
  have hLf : proj (q i d) - proj (q i c) = (d - c : ℝ) * f := by
    rw [hf, mul_div_cancel₀]
    exact_mod_cast hL.ne'
  have hline : ∀ s ∈ Set.Icc c d, proj (q i s) - proj (q i c) = (s - c : ℝ) * f := fun s hs => by
    rw [← proj_sub, htr.apply_of_gap hg hs, add_sub_cancel_left, proj_smul, proj_sub, hLf,
      ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hL.ne']
  refine ⟨f, ?_, fun hu => ?_, ?_, ?_⟩
  · have h1 := (norm_proj_le _).trans (h.norm_edge_sub_le hg ht)
    rw [proj_sub, proj_sub, proj_smul, hLf, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hL.le, mul_comm (θ : ℝ)] at h1
    exact le_of_mul_le_mul_left h1 hL
  · have h1 := hline u hu
    have h2 := hline t ht
    push_cast at h1 h2 ⊢
    linear_combination h1 - h2
  · rw [area2_eq_im, hLf, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, hy]
    congr 1
    have h2 := hline t ht
    rw [show proj (q i u) + v * (Complex.I * proj (deriv (K i) t)) - proj (q i c) =
      (proj (q i u) - proj (q i t) + v * (Complex.I * proj (deriv (K i) t))) +
        (t - c : ℝ) * f by linear_combination h2, mul_add, Complex.add_im]
    simp
    ring
  · rw [along_eq_re, hLf, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, hy]
    congr 2
    ring

/-- **Beside an edge with the foot point on it.** -/
theorem exists_side (h : IsFitted K A e θ G a b B q δ r) (hA : HasSlopes K A m D e M)
    (hs : IsSmall m D e M θ) (htr : IsTransPath B γ μ C q)
    {i : Fin n} {c d t u : ℝ} (v : ℝ) {y : ℂ × ℂ} (hg : IsGap (B i) c d) (ht : t ∈ Set.Icc c d)
    (hu : u ∈ Set.Icc c d) (hy : y.1 = proj (q i u) + v * (Complex.I * proj (deriv (K i) t))) :
    ∃ k, e ^ 2 / 2 ≤ k ∧ area2 (q i c) (q i d) (drop y) = (d - c) * (v * k) ∧
      (t ≤ u → 0 ≤ v → -along (q i c) (q i d) (q i t) (drop y) ≤ (d - c) * (v * (θ * D))) ∧
      (u ≤ t → 0 ≤ v → along (q i c) (q i d) (q i t) (drop y) ≤ (d - c) * (v * (θ * D))) := by
  have he := hA.proj_pos
  obtain ⟨f, hf, hlin, harea, halong⟩ := h.exists_edge_dir htr v hg ht hy
  rw [hlin hu] at harea halong
  set E := proj (deriv (K i) t) with hE
  refine ⟨(conj f * E).re, ?_, ?_, ?_⟩
  · have e1 : (conj f * E).re = ‖E‖ ^ 2 + (conj (f - E) * E).re := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have b3 : |(conj (f - E) * E).re| ≤ θ * ‖E‖ := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    rw [e1]
    nlinarith [hA.le_proj i t, hs.le_quarter hA i, (abs_le.1 b3).1]
  · rw [harea]
    congr 1
    simp
    ring
  · have e2 : (conj f * ((u - t : ℝ) * f + v * (Complex.I * E))).re =
        (u - t) * Complex.normSq f + v * (conj (f - E) * (Complex.I * E)).re := by
      simp [Complex.normSq_apply]
      ring
    have b : |(conj (f - E) * (Complex.I * E)).re| ≤ θ * D := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul hf ((norm_proj_le _).trans (hA.speed_le i t)) (norm_nonneg _)
        θ.coe_nonneg)
    rw [halong, e2]
    have hL := (sub_pos.2 hg.2.2.1).le
    constructor <;> intro hut hv
    · rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hL
      linarith [mul_nonneg (sub_nonneg.2 hut) (Complex.normSq_nonneg f),
        mul_le_mul_of_nonneg_left (abs_le.1 b).1 hv]
    · refine mul_le_mul_of_nonneg_left ?_ hL
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hut) (Complex.normSq_nonneg f),
        mul_le_mul_of_nonneg_left (abs_le.1 b).2 hv]

/-- **In a thin cone on the right** the foot point has moved, further than the point to its
side. -/
theorem le_of_mem_cone (h : IsFitted K A e θ G a b B q δ r) (hA : HasSlopes K A m D e M)
    (hs : IsSmall m D e M θ) (htr : IsTransPath B γ μ C q)
    {i : Fin n} {c d t u v : ℝ} {y : ℂ × ℂ} (hg : IsGap (B i) c d) (ht : t ∈ Set.Icc c d)
    (hut : |u - t| ≤ δ) (hy : y.1 = proj (q i u) + v * (Complex.I * proj (deriv (K i) t)))
    (hv : 0 ≤ v)
    (hlt : area2 (q i c) (q i d) (drop y) <
      θ / (4 * D) * |along (q i c) (q i d) (q i t) (drop y)|) :
    v ≤ 16 * D * θ / e ^ 2 * |u - t| ∧ u ≠ t := by
  have he := hA.proj_pos
  have hD : 0 < D := one_pos.trans_le hA.one_le_speed
  have hθ0 := hs.pos
  set δ' := (θ : ℝ) / (4 * D) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set τ := 16 * D * θ / e ^ 2 with hτ
  obtain ⟨f, hf, -, harea, halong⟩ := h.exists_edge_dir htr v hg ht hy
  have hL := sub_pos.2 hg.2.2.1
  have hρ := h.norm_proj_chord_le (i := i) (t := t) (u := t) (u' := u)
    (by simpa using h.delta_pos.le) hut
  obtain ⟨k1, k2⟩ := side_bounds ((norm_proj_le _).trans (hA.speed_le i t)) (hA.le_proj i t)
    he.le (hs.le_quarter hA i) hf hρ hv
  rw [harea, halong, abs_mul, abs_of_pos hL, mul_left_comm δ' (d - c)] at hlt
  have h1 := (lt_of_mul_lt_mul_left hlt hL.le).trans_le (mul_le_mul_of_nonneg_left k2 hδ'0.le)
  have e4 : δ' * (4 * D ^ 2 * (|u - t| + v)) = D * θ * (|u - t| + v) := by
    rw [hδ']
    field_simp
  rw [e4] at h1
  have h2 := mul_le_mul_of_nonneg_left hs.proj_small hv
  have h3 : v * (e ^ 2 / 4) < 4 * D * θ * |u - t| := by linarith
  have h4 : v < τ * |u - t| := by
    rw [hτ, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  exact ⟨h4.le, fun he' => by
    rw [he', sub_self, abs_zero, mul_zero] at h4
    linarith⟩

/-- **The height beside a clockwise edge** in such a cone follows the foot point. -/
theorem height_lt (h : IsFitted K A e θ G a b B q δ r) (hA : HasSlopes K A m D e M)
    (hs : IsSmall m D e M θ) {i : Fin n} {c d t u v z : ℝ} (hg : IsGap (B i) c d)
    (hneg : cross2 (q i c) (q i d) < 0) (ht : t ∈ Set.Icc c d) (hut : |u - t| ≤ δ) (hv : 0 ≤ v)
    (hvτ : v ≤ 16 * D * θ / e ^ 2 * |u - t|) (hz : |z - q i u 2| ≤ (M * D + m) * |v|) :
    (u < t → z < q i t 2) ∧ (t < u → q i t 2 < z) := by
  have hD : 0 < D := one_pos.trans_le hA.one_le_speed
  set τ := 16 * D * θ / e ^ 2 with hτ
  have hrise := h.le_vertical hA hs hg hneg ht
  have hm0 := hA.contact_pos
  have hc := (abs_apply_le_norm _ 2).trans
    (h.chord i t t u (by simpa using h.delta_pos.le) hut)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
  rw [abs_of_nonneg hv] at hz
  have hbig : 0 ≤ M * D + m := by
    have := hA.one_le
    positivity
  have h1 := mul_le_mul_of_nonneg_left hvτ hbig
  have h2 := mul_le_mul_of_nonneg_right hs.rise_small (abs_nonneg (u - t))
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  rw [← hτ] at h2
  constructor <;> intro hlt
  · rw [abs_of_neg (sub_neg.2 hlt)] at h1 h2 hc1 hc2
    linarith [mul_pos hm0 (sub_pos.2 hlt), mul_le_mul_of_nonneg_right hrise (sub_pos.2 hlt).le]
  · rw [abs_of_pos (sub_pos.2 hlt)] at h1 h2 hc1 hc2
    linarith [mul_pos hm0 (sub_pos.2 hlt), mul_le_mul_of_nonneg_right hrise (sub_pos.2 hlt).le]

/-- **A fitted polygon is filled by the shifted curve.** -/
theorem isFilledPath (h : IsFitted K A e θ G a b B q δ r) (hA : HasSlopes K A m D e M)
    (hs : IsSmall m D e M θ) (htr : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ i u v, IsGap (B i) u v → cross2 (q i u) (q i v) ≠ 0) :
    IsFilledPath B γ μ C q := by
  have hθ1 : θ ≤ 1 / 16 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact hs.le_sixteenth
  have hθ0 := hs.pos
  have he := hA.proj_pos
  have hD : 0 < D := one_pos.trans_le hA.one_le_speed
  obtain ⟨R, hR, hfin⟩ := h.bounded
  set S := shiftedCurve G a b
  have hmem : ∀ i t, lift (q i t) ∈ S := fun i t => ⟨by simp, h.eq_zero i t⟩
  set δ' := (θ : ℝ) / (4 * D) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  refine ⟨htr, hinj, hne, ⟨S, δ', hδ'0, ⟨finite_pathEdges htr,
    isCompact_shiftedCurve h.contDiff.continuous hθ1 h.lip_left h.lip_right hR,
    fun y hy => hy.1, ?_, fun y hy hpos =>
      (inner_shiftedCurve h.contDiff hθ1 h.lip_left h.lip_right h.simple hy hpos).imp_right
        And.left,
    finite_branch_shiftedCurve h.contDiff hθ1 h.lip_left h.lip_right h.simple hR hfin, ?_, ?_⟩,
    ?_⟩, ?_⟩
  · -- the boundary
    rw [carrier_pathEdges htr]
    refine subset_antisymm ?_ ?_
    · rintro y ⟨hy, h0⟩
      obtain ⟨i, t, hr, hw⟩ := h.exists_near y h0 hy.2
      obtain ⟨u, v, hu, hfst⟩ := h.exists_foot hA hs (htr.continuous i) hw
      have hud : |u - t| ≤ δ := hu.trans (by
        rw [div_le_iff₀ he]; linarith [mul_pos he h.delta_pos])
      exact ⟨q i u, Set.mem_iUnion.2 ⟨i, u, rfl⟩, ((h.beside hA hs hud hy.2 hr hfst).2.1 h0).symm⟩
    · rintro - ⟨X, hX, rfl⟩
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hX
      exact ⟨hmem i t, by simp⟩
  · -- the edges
    rintro - ⟨i, c, d, hg, rfl⟩ X hX
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSegment_iff.1 hX
    have hL := sub_pos.2 hg.2.2.1
    set t := c + s * (d - c) with ht
    have htI : c < t ∧ t < d := ⟨by nlinarith, by nlinarith⟩
    have hqt : q i c + s • (q i d - q i c) = q i t := by
      rw [htr.apply_of_gap hg ⟨htI.1.le, htI.2.le⟩, ht, add_sub_cancel_left, mul_div_assoc,
        div_self hL.ne', mul_one]
    rw [hqt]
    obtain ⟨σ, U, hU, N, hN, hσ, hσ0, hS⟩ := h.sheetAt hs i t
    obtain ⟨U', hU', N', hN', hsub⟩ := exists_prod_subset ((h.eventually_beside hA hs i t
      (htr.continuous i) (ε := min (t - c) (d - t))
      (lt_min (sub_pos.2 htI.1) (sub_pos.2 htI.2))))
    have hleft : ∀ w p, (w, p) ∈ U' ×ˢ N' → G (shift a b (w, p)) = 0 →
        (0 ≤ p.im ↔ w ∈ leftHalf (q i c) (q i d)) := fun w p hwp h0 => by
      obtain ⟨u, v, hu, -, hfst, hsign, -⟩ := hsub hwp h0
      obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
      obtain ⟨k, hk, harea, -, -⟩ := h.exists_side hA hs htr v hg ⟨htI.1.le, htI.2.le⟩
        (show u ∈ Set.Icc c d from ⟨by linarith [min_le_left (t - c) (d - t)],
          by linarith [min_le_right (t - c) (d - t)]⟩) hfst
      have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
      rw [leftHalf, Set.mem_ofPred_eq, show drop (w, (0 : ℂ)) = drop (w, 0) from rfl,
        ← area2_drop _ _ (w, p), harea]
      refine hsign.trans ⟨fun hv => mul_nonneg hL.le (mul_nonneg hv hk0.le), fun hv => ?_⟩
      exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right hv hL) hk0
    have hcts : ContinuousAt σ (lift (q i t)).1 := by
      rw [Set.inter_univ] at hσ
      exact hσ.continuousAt hU
    have hUσ : U ∩ U' ∩ σ ⁻¹' N' ∈ 𝓝 (lift (q i t)).1 :=
      inter_mem (inter_mem hU hU') (hcts.preimage_mem_nhds (by rwa [hσ0]))
    refine ⟨σ, _, hUσ, N ∩ N', inter_mem hN hN', hσ.mono fun w hw => ⟨hw.1.1.1, trivial⟩, hσ0,
      fun w hw p hp => ⟨fun hS' => ⟨?_, ((hS w hw.1.1 p hp.1).1 hS'.2).2⟩, ?_⟩⟩
    · exact (hleft w p ⟨hw.1.2, hp.2⟩ hS'.2).1 hS'.1
    · rintro ⟨hwH, rfl⟩
      have h0 := (hS w hw.1.1 _ hp.1).2 ⟨trivial, rfl⟩
      exact ⟨(hleft w _ ⟨hw.1.2, hp.2⟩ h0).2 hwH, h0⟩
  · -- the vertices
    rintro - ⟨i, c, d, -, rfl⟩ v hv
    obtain ⟨t, rfl⟩ : ∃ t, v = q i t := by
      rcases hv with rfl | rfl
      exacts [⟨c, rfl⟩, ⟨d, rfl⟩]
    obtain ⟨N, hN, huniq⟩ := (h.sheetAt hs i t).exists_injective
    exact ⟨N, hN, fun w p p' hp hpN hp' hpN' hne' =>
      absurd (huniq w p p' hp.2 hpN hp'.2 hpN') hne'⟩
  · -- the clockwise edges are clear
    intro i c d hg hneg X hX
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hX
    have hL := sub_pos.2 hg.2.2.1
    set t := c + s * (d - c) with ht
    have htI : t ∈ Set.Icc c d := ⟨by nlinarith, by nlinarith⟩
    have hqt : q i c + s • (q i d - q i c) = q i t := by
      rw [htr.apply_of_gap hg htI, ht, add_sub_cancel_left, mul_div_assoc, div_self hL.ne',
        mul_one]
    rw [hqt]
    have hflat : ∀ k v, e ^ 2 / 2 ≤ k → 0 ≤ v → δ' * (v * (θ * D)) ≤ v * k := fun k v hk hv => by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hk) hv
      have e4 : δ' * (θ * D) = θ * θ / 4 := by rw [hδ']; field_simp
      rw [e4]
      have hθe := hs.le_quarter hA i
      nlinarith
    constructor
    · intro hne'
      have htd : t < d := htI.2.lt_of_ne fun e' => hne' (by rw [e'])
      filter_upwards [h.eventually_beside hA hs i t (htr.continuous i) (sub_pos.2 htd)]
        with y hy hyS hlt
      obtain ⟨u, v, hu, hud, hfst, hsign, hz⟩ := hy hyS.2
      have hv := hsign.1 hyS.1
      have hlt' : area2 (q i c) (q i d) (drop y) <
          δ' * |along (q i c) (q i d) (q i t) (drop y)| :=
        hlt.trans_le (mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) (neg_le_abs _)) hδ'0.le)
      obtain ⟨hvτ, hne''⟩ := h.le_of_mem_cone hA hs htr hg htI hud hfst hv hlt'
      refine (h.height_lt hA hs hg hneg htI hud hv hvτ hz).1 (lt_of_not_ge fun htu => ?_)
      obtain ⟨k, hk, harea, hneg', -⟩ := h.exists_side hA hs htr v hg htI
        ⟨htI.1.trans htu, by linarith [(abs_lt.1 hu).2]⟩ hfst
      have h0 : max 0 (-along (q i c) (q i d) (q i t) (drop y)) ≤ (d - c) * (v * (θ * D)) :=
        max_le (mul_nonneg hL.le (mul_nonneg hv (by positivity))) (hneg' htu hv)
      rw [harea] at hlt
      linarith [mul_le_mul_of_nonneg_left h0 hδ'0.le,
        mul_le_mul_of_nonneg_left (hflat k v hk hv) hL.le]
    · intro hne'
      have htc : c < t := htI.1.lt_of_ne fun e' => hne' (by rw [← e'])
      filter_upwards [h.eventually_beside hA hs i t (htr.continuous i) (sub_pos.2 htc)]
        with y hy hyS hlt
      obtain ⟨u, v, hu, hud, hfst, hsign, hz⟩ := hy hyS.2
      have hv := hsign.1 hyS.1
      have hlt' : area2 (q i c) (q i d) (drop y) <
          δ' * |along (q i c) (q i d) (q i t) (drop y)| :=
        hlt.trans_le (mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) (le_abs_self _)) hδ'0.le)
      obtain ⟨hvτ, hne''⟩ := h.le_of_mem_cone hA hs htr hg htI hud hfst hv hlt'
      refine (h.height_lt hA hs hg hneg htI hud hv hvτ hz).2 (lt_of_not_ge fun hut => ?_)
      obtain ⟨k, hk, harea, -, hpos'⟩ := h.exists_side hA hs htr v hg htI
        ⟨by linarith [(abs_lt.1 hu).1], hut.trans htI.2⟩ hfst
      have h0 : max 0 (along (q i c) (q i d) (q i t) (drop y)) ≤ (d - c) * (v * (θ * D)) :=
        max_le (mul_nonneg hL.le (mul_nonneg hv (by positivity))) (hpos' hut hv)
      rw [harea] at hlt
      linarith [mul_le_mul_of_nonneg_left h0 hδ'0.le,
        mul_le_mul_of_nonneg_left (hflat k v hk hv) hL.le]
  · -- the neighbours of clockwise edges rise
    intro i c d hg hneg
    have key : ∀ t ∈ Set.Icc c d, Rises (pathEdges B q) (q i t) := by
      rintro t ht - ⟨j, c', d', hg', rfl⟩ hend
      obtain ⟨s, hsI, hqs⟩ : ∃ s ∈ Set.Icc c' d', q j s = q i t :=
        hend.elim (fun e' => ⟨c', ⟨le_rfl, hg'.2.2.1.le⟩, e'⟩)
          fun e' => ⟨d', ⟨hg'.2.2.1.le, le_rfl⟩, e'⟩
      obtain ⟨rfl, k, hk⟩ := hinj j i s t hqs
      have hrise : m / 2 ≤ deriv (K j) s 2 := by
        have hs' : s = t + k * (2 * Real.pi) := by linarith
        rw [hs', (Perturbation.periodic_deriv (K.periodic j)).int_mul k t]
        exact h.le_vertical hA hs hg hneg ht
      have hc := (abs_apply_le_norm _ 2).trans (h.norm_edge_sub_le hg' hsI)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
      have hL := sub_pos.2 hg'.2.2.1
      have hbig : 0 ≤ (M * D + m) * (16 * D * θ / e ^ 2) := by
        have := hA.one_le
        have := hA.contact_pos
        positivity
      have h2 : (θ : ℝ) ≤ m / 4 := by linarith [hs.rise_small]
      show q j c' 2 < q j d' 2
      linarith [(abs_le.1 hc).1, mul_le_mul_of_nonneg_left hrise hL.le,
        mul_le_mul_of_nonneg_left h2 hL.le, mul_pos hA.contact_pos hL]
    exact ⟨key c ⟨le_rfl, hg.2.2.1.le⟩, key d ⟨hg.2.2.1.le, le_rfl⟩⟩

end IsFitted

end Knot.Filling

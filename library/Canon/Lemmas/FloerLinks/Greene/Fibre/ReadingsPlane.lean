/-
Closed curves of the plane without two points that cross the real line twice.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.Linking
import Canon.Lemmas.Manifold3.TunnelOneCurve

/-!
# Curves crossing the real line twice

Two closed curves of the plane without `0` and `1` whose values have, at every time, imaginary
parts of one sign, or are real in one interval, are homotopic along segments.  So a curve that
crosses the real line only at its times `0` and `π` is known from the two intervals it crosses and
the half plane it starts into: its windings about the two points, and its class in the fundamental
group.

## Main results

* `FloerLinks.Greene.Fibre.hasWinding_unit_of_crossing`: the winding of such a curve.
* `FloerLinks.Greene.Fibre.exists_mulEquiv_periodLoop`: two loops of a handlebody of genus two
  with such readings, crossing to the two other intervals, are a free basis.
-/

open Set Surface Surface.PointPush Manifold3 Manifold3.TunnelOne
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FloerLinks.Greene.Fibre

/-- Both values are off the real line on one side, or both are real and not zero of one sign. -/
def SameSide (z w : ℂ) : Prop :=
  0 < z.im * w.im ∨ z.im = 0 ∧ w.im = 0 ∧ 0 < z.re * w.re

/-- The segment between such values misses `0`. -/
theorem SameSide.segment_ne_zero {z w : ℂ} (h : SameSide z w) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((1 - s : ℝ) : ℂ) * z + (s : ℂ) * w ≠ 0 := by
  intro he
  have er := congrArg Complex.re he
  have ei := congrArg Complex.im he
  simp at er ei
  have key : ∀ a b : ℝ, 0 < a * b → (1 - s) * a + s * b ≠ 0 := fun a b hab hab' => by
    rcases h0.lt_or_eq with hs | hs
    · have he' : ((1 - s) * a + s * b) * a = 0 := by rw [hab', zero_mul]
      nlinarith [mul_pos hs hab, mul_nonneg (sub_nonneg.2 h1) (mul_self_nonneg a)]
    · subst hs
      simp at hab'
      simp [hab'] at hab
  rcases h with h | ⟨-, -, h⟩
  · exact key _ _ h ei
  · exact key _ _ h er

/-- The direction of a value, as a point of the circle. -/
def unit (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

/-- The direction of a continuous nowhere vanishing function is continuous. -/
theorem continuous_unit {X : Type*} [TopologicalSpace X] {F : X → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) : Continuous fun x => unit (F x) (h0 x) :=
  (hF.div (by fun_prop) fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))).subtype_mk _

/-- Equal values have equal directions. -/
theorem unit_congr {z w : ℂ} (h : z = w) (hz : z ≠ 0) : unit z hz = unit w (h ▸ hz) := by
  subst h
  rfl

/-- A point of the circle is its own direction. -/
theorem unit_exp (r : ℝ) :
    unit (Complex.exp (r * Complex.I)) (Complex.exp_ne_zero _) = Circle.exp r :=
  Subtype.ext (by simp [unit, Circle.coe_exp, Complex.norm_exp_ofReal_mul_I])

/-- Curves with values of one side wind alike. -/
theorem hasWinding_unit_congr {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfp : f (2 * π) = f 0) (hgp : g (2 * π) = g 0) (h : ∀ t, SameSide (g t) (f t))
    (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0) {d : ℤ}
    (hd : HasWinding (fun t => unit (g t) (hg0 t)) d) :
    HasWinding (fun t => unit (f t) (hf0 t)) d := by
  let F : I × ℝ → ℂ := fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * g p.2 + ((p.1 : ℝ) : ℂ) * f p.2
  have hF : Continuous F := by fun_prop
  have hF0 : ∀ p, F p ≠ 0 := fun p => (h p.2).segment_ne_zero p.1.2.1 p.1.2.2
  have e0 : (fun t => unit (g t) (hg0 t)) = fun t => unit (F (0, t)) (hF0 _) :=
    funext fun t => unit_congr (by simp [F]) _
  have e1 : (fun t => unit (f t) (hf0 t)) = fun t => unit (F (1, t)) (hF0 _) :=
    funext fun t => unit_congr (by simp [F]) _
  rw [e1]
  exact HasWinding.of_homotopy ⟨fun p => unit (F p) (hF0 p), continuous_unit hF hF0⟩
    (fun s => unit_congr (by simp [F, hfp, hgp]) (hF0 _)) (by rw [e0] at hd; exact hd)

/-- At a time where the sine vanishes a periodic curve is at one of its two crossings. -/
theorem eq_or_eq_of_sin_eq_zero {α : Type*} {f : ℝ → α} (hp : Function.Periodic f (2 * π)) {t : ℝ}
    (ht : Real.sin t = 0) :
    Real.cos t = 1 ∧ f t = f 0 ∨ Real.cos t = -1 ∧ f t = f π := by
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 ht
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · refine Or.inl ⟨?_, ?_⟩
    · rw [show ((2 * m : ℤ) : ℝ) * π = m * (2 * π) by push_cast; ring,
        Real.cos_int_mul_two_pi]
    · rw [show ((2 * m : ℤ) : ℝ) * π = 0 + m * (2 * π) by push_cast; ring, hp.int_mul m]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + m * (2 * π) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]
    · rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + m * (2 * π) by push_cast; ring, hp.int_mul m]

/-- **The winding of a curve crossing the real line twice.**  The curve turns `s` times about `0`
if it crosses from the positive to the negative side and `-s` times if the other way, where `s`
is the side it starts into, and not at all if both crossings have one sign. -/
theorem hasWinding_unit_of_crossing {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * π)) (hf0 : ∀ t, f t ≠ 0) {s d : ℤ} (hs : s = 1 ∨ s = -1)
    (him : ∀ t, ∃ κ : ℝ, 0 < κ ∧ (f t).im = κ * (s * Real.sin t))
    (hd : 0 < (f 0).re ∧ (f π).re < 0 ∧ d = s ∨ (f 0).re < 0 ∧ 0 < (f π).re ∧ d = -s ∨
      0 < (f 0).re * (f π).re ∧ d = 0) :
    HasWinding (fun t => unit (f t) (hf0 t)) d := by
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hreal : ∀ t, (f t).im = 0 → f t = f 0 ∨ f t = f π := fun t h => by
    obtain ⟨κ, hκ, hκt⟩ := him t
    have ht : Real.sin t = 0 := by simpa [h, hκ.ne', hs0] using hκt.symm
    exact (eq_or_eq_of_sin_eq_zero hp ht).imp And.right And.right
  -- comparison with a turn
  have turn : ∀ (n : ℤ) (c : ℝ), (∀ t, Real.sin (n * t + c) = s * Real.sin t) →
      0 < Real.cos c * (f 0).re → 0 < Real.cos (n * π + c) * (f π).re →
      HasWinding (fun t => unit (f t) (hf0 t)) n := fun n c hsin h0 hπ => by
    refine hasWinding_unit_congr hf (g := fun t => Complex.exp ((n * t + c : ℝ) * Complex.I))
      (by fun_prop) (hp.eq) ?_ (fun t => ?_) hf0 (fun t => Complex.exp_ne_zero _)
      ⟨fun t => n * t + c, by fun_prop, fun t => (unit_exp _).symm, by ring⟩
    · refine Complex.ext ?_ ?_
      · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
          show (n : ℝ) * (2 * π) + c = n * 0 + c + n * (2 * π) by ring,
          Real.cos_add_int_mul_two_pi]
      · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
          show (n : ℝ) * (2 * π) + c = n * 0 + c + n * (2 * π) by ring,
          Real.sin_add_int_mul_two_pi]
    · obtain ⟨κ, hκ, hκt⟩ := him t
      by_cases ht : Real.sin t = 0
      · refine Or.inr ⟨by rw [Complex.exp_ofReal_mul_I_im, hsin, ht, mul_zero],
          by rw [hκt, ht, mul_zero, mul_zero], ?_⟩
        have hg : Function.Periodic (fun u : ℝ => Real.cos (n * u + c)) (2 * π) := fun u => by
          show Real.cos _ = Real.cos _
          rw [show (n : ℝ) * (u + 2 * π) + c = n * u + c + n * (2 * π) by ring,
            Real.cos_add_int_mul_two_pi]
        have hpair : Function.Periodic (fun u => (f u, Real.cos (n * u + c))) (2 * π) :=
          fun u => Prod.ext (hp u) (hg u)
        rw [Complex.exp_ofReal_mul_I_re]
        rcases eq_or_eq_of_sin_eq_zero hpair ht with ⟨-, e⟩ | ⟨-, e⟩ <;>
          obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e <;> simp only at e1 e2 <;> rw [e1, e2]
        · simpa using h0
        · exact hπ
      · refine Or.inl ?_
        rw [Complex.exp_ofReal_mul_I_im, hsin, hκt,
          show s * Real.sin t * (κ * (s * Real.sin t)) = κ * (s * Real.sin t) ^ 2 by ring]
        exact mul_pos hκ (pow_two_pos_of_ne_zero (mul_ne_zero hs0 ht))
  rcases hd with ⟨h0, hπ, rfl⟩ | ⟨h0, hπ, rfl⟩ | ⟨h, rfl⟩
  · refine turn d 0 (fun t => ?_) ?_ ?_ <;> rcases hs with rfl | rfl <;> simp [h0, hπ]
  · refine turn (-s) π (fun t => ?_) ?_ ?_ <;> rcases hs with rfl | rfl <;>
      simp [Real.sin_add_pi, Real.cos_add_pi, h0, hπ]
  · have lift : ∀ (θ : ℝ), (∀ t, (Complex.exp (θ * Complex.I))⁻¹ * f t ∈ Complex.slitPlane) →
        HasWinding (fun t => unit (f t) (hf0 t)) 0 := fun θ hθ => by
      refine ⟨fun t => θ + ((Complex.exp (θ * Complex.I))⁻¹ * f t).arg, ?_, fun t => ?_,
        by simp [hp.eq]⟩
      · refine continuous_const.add (continuous_iff_continuousAt.2 fun t => ?_)
        exact (Complex.continuousAt_arg (hθ t)).comp
          (f := fun t => (Complex.exp (θ * Complex.I))⁻¹ * f t)
          (continuous_const.mul hf).continuousAt
      · refine Subtype.ext ?_
        set z := (Complex.exp (θ * Complex.I))⁻¹ * f t with hz
        have hfz : f t = Complex.exp (θ * Complex.I) * z := by
          rw [hz, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]
        have hn : ‖f t‖ = ‖z‖ := by
          rw [hfz, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hz0 : (‖z‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (hn ▸ norm_ne_zero_iff.2 (hf0 t))
        show (Circle.exp _ : ℂ) = f t / (‖f t‖ : ℂ)
        rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, hn, eq_div_iff hz0]
        refine Eq.trans ?_ hfz.symm
        linear_combination Complex.exp (θ * Complex.I) * Complex.norm_mul_exp_arg_mul_I z
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h0, hπ⟩ | ⟨h0, hπ⟩
    · refine lift 0 fun t => ?_
      by_cases hi : (f t).im = 0
      · refine Or.inl ?_
        rcases hreal t hi with e | e <;> simp [e, h0, hπ]
      · exact Or.inr (by simpa using hi)
    · refine lift π fun t => ?_
      rw [Complex.exp_pi_mul_I]
      by_cases hi : (f t).im = 0
      · refine Or.inl ?_
        rcases hreal t hi with e | e <;> simp [e, inv_neg, h0, hπ]
      · exact Or.inr (by simpa [inv_neg] using hi)

/-! ### Loops of the plane without two points -/

/-- The loop of one period of a periodic map. -/
def periodLoop {Y : Type*} [TopologicalSpace Y] (A : C(ℝ, Y)) (h : Function.Periodic A (2 * π)) :
    Path (A 0) (A 0) where
  toFun t := A (2 * π * t)
  continuous_toFun := A.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simpa using h 0

/-- A real homeomorphism of the two intervals at `x₀` in `(0, 1)` onto those at `1/2`. -/
def slideReal (x₀ x : ℝ) : ℝ := x + (1 / 2 - x₀) * max 0 (min (x / x₀) ((1 - x) / (1 - x₀)))

/-- The slide sends `x₀` to `1 / 2`, fixes what is off the open interval and keeps that interval. -/
theorem slideReal_spec {x₀ : ℝ} (h0 : 0 < x₀) (h1 : x₀ < 1) :
    slideReal x₀ x₀ = 1 / 2 ∧ (∀ x, x ≤ 0 ∨ 1 ≤ x → slideReal x₀ x = x) ∧
      ∀ x, 0 < x → x < 1 → 0 < slideReal x₀ x ∧ slideReal x₀ x < 1 := by
  have h1' : 0 < 1 - x₀ := by linarith
  refine ⟨?_, fun x hx => ?_, fun x hx hx' => ?_⟩
  · rw [slideReal, div_self h0.ne', div_self h1'.ne', min_self, max_eq_right zero_le_one]
    ring
  · have : min (x / x₀) ((1 - x) / (1 - x₀)) ≤ 0 := by
      rcases hx with hx | hx
      · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg hx h0.le)
      · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h1'.le)
    rw [slideReal, max_eq_left this, mul_zero, add_zero]
  · set m := max 0 (min (x / x₀) ((1 - x) / (1 - x₀))) with hm
    have hm0 : 0 ≤ m := le_max_left _ _
    have hmx : m * x₀ ≤ x := (le_div_iff₀ h0).1 (max_le (div_nonneg hx.le h0.le) (min_le_left _ _))
    have hmy : m * (1 - x₀) ≤ 1 - x :=
      (le_div_iff₀ h1').1 (max_le (div_nonneg (by linarith) h1'.le) (min_le_right _ _))
    rw [slideReal, ← hm]
    rcases eq_or_lt_of_le hm0 with e | e
    · rw [← e]
      constructor <;> linarith
    · constructor <;> nlinarith

/-- The slide of the plane without two points, along its horizontal lines. -/
def slide (x₀ : ℝ) (h0 : 0 < x₀) (h1 : x₀ < 1) : C(↥twicePuncturedPlane, ↥twicePuncturedPlane) :=
  ⟨fun z => ⟨(slideReal x₀ (z : ℂ).re : ℂ) + ((z : ℂ).im : ℂ) * Complex.I, by
    obtain ⟨-, hout, hin⟩ := slideReal_spec h0 h1
    obtain ⟨z0, z1⟩ := mem_twicePuncturedPlane.1 z.2
    have key : ∀ c : ℝ, (c = 0 ∨ c = 1) →
        (slideReal x₀ (z : ℂ).re : ℂ) + ((z : ℂ).im : ℂ) * Complex.I = c → (z : ℂ) = c := by
      intro c hc e
      have er := congrArg Complex.re e
      have ei := congrArg Complex.im e
      simp at er ei
      refine Complex.ext ?_ (by simpa using ei)
      by_cases hz : (z : ℂ).re ≤ 0 ∨ 1 ≤ (z : ℂ).re
      · simpa using (hout _ hz).symm.trans er
      · obtain ⟨a, b⟩ := not_or.1 hz
        obtain ⟨c1, c2⟩ := hin _ (not_le.1 a) (not_le.1 b)
        rcases hc with rfl | rfl <;> linarith
    exact mem_twicePuncturedPlane.2
      ⟨fun e => z0 (by simpa using key 0 (.inl rfl) (by simpa using e)),
      fun e => z1 (by simpa using key 1 (.inr rfl) (by simpa using e))⟩⟩,
    by unfold slideReal; fun_prop⟩

/-- Loops with values of one side of both points are homotopic. -/
theorem homotopic_of_sameSide {γ δ : Path pantsBase pantsBase}
    (h : ∀ t, SameSide (γ t : ℂ) (δ t : ℂ) ∧ SameSide ((γ t : ℂ) - 1) ((δ t : ℂ) - 1)) :
    γ.Homotopic δ := by
  have hc : Continuous fun p : I × I => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (γ p.2 : ℂ) +
      ((p.1 : ℝ) : ℂ) * (δ p.2 : ℂ) :=
    ((by fun_prop : Continuous fun p : I × I => ((1 - (p.1 : ℝ) : ℝ) : ℂ)).mul
      (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))).add
      ((by fun_prop : Continuous fun p : I × I => ((p.1 : ℝ) : ℂ)).mul
        (continuous_subtype_val.comp (δ.continuous.comp continuous_snd)))
  refine homotopic_of_family (fun s t => ((1 - s : ℝ) : ℂ) * (γ.extend t : ℂ) +
    (s : ℂ) * (δ.extend t : ℂ)) (by simpa [Path.extend_extends'] using hc) (fun s t => ?_) ?_ ?_ ?_
    ?_
  · simp only [Path.extend_extends']
    refine mem_twicePuncturedPlane.2 ⟨(h t).1.segment_ne_zero s.2.1 s.2.2, fun e => ?_⟩
    refine (h t).2.segment_ne_zero s.2.1 s.2.2 ?_
    push_cast at e ⊢
    linear_combination e
  · intro t; simp
  · intro t; simp
  · intro s
    show ((1 - s : ℝ) : ℂ) * (γ.extend 0 : ℂ) + (s : ℂ) * (δ.extend 0 : ℂ) = 1 / 2
    rw [γ.extend_zero, δ.extend_zero]; simp [pantsBase]; ring
  · intro s
    show ((1 - s : ℝ) : ℂ) * (γ.extend 1 : ℂ) + (s : ℂ) * (δ.extend 1 : ℂ) = 1 / 2
    rw [γ.extend_one, δ.extend_one]; simp [pantsBase]; ring

/-- A loop at the base crossing once more, left of both points or right of both, is one of the
two standard loops or their reverses. -/
theorem homotopic_standard {γ : Path pantsBase pantsBase} {κ : I → ℝ} (hκ : ∀ t, 0 < κ t)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (him : ∀ t : I, (γ t : ℂ).im = κ t * (s * Real.sin (2 * π * t)))
    (hreal : ∀ t : I, Real.sin (2 * π * t) = 0 → Real.cos (2 * π * t) = 1 → (γ t : ℂ) = 1 / 2) :
    ((∀ t : I, Real.cos (2 * π * t) = -1 → (γ t : ℂ).re < 0) →
      γ.Homotopic (if s = 1 then pantsLoopZero else pantsLoopZero.symm)) ∧
    ((∀ t : I, Real.cos (2 * π * t) = -1 → 1 < (γ t : ℂ).re) →
      γ.Homotopic (if s = 1 then pantsLoopOne.symm else pantsLoopOne)) := by
  have hcs : ∀ t : I, Real.sin (2 * π * t) = 0 →
      Real.cos (2 * π * t) = 1 ∨ Real.cos (2 * π * t) = -1 := fun t h =>
    (Real.sin_eq_zero_iff_cos_eq.1 h)
  have hsym : ∀ t : I, Real.cos (2 * π * (σ t : ℝ)) = Real.cos (2 * π * t) ∧
      Real.sin (2 * π * (σ t : ℝ)) = -Real.sin (2 * π * t) := fun t => by
    simp only [unitInterval.coe_symm_eq, mul_sub, mul_one]
    exact ⟨Real.cos_two_pi_sub _, Real.sin_two_pi_sub _⟩
  -- the two standard loops, followed with either sign
  have hzero : ∀ t : I, ((if s = 1 then pantsLoopZero else pantsLoopZero.symm) t : ℂ).re =
      Real.cos (2 * π * t) / 2 ∧ ((if s = 1 then pantsLoopZero else pantsLoopZero.symm) t : ℂ).im =
      s * Real.sin (2 * π * t) / 2 := fun t => by
    rcases hs with rfl | rfl <;>
      simp only [show ((-1 : ℤ) = 1) = False by norm_num, if_true, if_false, Path.symm_apply,
        Function.comp_apply, coe_pantsLoopZero, Complex.mul_re, Complex.mul_im,
        (exp_mul_I_re_im _).1, (exp_mul_I_re_im _).2, (hsym t).1, (hsym t).2] <;>
      norm_num <;> constructor <;> ring
  have hone : ∀ t : I, ((if s = 1 then pantsLoopOne.symm else pantsLoopOne) t : ℂ).re =
      1 - Real.cos (2 * π * t) / 2 ∧
      ((if s = 1 then pantsLoopOne.symm else pantsLoopOne) t : ℂ).im =
      s * Real.sin (2 * π * t) / 2 := fun t => by
    rcases hs with rfl | rfl <;>
      simp only [show ((-1 : ℤ) = 1) = False by norm_num, if_true, if_false, Path.symm_apply,
        Function.comp_apply, coe_pantsLoopOne, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, (exp_mul_I_re_im _).1, (exp_mul_I_re_im _).2, (hsym t).1, (hsym t).2] <;>
      norm_num <;> constructor <;> ring
  have off : ∀ t : I, Real.sin (2 * π * t) ≠ 0 →
      ∀ z : ℂ, z.im = s * Real.sin (2 * π * t) / 2 → 0 < (γ t : ℂ).im * z.im := fun t ht z hz => by
    rw [him, hz, show κ t * (s * Real.sin (2 * π * t)) * (s * Real.sin (2 * π * t) / 2) =
      κ t * (s * Real.sin (2 * π * t)) ^ 2 / 2 by ring]
    have hs0 : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact div_pos (mul_pos (hκ t) (pow_two_pos_of_ne_zero (mul_ne_zero hs0 ht))) two_pos
  have main : ∀ δ : Path pantsBase pantsBase,
      (∀ t : I, (δ t : ℂ).im = s * Real.sin (2 * π * t) / 2) →
      (∀ t : I, Real.cos (2 * π * t) = 1 → (δ t : ℂ).re = 1 / 2) →
      (∀ t : I, Real.cos (2 * π * t) = -1 →
        0 < (γ t : ℂ).re * (δ t : ℂ).re ∧ 0 < ((γ t : ℂ).re - 1) * ((δ t : ℂ).re - 1)) →
      γ.Homotopic δ := fun δ hi h1 hm => homotopic_of_sameSide fun t => by
    by_cases ht : Real.sin (2 * π * t) = 0
    · have hγ : (γ t : ℂ).im = 0 := by rw [him, ht, mul_zero, mul_zero]
      have hδ : (δ t : ℂ).im = 0 := by rw [hi, ht, mul_zero, zero_div]
      rcases hcs t ht with hc | hc
      · have e : (γ t : ℂ).re = 1 / 2 := by rw [hreal t ht hc]; norm_num
        exact ⟨Or.inr ⟨hγ, hδ, by rw [e, h1 t hc]; norm_num⟩,
          Or.inr ⟨by simp [hγ], by simp [hδ], by simp [e, h1 t hc]; norm_num⟩⟩
      · exact ⟨Or.inr ⟨hγ, hδ, (hm t hc).1⟩,
          Or.inr ⟨by simp [hγ], by simp [hδ], by simpa using (hm t hc).2⟩⟩
    · exact ⟨Or.inl (off t ht _ (hi t)), Or.inl (by simpa using off t ht _ (hi t))⟩
  refine ⟨fun h => main _ (fun t => (hzero t).2) (fun t hc => by rw [(hzero t).1, hc])
    fun t hc => ?_, fun h => main _ (fun t => (hone t).2)
      (fun t hc => by rw [(hone t).1, hc]; norm_num) fun t hc => ?_⟩
  · have := h t hc
    rw [(hzero t).1, hc]
    constructor <;> linarith
  · have := h t hc
    rw [(hone t).1, hc]
    constructor <;> linarith

/-- **A free basis from two readings.**  Two loops of a handlebody of genus two at one base point
that go to curves of the plane without two points crossing from the middle interval to the left
and to the right one are a free basis of its fundamental group. -/
theorem exists_mulEquiv_periodLoop {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {H : Set M}
    (hH : IsSmoothHandlebody 2 H) (Ψ : C(H, ↥twicePuncturedPlane)) (A B : C(ℝ, H))
    (hA : Function.Periodic A (2 * π)) (hB : Function.Periodic B (2 * π)) (hAB : A 0 = B 0)
    (hbase : 0 < (Ψ (A 0) : ℂ).re ∧ (Ψ (A 0) : ℂ).re < 1) {sA sB : ℤ} (hsA : sA = 1 ∨ sA = -1)
    (hsB : sB = 1 ∨ sB = -1)
    (imA : ∀ t, ∃ κ : ℝ, 0 < κ ∧ (Ψ (A t) : ℂ).im = κ * (sA * Real.sin t))
    (imB : ∀ t, ∃ κ : ℝ, 0 < κ ∧ (Ψ (B t) : ℂ).im = κ * (sB * Real.sin t))
    (hAπ : (Ψ (A π) : ℂ).re < 0) (hBπ : 1 < (Ψ (B π) : ℂ).re) :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup H (A 0),
      e (FreeGroup.of 0) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A hA)) ∧
        e (FreeGroup.of 1) = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((periodLoop B hB).cast hAB hAB)) := by
  set x₀ := (Ψ (A 0) : ℂ).re
  obtain ⟨hmid, hout, -⟩ := slideReal_spec hbase.1 hbase.2
  set Φ : C(H, ↥twicePuncturedPlane) := (slide x₀ hbase.1 hbase.2).comp Ψ
  have hre : ∀ y, (Φ y : ℂ).re = slideReal x₀ (Ψ y : ℂ).re ∧ (Φ y : ℂ).im = (Ψ y : ℂ).im :=
    fun y => by simp [Φ, slide]
  obtain ⟨κA, hκA⟩ := Classical.axiom_of_choice imA
  obtain ⟨κB, hκB⟩ := Classical.axiom_of_choice imB
  have h0im : (Ψ (A 0) : ℂ).im = 0 := by rw [(hκA 0).2]; simp
  have hx : Φ (A 0) = pantsBase := Subtype.ext (Complex.ext
    (by rw [(hre _).1, hmid]; simp [pantsBase]) (by rw [(hre _).2, h0im]; simp [pantsBase]))
  let a := periodLoop A hA
  let b := (periodLoop B hB).cast hAB hAB
  let γa : Path pantsBase pantsBase := (a.map Φ.continuous).cast hx.symm hx.symm
  let γb : Path pantsBase pantsBase := (b.map Φ.continuous).cast hx.symm hx.symm
  have hper : ∀ (C : C(ℝ, H)), Function.Periodic C (2 * π) → ∀ t : I,
      Real.sin (2 * π * t) = 0 → (Real.cos (2 * π * t) = 1 → C (2 * π * t) = C 0) ∧
        (Real.cos (2 * π * t) = -1 → C (2 * π * t) = C π) := fun C hC t ht => by
    rcases eq_or_eq_of_sin_eq_zero hC ht with ⟨c, e⟩ | ⟨c, e⟩
    · exact ⟨fun _ => e, fun h => absurd (c.symm.trans h) (by norm_num)⟩
    · exact ⟨fun h => absurd (c.symm.trans h) (by norm_num), fun _ => e⟩
  have hcos : ∀ t : I, Real.cos (2 * π * t) = -1 → Real.sin (2 * π * t) = 0 := fun t h =>
    Real.sin_eq_zero_iff_cos_eq.2 (Or.inr h)
  have sa := (homotopic_standard (γ := γa) (κ := fun t => κA (2 * π * t)) (fun t => (hκA _).1) sA
    hsA (fun t => ((hre _).2).trans (hκA _).2) fun t ht hc =>
      (congrArg Subtype.val (congrArg Φ ((hper A hA t ht).1 hc))).trans
        (congrArg Subtype.val hx)).1 fun t hc => by
    show (Φ (A (2 * π * t)) : ℂ).re < 0
    rw [(hper A hA t (hcos t hc)).2 hc, (hre _).1, hout _ (Or.inl hAπ.le)]
    exact hAπ
  have sb := (homotopic_standard (γ := γb) (κ := fun t => κB (2 * π * t)) (fun t => (hκB _).1) sB
    hsB (fun t => ((hre _).2).trans (hκB _).2) fun t ht hc =>
      (congrArg Subtype.val (congrArg Φ (((hper B hB t ht).1 hc).trans hAB.symm))).trans
        (congrArg Subtype.val hx)).2 fun t hc => by
    show 1 < (Φ (B (2 * π * t)) : ℂ).re
    rw [(hper B hB t (hcos t hc)).2 hc, (hre _).1, hout _ (Or.inr hBπ.le)]
    exact hBπ
  obtain ⟨e₀, he₀⟩ := exists_surjective_freeGroup_two hH (A 0)
  obtain ⟨ε, hε0, hε1⟩ := exists_mulEquiv_freeGroup_pantsLoop
  let fix : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![FreeGroup.of 0 ^ sA, FreeGroup.of 1 ^ (-sB)]
  let f := fix.comp (ε.toMonoidHom.comp (FundamentalGroup.mapOfEq Φ hx))
  have key : ∀ (l : Path (A 0) (A 0)) (m : Path pantsBase pantsBase),
      ((l.map Φ.continuous).cast hx.symm hx.symm).Homotopic m →
      FundamentalGroup.mapOfEq Φ hx (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m) := fun l m h => by
    rw [FundamentalGroup.mapOfEq_apply]
    exact Quotient.sound h
  have hsymm : ∀ m : Path pantsBase pantsBase,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m.symm) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m))⁻¹ := fun _ => rfl
  have fa : f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) = FreeGroup.of 0 := by
    simp only [f, MonoidHom.comp_apply, key a _ sa]
    rcases hsA with rfl | rfl
    · simp [fix, hε0]
    · simp [fix, hsymm, hε0]
  have fb : f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)) = FreeGroup.of 1 := by
    simp only [f, MonoidHom.comp_apply, key b _ sb]
    rcases hsB with rfl | rfl
    · simp [fix, hsymm, hε1]
    · simp [fix, hε1]
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨_, fa⟩
    · exact ⟨_, fb⟩
  have hfi : Function.Injective f := fun u v huv => by
    obtain ⟨u, rfl⟩ := he₀ u
    obtain ⟨v, rfl⟩ := he₀ v
    exact congrArg e₀ (FreeGroup.injective_of_surjective_endomorphism (f := f.comp e₀)
      (hf.comp he₀) huv)
  refine ⟨(MulEquiv.ofBijective f ⟨hfi, hf⟩).symm, ?_, ?_⟩
  · exact (MulEquiv.symm_apply_eq _).2 fa.symm
  · exact (MulEquiv.symm_apply_eq _).2 fb.symm

end FloerLinks.Greene.Fibre

end

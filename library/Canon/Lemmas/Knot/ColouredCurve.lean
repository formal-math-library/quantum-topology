/-
Closed curves made of straight pieces in the product of the plane with the line of heights, with
a regular vertical projection and a colouring of their arcs by `ℤ/N`.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Coloured curves

The space is written `ℂ × ℝ`: a plane of complex numbers times a line of heights.  A
`Knot.ColouredCurve N` is a closed curve in it that is made of straight pieces, whose vertical
projection to the plane is regular, and whose arcs between consecutive lower points of crossings
carry colours in `ℤ/N` that satisfy Fox's rule at every crossing.

Below a point of the curve hangs its *curtain*, the vertical half-line under it.  A point `y` off
the curve sees finitely many strands above it, and a nearby point `y'` is separated from `y` by
the curtains of those strands on whose other side it lies.  The *potential* `pot y y'` of `y'` in
the chart at `y` is the product of the reflections of `ℤ/N` at the colours of these strands, the
higher strand first.

* `Knot.complexDet`: the determinant of two complex numbers.
* `Knot.colourRefl`: the reflection `s ↦ 2 a - s` of `ℤ/N`.
* `Knot.ColouredCurve`: the curves.
* `Knot.ColouredCurve.preimage_cases`: at most two points of the curve lie over a point of the
  plane.
* `Knot.ColouredCurve.pot`: the potential.
* `Knot.ColouredCurve.IsChart`: a box around a point off the curve in which the curve consists of
  the strands above the point.
* `Knot.ColouredCurve.IsChart.jump_one`: near a point `y` of a chart at `x` below one strand, the
  potential at `x` is the potential at `y` times the value of the potential at `x` at `y`.
-/

namespace Knot

open Set Topology

/-! ### The determinant of two complex numbers -/

/-- The determinant of two complex numbers, seen as vectors of the plane: it is positive when `b`
points to the left of `a`. -/
def complexDet (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

attribute [local instance] Complex.finrank_real_complex_fact in
/-- The determinant is the oriented area form of the plane of complex numbers. -/
theorem complexDet_eq_areaForm (a b : ℂ) :
    complexDet a b = Complex.orientation.areaForm a b := by
  rw [Complex.areaForm]
  simp only [complexDet, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The determinant of a complex number with itself vanishes. -/
theorem complexDet_self (a : ℂ) : complexDet a a = 0 := by unfold complexDet; ring

/-- The determinant of two complex numbers is antisymmetric. -/
theorem complexDet_comm (a b : ℂ) : complexDet a b = -complexDet b a := by unfold complexDet; ring

/-- The determinant changes sign with its first argument. -/
theorem complexDet_neg_left (a b : ℂ) : complexDet (-a) b = -complexDet a b := by
  simp only [complexDet, Complex.neg_re, Complex.neg_im]; ring

/-- The determinant changes sign with its second argument. -/
theorem complexDet_neg_right (a b : ℂ) : complexDet a (-b) = -complexDet a b := by
  simp only [complexDet, Complex.neg_re, Complex.neg_im]; ring

/-- The determinant is additive in its second argument. -/
theorem complexDet_sub_right (a b c : ℂ) : complexDet a (b - c) = complexDet a b - complexDet a c := by
  simp only [complexDet, Complex.sub_re, Complex.sub_im]; ring

/-- The determinant is homogeneous over the reals in its second argument. -/
theorem complexDet_smul_right (a b : ℂ) (s : ℝ) : complexDet a (s • b) = s * complexDet a b := by
  simp only [complexDet, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

/-- The determinant is homogeneous over the reals in its first argument. -/
theorem complexDet_smul_left (a b : ℂ) (s : ℝ) : complexDet (s • a) b = s * complexDet a b := by
  simp only [complexDet, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

/-- The determinant with zero vanishes. -/
theorem complexDet_zero_right (a : ℂ) : complexDet a 0 = 0 := by simp [complexDet]

/-- The determinant is continuous in its second argument. -/
theorem continuous_complexDet_right (a : ℂ) : Continuous fun b : ℂ => complexDet a b := by
  unfold complexDet
  fun_prop

/-- The determinant of `a` with its rotation `a * I` by a quarter turn is `‖a‖ ^ 2`. -/
theorem complexDet_mul_I (a : ℂ) : complexDet a (a * Complex.I) = ‖a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [complexDet, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- A complex number whose determinant with `a ≠ 0` vanishes is a real multiple of `a`. -/
theorem exists_smul_of_complexDet_eq_zero {a b : ℂ} (ha : a ≠ 0) (h : complexDet a b = 0) :
    ∃ μ : ℝ, b = μ • a := by
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  rw [Complex.normSq_apply] at hn
  have hne : a.re * a.re + a.im * a.im ≠ 0 := hn.ne'
  refine ⟨(a.re * b.re + a.im * b.im) / (a.re * a.re + a.im * a.im), ?_⟩
  unfold complexDet at h
  apply Complex.ext
  · simp only [Complex.smul_re, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination (-a.im) * h
  · simp only [Complex.smul_im, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination a.re * h

/-! ### Reflections of `ℤ/N` -/

/-- The reflection `s ↦ 2 a - s` of `ℤ/N` at the element `a`. -/
def colourRefl {N : ℕ} (a : ZMod N) : Equiv.Perm (ZMod N) :=
  Function.Involutive.toPerm (fun s => 2 * a - s) fun s => by ring

/-- The value of the reflection of `ℤ/N` at `a`. -/
theorem colourRefl_apply {N : ℕ} (a s : ZMod N) : colourRefl a s = 2 * a - s := rfl

/-- Conjugation by the reflection at `a` exchanges the reflections at `b` and `b'` when
`b + b' = 2 a`. -/
theorem colourRefl_mul_of_add {N : ℕ} {a b b' : ZMod N} (h : b + b' = 2 * a) :
    colourRefl a * colourRefl b = colourRefl b' * colourRefl a := by
  ext s
  simp only [Equiv.Perm.mul_apply, colourRefl_apply]
  linear_combination (-2 : ZMod N) * h

/-- For odd `N`, the reflections at two different elements do not commute. -/
theorem colourRefl_mul_apply_ne {N : ℕ} (hN : Odd N) {a b : ZMod N} (h : a ≠ b) :
    (colourRefl b * colourRefl a) 0 ≠ (colourRefl a * colourRefl b) 0 := by
  simp only [Equiv.Perm.mul_apply, colourRefl_apply]
  intro e
  have h4 : IsUnit ((4 : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime 4 N).2 ((Nat.coprime_two_left.2 hN).pow_left 2)
  have e' : ((4 : ℕ) : ZMod N) * (a - b) = 0 := by
    push_cast
    linear_combination (-1 : ZMod N) * e
  exact h (sub_eq_zero.1 (h4.mul_right_eq_zero.1 e'))

/-! ### Coloured curves -/

/-- A closed curve in the product of the plane with the line of heights that is made of straight
pieces and has a regular vertical projection, with a colour in `ℤ/N` on each side of each of its
points, constant along the curve except at the lower point of each crossing, where the two
colours add up to twice the colour of the upper point. -/
structure ColouredCurve (N : ℕ) where
  /-- The curve. -/
  curve : ℝ → ℂ × ℝ
  /-- The period of the curve. -/
  period : ℝ
  /-- The velocity of the curve after each time. -/
  fwd : ℝ → ℂ × ℝ
  /-- The velocity of the reversed curve before each time. -/
  bwd : ℝ → ℂ × ℝ
  /-- The colour just after each time. -/
  colF : ℝ → ZMod N
  /-- The colour just before each time. -/
  colB : ℝ → ZMod N
  /-- A bound for the slopes of the straight pieces. -/
  slope : ℝ
  period_pos : 0 < period
  continuous_curve : Continuous curve
  curve_periodic : Function.Periodic curve period
  fwd_periodic : Function.Periodic fwd period
  bwd_periodic : Function.Periodic bwd period
  colF_periodic : Function.Periodic colF period
  colB_periodic : Function.Periodic colB period
  eq_add_of_curve_eq : ∀ t t', curve t = curve t' → ∃ n : ℤ, t' = t + n * period
  straight : ∀ t, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) δ,
    curve (t + s) = curve t + s • fwd t ∧ curve (t - s) = curve t + s • bwd t
  fwd_ne : ∀ t, (fwd t).1 ≠ 0
  bwd_ne : ∀ t, (bwd t).1 ≠ 0
  slope_fwd : ∀ t, |(fwd t).2| ≤ slope * ‖(fwd t).1‖
  slope_bwd : ∀ t, |(bwd t).2| ≤ slope * ‖(bwd t).1‖
  col_const : ∀ t, ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ,
    colF (t + s) = colF t ∧ colB (t + s) = colF t ∧ colF (t - s) = colB t ∧ colB (t - s) = colB t
  crossing : ∀ t t', (curve t).1 = (curve t').1 → (curve t).2 < (curve t').2 →
    bwd t = -fwd t ∧ bwd t' = -fwd t' ∧ complexDet (fwd t').1 (fwd t).1 ≠ 0 ∧ colB t' = colF t' ∧
      colB t + colF t = 2 * colF t' ∧
      ∀ t'', (curve t'').1 = (curve t).1 →
        (∃ n : ℤ, t'' = t + n * period) ∨ ∃ n : ℤ, t'' = t' + n * period
  col_eq : ∀ t, (∀ t', (curve t').1 = (curve t).1 → (curve t').2 ≤ (curve t).2) →
    colB t = colF t

namespace ColouredCurve

variable {N : ℕ} (C : ColouredCurve N)

/-- The curve is straight, and its colours are constant, up to the distance `S` on both sides of
the time `t`. -/
def StraightOn (t S : ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) S, C.curve (t + s) = C.curve t + s • C.fwd t ∧
    C.curve (t - s) = C.curve t + s • C.bwd t) ∧
  ∀ s ∈ Ioo (0 : ℝ) S, C.colF (t + s) = C.colF t ∧ C.colB (t + s) = C.colF t ∧
    C.colF (t - s) = C.colB t ∧ C.colB (t - s) = C.colB t

variable {C}

/-- A curve that is straight up to the distance `S` around `t` is straight up to any smaller
distance. -/
theorem StraightOn.mono {t S S' : ℝ} (h : C.StraightOn t S) (hS : S' ≤ S) : C.StraightOn t S' :=
  ⟨fun s hs => h.1 s ⟨hs.1, hs.2.trans hS⟩, fun s hs => h.2 s ⟨hs.1, hs.2.trans_le hS⟩⟩

/-- Being straight around a time is invariant under the translations of the time by the periods. -/
theorem StraightOn.add_int_mul {t S : ℝ} (h : C.StraightOn t S) (n : ℤ) :
    C.StraightOn (t + n * C.period) S := by
  have e1 : ∀ s : ℝ, t + n * C.period + s = t + s + n * C.period := fun s => by ring
  have e2 : ∀ s : ℝ, t + n * C.period - s = t - s + n * C.period := fun s => by ring
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [e1, e2, C.curve_periodic.int_mul n, C.curve_periodic.int_mul n, C.curve_periodic.int_mul n,
      C.fwd_periodic.int_mul n, C.bwd_periodic.int_mul n]
    exact h.1 s hs
  · rw [e1, e2, C.colF_periodic.int_mul n, C.colF_periodic.int_mul n, C.colF_periodic.int_mul n,
      C.colB_periodic.int_mul n, C.colB_periodic.int_mul n, C.colB_periodic.int_mul n]
    exact h.2 s hs

variable (C)

/-- Around every time the curve is straight, with constant colours, up to some positive distance. -/
theorem exists_straightOn (t : ℝ) : ∃ S > 0, C.StraightOn t S := by
  obtain ⟨δ, hδ, h⟩ := C.straight t
  obtain ⟨δ', hδ', h'⟩ := C.col_const t
  exact ⟨min δ δ', lt_min hδ hδ', fun s hs => h s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
    fun s hs => h' s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩⟩

/-- The velocity after a time is determined by the curve. -/
theorem fwd_eq_of_forall {t δ : ℝ} (hδ : 0 < δ) {V : ℂ × ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) δ, C.curve (t + s) = C.curve t + s • V) : C.fwd t = V := by
  obtain ⟨δ', hδ', h'⟩ := C.straight t
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  have e1 := h (min δ δ') ⟨hm.le, min_le_left _ _⟩
  have e2 := (h' (min δ δ') ⟨hm.le, min_le_right _ _⟩).1
  rw [e1] at e2
  exact (smul_right_injective _ hm.ne' (add_left_cancel e2)).symm

/-- The velocity of the reversed curve before a time is determined by the curve. -/
theorem bwd_eq_of_forall {t δ : ℝ} (hδ : 0 < δ) {V : ℂ × ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) δ, C.curve (t - s) = C.curve t + s • V) : C.bwd t = V := by
  obtain ⟨δ', hδ', h'⟩ := C.straight t
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  have e1 := h (min δ δ') ⟨hm.le, min_le_left _ _⟩
  have e2 := (h' (min δ δ') ⟨hm.le, min_le_right _ _⟩).2
  rw [e1] at e2
  exact (smul_right_injective _ hm.ne' (add_left_cancel e2)).symm

variable {C}

/-- On a straight piece after the time `t` the velocities and colours are those after `t`. -/
theorem StraightOn.at_add {t S s : ℝ} (h : C.StraightOn t S) (hs : 0 < s) (hs' : s < S) :
    C.curve (t + s) = C.curve t + s • C.fwd t ∧ C.fwd (t + s) = C.fwd t ∧
      C.bwd (t + s) = -C.fwd t ∧ C.colF (t + s) = C.colF t ∧ C.colB (t + s) = C.colF t := by
  have e0 := (h.1 s ⟨hs.le, hs'.le⟩).1
  refine ⟨e0, ?_, ?_, (h.2 s ⟨hs, hs'⟩).1, (h.2 s ⟨hs, hs'⟩).2.1⟩
  · apply C.fwd_eq_of_forall (sub_pos.2 hs')
    intro s' hs'
    have e1 := (h.1 (s + s') ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).1
    rw [← add_assoc] at e1
    rw [e1, e0, add_smul, add_assoc]
  · apply C.bwd_eq_of_forall hs
    intro s' hs'
    have e1 := (h.1 (s - s') ⟨by linarith [hs'.2], by linarith [hs'.1]⟩).1
    have e2 : t + s - s' = t + (s - s') := by ring
    rw [e2, e1, e0, sub_smul, smul_neg]
    abel

/-- On a straight piece before the time `t` the velocities and colours are those before `t`. -/
theorem StraightOn.at_sub {t S s : ℝ} (h : C.StraightOn t S) (hs : 0 < s) (hs' : s < S) :
    C.curve (t - s) = C.curve t + s • C.bwd t ∧ C.fwd (t - s) = -C.bwd t ∧
      C.bwd (t - s) = C.bwd t ∧ C.colF (t - s) = C.colB t ∧ C.colB (t - s) = C.colB t := by
  have e0 := (h.1 s ⟨hs.le, hs'.le⟩).2
  refine ⟨e0, ?_, ?_, (h.2 s ⟨hs, hs'⟩).2.2.1, (h.2 s ⟨hs, hs'⟩).2.2.2⟩
  · apply C.fwd_eq_of_forall hs
    intro s' hs'
    have e1 := (h.1 (s - s') ⟨by linarith [hs'.2], by linarith [hs'.1]⟩).2
    have e2 : t - s + s' = t - (s - s') := by ring
    rw [e2, e1, e0, sub_smul, smul_neg]
    abel
  · apply C.bwd_eq_of_forall (sub_pos.2 hs')
    intro s' hs'
    have e1 := (h.1 (s + s') ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).2
    have e2 : t - s - s' = t - (s + s') := by ring
    rw [e2, e1, e0, add_smul, add_assoc]


/-! ### The local structure of the projection -/

variable (C)

/-- The shadow of the curve does not fold back at any time. -/
theorem fwd_ne_smul_bwd (t : ℝ) {μ : ℝ} (hμ : 0 < μ) : (C.fwd t).1 ≠ μ • (C.bwd t).1 := by
  intro e
  obtain ⟨S, hS, h⟩ := C.exists_straightOn t
  have hp := C.period_pos
  set s := min (S / 2) (min (S / (2 * μ)) (C.period / (2 * (1 + μ)))) with hs
  have hs0 : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs1 : s < S := (min_le_left _ _).trans_lt (by linarith)
  have hs2 : μ * s < S := by
    have h1 : s ≤ S / (2 * μ) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : μ * s ≤ μ * (S / (2 * μ)) := by gcongr
    have h3 : μ * (S / (2 * μ)) = S / 2 := by field_simp
    linarith
  have hs3 : (1 + μ) * s < C.period := by
    have h1 : s ≤ C.period / (2 * (1 + μ)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (1 + μ) * s ≤ (1 + μ) * (C.period / (2 * (1 + μ))) := by gcongr
    have h3 : (1 + μ) * (C.period / (2 * (1 + μ))) = C.period / 2 := by field_simp
    linarith
  obtain ⟨ea, fa, -⟩ := h.at_add hs0 hs1
  obtain ⟨eb, fb, -⟩ := h.at_sub (mul_pos hμ hs0) hs2
  have hsh : (C.curve (t + s)).1 = (C.curve (t - μ * s)).1 := by
    rw [ea, eb, Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, e, smul_smul, mul_comm]
  have hc1 : complexDet (C.fwd (t - μ * s)).1 (C.fwd (t + s)).1 = 0 := by
    rw [fa, fb, e, Prod.fst_neg, complexDet_neg_left, complexDet_smul_right, complexDet_self]
    ring
  have hc2 : complexDet (C.fwd (t + s)).1 (C.fwd (t - μ * s)).1 = 0 := by
    rw [complexDet_comm, hc1, neg_zero]
  rcases lt_trichotomy (C.curve (t + s)).2 (C.curve (t - μ * s)).2 with hlt | heq | hgt
  · exact (C.crossing _ _ hsh hlt).2.2.1 hc1
  · obtain ⟨n, hn⟩ := C.eq_add_of_curve_eq _ _ (Prod.ext hsh heq)
    have hn' : (n : ℝ) * C.period = -((1 + μ) * s) := by linarith
    have h4 : 0 < (1 + μ) * s := by positivity
    rcases le_or_gt 0 n with h0 | h0
    · have : (0 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith
  · exact (C.crossing _ _ hsh.symm hgt).2.2.1 hc2

/-- At most two points of the curve lie over each point of the plane. -/
theorem preimage_cases (w : ℂ) :
    (∀ t, (C.curve t).1 ≠ w) ∨
    (∃ t₁, (C.curve t₁).1 = w ∧ ∀ t, (C.curve t).1 = w → ∃ n : ℤ, t = t₁ + n * C.period) ∨
    ∃ t₁ t₂, (C.curve t₁).1 = w ∧ (C.curve t₂).1 = w ∧ (C.curve t₂).2 < (C.curve t₁).2 ∧
      ∀ t, (C.curve t).1 = w →
        (∃ n : ℤ, t = t₂ + n * C.period) ∨ ∃ n : ℤ, t = t₁ + n * C.period := by
  by_cases h0 : ∃ t₁, (C.curve t₁).1 = w
  swap
  · exact Or.inl fun t ht => h0 ⟨t, ht⟩
  obtain ⟨t₁, ht₁⟩ := h0
  by_cases h1 : ∀ t, (C.curve t).1 = w → ∃ n : ℤ, t = t₁ + n * C.period
  · exact Or.inr (Or.inl ⟨t₁, ht₁, h1⟩)
  push Not at h1
  obtain ⟨t₂, ht₂, hne⟩ := h1
  refine Or.inr (Or.inr ?_)
  rcases lt_trichotomy (C.curve t₂).2 (C.curve t₁).2 with hlt | heq | hgt
  · refine ⟨t₁, t₂, ht₁, ht₂, hlt, fun t ht => ?_⟩
    exact (C.crossing t₂ t₁ (ht₂.trans ht₁.symm) hlt).2.2.2.2.2 t (ht.trans ht₂.symm)
  · obtain ⟨n, hn⟩ := C.eq_add_of_curve_eq t₁ t₂ (Prod.ext (ht₁.trans ht₂.symm) heq.symm)
    exact absurd hn (hne n)
  · refine ⟨t₂, t₁, ht₂, ht₁, hgt, fun t ht => ?_⟩
    exact (C.crossing t₁ t₂ (ht₁.trans ht₂.symm) hgt).2.2.2.2.2 t (ht.trans ht₁.symm)

/-- A bound that exists at each time, persists for smaller values and is periodic holds uniformly
over the times at which the curve lies over a given point of the plane. -/
theorem exists_uniform (w : ℂ) (Q : ℝ → ℝ → Prop) (hQ : ∀ t, ∃ v > 0, Q t v)
    (hmono : ∀ t v v', Q t v → 0 < v' → v' ≤ v → Q t v')
    (hper : ∀ t v (n : ℤ), Q t v → Q (t + n * C.period) v) :
    ∃ v > 0, ∀ t, (C.curve t).1 = w → Q t v := by
  rcases C.preimage_cases w with h | ⟨t₁, -, h⟩ | ⟨t₁, t₂, -, -, -, h⟩
  · exact ⟨1, one_pos, fun t ht => absurd ht (h t)⟩
  · obtain ⟨v, hv, hq⟩ := hQ t₁
    refine ⟨v, hv, fun t ht => ?_⟩
    obtain ⟨n, rfl⟩ := h t ht
    exact hper _ _ n hq
  · obtain ⟨v₁, hv₁, hq₁⟩ := hQ t₁
    obtain ⟨v₂, hv₂, hq₂⟩ := hQ t₂
    refine ⟨min v₁ v₂, lt_min hv₁ hv₂, fun t ht => ?_⟩
    rcases h t ht with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact hper _ _ n (hmono _ _ _ hq₂ (lt_min hv₁ hv₂) (min_le_right _ _))
    · exact hper _ _ n (hmono _ _ _ hq₁ (lt_min hv₁ hv₂) (min_le_left _ _))

/-- The times at which the shadow of the curve is near a point `w` of the plane are near times
at which the shadow is `w`, within their straight pieces. -/
theorem exists_near (w : ℂ) : ∃ r > 0, ∀ t', ‖(C.curve t').1 - w‖ < r →
    ∃ t S, (C.curve t).1 = w ∧ C.StraightOn t S ∧ |t' - t| < S := by
  choose S hS hstr using C.exists_straightOn
  set O : Set ℝ := ⋃ t ∈ {t | (C.curve t).1 = w}, Ioo (t - S t) (t + S t) with hO
  have hOo : IsOpen O := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hK : IsCompact (Icc 0 C.period \ O) := isCompact_Icc.diff hOo
  have hf : Continuous fun τ => ‖(C.curve τ).1 - w‖ :=
    ((continuous_fst.comp C.continuous_curve).sub continuous_const).norm
  have key : ∃ r > 0, ∀ τ ∈ Icc 0 C.period \ O, r ≤ ‖(C.curve τ).1 - w‖ := by
    rcases (Icc 0 C.period \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun τ hτ => by rw [he] at hτ; exact absurd hτ (notMem_empty _)⟩
    · obtain ⟨τ₀, hτ₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
      refine ⟨‖(C.curve τ₀).1 - w‖, ?_, fun τ hτ => hmin hτ⟩
      apply norm_pos_iff.2
      rw [sub_ne_zero]
      intro e
      apply hτ₀.2
      rw [hO]
      exact mem_biUnion (show τ₀ ∈ {t | (C.curve t).1 = w} from e)
        ⟨by linarith [hS τ₀], by linarith [hS τ₀]⟩
  obtain ⟨r, hr, hmin⟩ := key
  refine ⟨r, hr, fun t' ht' => ?_⟩
  have hp := C.period_pos
  set n := toIcoDiv hp 0 t' with hn
  set τ := toIcoMod hp 0 t' with hτ
  have hτmem : τ ∈ Ico 0 (0 + C.period) := toIcoMod_mem_Ico hp 0 t'
  rw [zero_add] at hτmem
  have hτeq : τ = t' - n • C.period := rfl
  have hcτ : C.curve τ = C.curve t' := by
    rw [hτeq]
    exact C.curve_periodic.sub_zsmul_eq n
  have hτO : τ ∈ O := by
    by_contra hnot
    have := hmin τ ⟨⟨hτmem.1, hτmem.2.le⟩, hnot⟩
    rw [hcτ] at this
    linarith
  rw [hO] at hτO
  obtain ⟨t, ht, hmem⟩ := mem_iUnion₂.1 hτO
  refine ⟨t + n * C.period, S t, ?_, (hstr t).add_int_mul n, ?_⟩
  · rw [C.curve_periodic.int_mul n]
    exact ht
  · have e : t' - (t + n * C.period) = τ - t := by
      rw [hτeq, zsmul_eq_mul]
      ring
    rw [e, abs_lt]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

variable {C}

/-- Along a straight piece the shadow moves with constant speed. -/
theorem StraightOn.norm_fst_sub {t S t' : ℝ} (h : C.StraightOn t S) (ht : |t' - t| < S) :
    (t ≤ t' ∧ C.curve t' = C.curve t + (t' - t) • C.fwd t) ∨
      (t' ≤ t ∧ C.curve t' = C.curve t + (t - t') • C.bwd t) := by
  rw [abs_lt] at ht
  rcases le_total t t' with hle | hle
  · left
    have := (h.1 (t' - t) ⟨by linarith, by linarith⟩).1
    rw [add_sub_cancel] at this
    exact ⟨hle, this⟩
  · right
    have := (h.1 (t - t') ⟨by linarith, by linarith⟩).2
    rw [sub_sub_cancel] at this
    exact ⟨hle, this⟩

/-- Along a straight piece the height changes at most by the slope bound times the distance of
the shadows. -/
theorem StraightOn.abs_snd_sub_le {t S t' : ℝ} (h : C.StraightOn t S) (ht : |t' - t| < S) :
    |(C.curve t').2 - (C.curve t).2| ≤ C.slope * ‖(C.curve t').1 - (C.curve t).1‖ := by
  rcases h.norm_fst_sub ht with ⟨hle, e⟩ | ⟨hle, e⟩
  · rw [e, Prod.snd_add, Prod.fst_add, add_sub_cancel_left, add_sub_cancel_left, Prod.smul_snd,
      Prod.smul_fst, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hle), smul_eq_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hle)]
    have := C.slope_fwd t
    nlinarith [sub_nonneg.2 hle]
  · rw [e, Prod.snd_add, Prod.fst_add, add_sub_cancel_left, add_sub_cancel_left, Prod.smul_snd,
      Prod.smul_fst, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hle), smul_eq_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hle)]
    have := C.slope_bwd t
    nlinarith [sub_nonneg.2 hle]

variable (C)

/-- The bound on the slopes of the curve is nonnegative. -/
theorem slope_nonneg : 0 ≤ C.slope := by
  have h := C.slope_fwd 0
  have h2 : 0 < ‖(C.fwd 0).1‖ := norm_pos_iff.2 (C.fwd_ne 0)
  by_contra hneg
  push Not at hneg
  nlinarith [abs_nonneg (C.fwd 0).2]

/-- The local model of the curve around a point `x` off the curve: a radius `r` and a time span
`S` such that the curve is straight up to `S` around each time at which it passes over or under
`x`, these straight pieces reach the boundary of the disc of radius `r` around the shadow of `x`,
they are the only parts of the curve whose shadow meets the disc, and over the disc each of them
stays by more than `r` above, or below, the height of `x`. -/
theorem exists_localModel (x : ℂ × ℝ) (hx : x ∉ range C.curve) : ∃ r > 0, ∃ S > 0,
    (∀ t, (C.curve t).1 = x.1 →
      C.StraightOn t S ∧ r ≤ S * ‖(C.fwd t).1‖ ∧ r ≤ S * ‖(C.bwd t).1‖) ∧
    (∀ t', ‖(C.curve t').1 - x.1‖ < r → ∃ t, (C.curve t).1 = x.1 ∧ |t' - t| < S) ∧
    ∀ t t', (C.curve t).1 = x.1 → |t' - t| < S → ‖(C.curve t').1 - x.1‖ < r →
      (x.2 < (C.curve t).2 → x.2 + r < (C.curve t').2) ∧
        ((C.curve t).2 < x.2 → (C.curve t').2 < x.2 - r) := by
  obtain ⟨v, hv, hall⟩ := C.exists_uniform x.1
    (fun t v => C.StraightOn t v ∧ v ≤ ‖(C.fwd t).1‖ ∧ v ≤ ‖(C.bwd t).1‖ ∧
      ((C.curve t).1 = x.1 → v ≤ |(C.curve t).2 - x.2|))
    (by
      intro t
      obtain ⟨S, hS, h⟩ := C.exists_straightOn t
      have h1 : 0 < ‖(C.fwd t).1‖ := norm_pos_iff.2 (C.fwd_ne t)
      have h2 : 0 < ‖(C.bwd t).1‖ := norm_pos_iff.2 (C.bwd_ne t)
      by_cases hc : (C.curve t).1 = x.1
      · have h3 : 0 < |(C.curve t).2 - x.2| := by
          rw [abs_pos, sub_ne_zero]
          intro e
          exact hx ⟨t, Prod.ext hc e⟩
        refine ⟨min S (min ‖(C.fwd t).1‖ (min ‖(C.bwd t).1‖ |(C.curve t).2 - x.2|)),
          lt_min hS (lt_min h1 (lt_min h2 h3)), h.mono (min_le_left _ _),
          (min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
          fun _ => (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
      · exact ⟨min S (min ‖(C.fwd t).1‖ ‖(C.bwd t).1‖), lt_min hS (lt_min h1 h2),
          h.mono (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans (min_le_right _ _), fun e => absurd e hc⟩)
    (fun t v v' h _ hv' => ⟨h.1.mono hv', hv'.trans h.2.1, hv'.trans h.2.2.1,
      fun e => hv'.trans (h.2.2.2 e)⟩)
    (by
      intro t v n h
      refine ⟨h.1.add_int_mul n, ?_, ?_, ?_⟩
      · rw [C.fwd_periodic.int_mul n]
        exact h.2.1
      · rw [C.bwd_periodic.int_mul n]
        exact h.2.2.1
      · rw [C.curve_periodic.int_mul n]
        exact h.2.2.2)
  obtain ⟨r₀, hr₀, hnear⟩ := C.exists_near x.1
  have hsl := C.slope_nonneg
  set r := min r₀ (min (v * v) (v / (2 * (C.slope + 1)))) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min (by positivity) (by positivity))
  have hr1 : r ≤ r₀ := min_le_left _ _
  have hr2 : r ≤ v * v := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : (C.slope + 1) * r ≤ v / 2 := by
    have h1 : r ≤ v / (2 * (C.slope + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (C.slope + 1) * r ≤ (C.slope + 1) * (v / (2 * (C.slope + 1))) := by gcongr
    have h3 : (C.slope + 1) * (v / (2 * (C.slope + 1))) = v / 2 := by field_simp
    linarith
  refine ⟨r, hr0, v, hv, fun t ht => ?_, fun t' ht' => ?_, fun t t' ht htt' ht' => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hall t ht
    exact ⟨h1, hr2.trans (by gcongr), hr2.trans (by gcongr)⟩
  · obtain ⟨t, S', ht, hstr, hlt⟩ := hnear t' (ht'.trans_le hr1)
    refine ⟨t, ht, ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := hall t ht
    have hf : 0 < ‖(C.fwd t).1‖ := norm_pos_iff.2 (C.fwd_ne t)
    have hb : 0 < ‖(C.bwd t).1‖ := norm_pos_iff.2 (C.bwd_ne t)
    rcases hstr.norm_fst_sub hlt with ⟨hle, e⟩ | ⟨hle, e⟩
    · have e2 : (C.curve t').1 - x.1 = (t' - t) • (C.fwd t).1 := by
        rw [e, ← ht, Prod.fst_add, add_sub_cancel_left, Prod.smul_fst]
      rw [e2, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hle)] at ht'
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      by_contra hge
      push Not at hge
      nlinarith
    · have e2 : (C.curve t').1 - x.1 = (t - t') • (C.bwd t).1 := by
        rw [e, ← ht, Prod.fst_add, add_sub_cancel_left, Prod.smul_fst]
      rw [e2, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hle)] at ht'
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      by_contra hge
      push Not at hge
      nlinarith
  · obtain ⟨h1, -, -, h4⟩ := hall t ht
    have hh := h1.abs_snd_sub_le htt'
    rw [ht] at hh
    have h5 := h4 ht
    have h6 : C.slope * ‖(C.curve t').1 - x.1‖ ≤ C.slope * r := by gcongr
    have h7 := abs_le.1 (hh.trans h6)
    constructor
    · intro hlt
      rw [abs_of_pos (sub_pos.2 hlt)] at h5
      linarith [h7.1]
    · intro hlt
      rw [abs_of_neg (sub_neg.2 hlt)] at h5
      linarith [h7.2]

/-! ### The sides of a strand -/

/-- The point `w` of the plane lies strictly on the right of the shadow of the curve near the
time `t`, the shadow being continued by two rays from the shadow of the point at time `t`. -/
def Right (t : ℝ) (w : ℂ) : Prop :=
  if 0 ≤ complexDet (-(C.bwd t).1) (C.fwd t).1 then
    complexDet (-(C.bwd t).1) (w - (C.curve t).1) < 0 ∨ complexDet (C.fwd t).1 (w - (C.curve t).1) < 0
  else complexDet (-(C.bwd t).1) (w - (C.curve t).1) < 0 ∧ complexDet (C.fwd t).1 (w - (C.curve t).1) < 0

/-- The right side of the strand at a time is invariant under the translations of the time by the
periods. -/
theorem right_add_int_mul (t : ℝ) (n : ℤ) (w : ℂ) :
    C.Right (t + n * C.period) w ↔ C.Right t w := by
  unfold Right
  rw [C.bwd_periodic.int_mul n, C.fwd_periodic.int_mul n, C.curve_periodic.int_mul n]

/-- The right side of the strand at a corner that turns to the left, or at a straight point: the
union of the right sides of the two pieces. -/
theorem right_of_nonneg {t : ℝ} (h : 0 ≤ complexDet (-(C.bwd t).1) (C.fwd t).1) (w : ℂ) :
    C.Right t w ↔ complexDet (-(C.bwd t).1) (w - (C.curve t).1) < 0 ∨
      complexDet (C.fwd t).1 (w - (C.curve t).1) < 0 := by
  unfold Right
  rw [if_pos h]

/-- The right side of the strand at a corner that turns to the right: the intersection of the
right sides of the two pieces. -/
theorem right_of_neg {t : ℝ} (h : complexDet (-(C.bwd t).1) (C.fwd t).1 < 0) (w : ℂ) :
    C.Right t w ↔ complexDet (-(C.bwd t).1) (w - (C.curve t).1) < 0 ∧
      complexDet (C.fwd t).1 (w - (C.curve t).1) < 0 := by
  unfold Right
  rw [if_neg (not_le.2 h)]

/-- The shadow of the point at time `t` is not on the right of its strand. -/
theorem not_right_self (t : ℝ) : ¬ C.Right t (C.curve t).1 := by
  unfold Right
  rw [sub_self, complexDet_zero_right, complexDet_zero_right]
  split_ifs <;> simp

/-- Where the curve is straight, the right side is a half-plane. -/
theorem right_iff_of_bwd_eq {t : ℝ} (h : C.bwd t = -C.fwd t) (w : ℂ) :
    C.Right t w ↔ complexDet (C.fwd t).1 (w - (C.curve t).1) < 0 := by
  unfold Right
  rw [h, Prod.fst_neg, neg_neg, complexDet_self, if_pos le_rfl, or_self]

/-- If the two directions of a strand are parallel, the strand is straight. -/
theorem exists_fwd_eq_smul {t : ℝ} (h : complexDet (-(C.bwd t).1) (C.fwd t).1 = 0) :
    ∃ ν : ℝ, 0 < ν ∧ (C.fwd t).1 = ν • -(C.bwd t).1 := by
  obtain ⟨ν, hν⟩ := exists_smul_of_complexDet_eq_zero (neg_ne_zero.2 (C.bwd_ne t)) h
  refine ⟨ν, ?_, hν⟩
  rcases lt_trichotomy ν 0 with hlt | heq | hgt
  · exfalso
    refine C.fwd_ne_smul_bwd t (neg_pos.2 hlt) ?_
    rw [hν, smul_neg, neg_smul]
  · exfalso
    apply C.fwd_ne t
    rw [hν, heq, zero_smul]
  · exact hgt

/-- Near a point of the forward ray of a strand, the right side of the strand is the right side
of the line of that ray. -/
theorem eventually_right_fwd (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ w in 𝓝 ((C.curve t).1 + μ • (C.fwd t).1),
      (C.Right t w ↔ complexDet (C.fwd t).1 (w - (C.curve t).1) < 0) := by
  have hval : complexDet (-(C.bwd t).1) ((C.curve t).1 + μ • (C.fwd t).1 - (C.curve t).1) =
      μ * complexDet (-(C.bwd t).1) (C.fwd t).1 := by
    rw [add_sub_cancel_left, complexDet_smul_right]
  have hcont : Continuous fun w : ℂ => complexDet (-(C.bwd t).1) (w - (C.curve t).1) :=
    (continuous_complexDet_right _).comp (continuous_id.sub continuous_const)
  rcases lt_trichotomy (complexDet (-(C.bwd t).1) (C.fwd t).1) 0 with hlt | heq | hgt
  · have hneg : complexDet (-(C.bwd t).1) ((C.curve t).1 + μ • (C.fwd t).1 - (C.curve t).1) < 0 := by
      rw [hval]
      exact mul_neg_of_pos_of_neg hμ hlt
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hneg] with w hw
    unfold Right
    rw [if_neg (not_le.2 hlt)]
    exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
  · obtain ⟨ν, hν, e⟩ := C.exists_fwd_eq_smul heq
    refine Filter.Eventually.of_forall fun w => ?_
    unfold Right
    rw [if_pos heq.ge]
    have e2 : complexDet (C.fwd t).1 (w - (C.curve t).1) =
        ν * complexDet (-(C.bwd t).1) (w - (C.curve t).1) := by
      rw [e, complexDet_smul_left]
    rw [e2]
    constructor
    · rintro (h | h)
      · exact mul_neg_of_pos_of_neg hν h
      · exact h
    · exact fun h => Or.inr h
  · have hpos : 0 < complexDet (-(C.bwd t).1) ((C.curve t).1 + μ • (C.fwd t).1 - (C.curve t).1) := by
      rw [hval]
      exact mul_pos hμ hgt
    filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt hpos] with w hw
    unfold Right
    rw [if_pos hgt.le]
    exact ⟨fun h => h.resolve_left (not_lt.2 hw.le), fun h => Or.inr h⟩

/-- Near a point of the backward ray of a strand, the right side of the strand is the right side
of the line of that ray. -/
theorem eventually_right_bwd (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ w in 𝓝 ((C.curve t).1 + μ • (C.bwd t).1),
      (C.Right t w ↔ complexDet (-(C.bwd t).1) (w - (C.curve t).1) < 0) := by
  have hval : complexDet (C.fwd t).1 ((C.curve t).1 + μ • (C.bwd t).1 - (C.curve t).1) =
      μ * complexDet (-(C.bwd t).1) (C.fwd t).1 := by
    rw [add_sub_cancel_left, complexDet_smul_right, complexDet_neg_left, complexDet_comm (C.fwd t).1]
  have hcont : Continuous fun w : ℂ => complexDet (C.fwd t).1 (w - (C.curve t).1) :=
    (continuous_complexDet_right _).comp (continuous_id.sub continuous_const)
  rcases lt_trichotomy (complexDet (-(C.bwd t).1) (C.fwd t).1) 0 with hlt | heq | hgt
  · have hneg : complexDet (C.fwd t).1 ((C.curve t).1 + μ • (C.bwd t).1 - (C.curve t).1) < 0 := by
      rw [hval]
      exact mul_neg_of_pos_of_neg hμ hlt
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hneg] with w hw
    unfold Right
    rw [if_neg (not_le.2 hlt)]
    exact ⟨fun h => h.1, fun h => ⟨h, hw⟩⟩
  · obtain ⟨ν, hν, e⟩ := C.exists_fwd_eq_smul heq
    refine Filter.Eventually.of_forall fun w => ?_
    unfold Right
    rw [if_pos heq.ge]
    have e2 : complexDet (C.fwd t).1 (w - (C.curve t).1) =
        ν * complexDet (-(C.bwd t).1) (w - (C.curve t).1) := by
      rw [e, complexDet_smul_left]
    rw [e2]
    constructor
    · rintro (h | h)
      · exact h
      · by_contra hge
        push Not at hge
        nlinarith
    · exact fun h => Or.inl h
  · have hpos : 0 < complexDet (C.fwd t).1 ((C.curve t).1 + μ • (C.bwd t).1 - (C.curve t).1) := by
      rw [hval]
      exact mul_pos hμ hgt
    filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt hpos] with w hw
    unfold Right
    rw [if_pos hgt.le]
    exact ⟨fun h => h.resolve_right (not_lt.2 hw.le), fun h => Or.inl h⟩

/-- Away from the two rays of a strand, the right side of the strand is open and closed. -/
theorem eventually_right_iff (t : ℝ) {w : ℂ}
    (hf : ∀ μ : ℝ, 0 ≤ μ → w ≠ (C.curve t).1 + μ • (C.fwd t).1)
    (hb : ∀ μ : ℝ, 0 ≤ μ → w ≠ (C.curve t).1 + μ • (C.bwd t).1) :
    ∀ᶠ w' in 𝓝 w, (C.Right t w' ↔ C.Right t w) := by
  have hc1 : Continuous fun w : ℂ => complexDet (-(C.bwd t).1) (w - (C.curve t).1) :=
    (continuous_complexDet_right _).comp (continuous_id.sub continuous_const)
  have hc2 : Continuous fun w : ℂ => complexDet (C.fwd t).1 (w - (C.curve t).1) :=
    (continuous_complexDet_right _).comp (continuous_id.sub continuous_const)
  have key : ∀ f : ℂ → ℝ, Continuous f → f w ≠ 0 → ∀ᶠ w' in 𝓝 w, (f w' < 0 ↔ f w < 0) := by
    intro f hf hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hlt] with w' hw'
      exact ⟨fun _ => hlt, fun _ => hw'⟩
    · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hgt] with w' hw'
      exact ⟨fun h => absurd h (not_lt.2 hw'.le), fun h => absurd h (not_lt.2 hgt.le)⟩
  by_cases h1 : complexDet (-(C.bwd t).1) (w - (C.curve t).1) = 0
  · obtain ⟨μ, hμ⟩ := exists_smul_of_complexDet_eq_zero (neg_ne_zero.2 (C.bwd_ne t)) h1
    have hμ0 : 0 < μ := by
      by_contra hle
      push Not at hle
      refine hb (-μ) (by linarith) ?_
      rw [neg_smul, ← smul_neg, ← hμ]
      ring
    have hval : complexDet (C.fwd t).1 (w - (C.curve t).1) =
        -(μ * complexDet (-(C.bwd t).1) (C.fwd t).1) := by
      rw [hμ, complexDet_smul_right, complexDet_comm (C.fwd t).1]
      ring
    rcases lt_trichotomy (complexDet (-(C.bwd t).1) (C.fwd t).1) 0 with hlt | heq | hgt
    · have hpos : 0 < complexDet (C.fwd t).1 (w - (C.curve t).1) := by
        rw [hval]
        nlinarith
      filter_upwards [continuousAt_const.eventually_lt hc2.continuousAt hpos] with w' hw'
      rw [C.right_of_neg hlt, C.right_of_neg hlt]
      exact ⟨fun h => absurd h.2 (not_lt.2 hw'.le), fun h => absurd h.2 (not_lt.2 hpos.le)⟩
    · exfalso
      obtain ⟨ν, hν, e⟩ := C.exists_fwd_eq_smul heq
      refine hf (μ / ν) (by positivity) ?_
      rw [e, smul_smul, div_mul_cancel₀ _ hν.ne', ← hμ]
      ring
    · have hneg : complexDet (C.fwd t).1 (w - (C.curve t).1) < 0 := by
        rw [hval]
        nlinarith
      filter_upwards [hc2.continuousAt.eventually_lt continuousAt_const hneg] with w' hw'
      rw [C.right_of_nonneg hgt.le, C.right_of_nonneg hgt.le]
      exact ⟨fun _ => Or.inr hneg, fun _ => Or.inr hw'⟩
  by_cases h2 : complexDet (C.fwd t).1 (w - (C.curve t).1) = 0
  · obtain ⟨μ, hμ⟩ := exists_smul_of_complexDet_eq_zero (C.fwd_ne t) h2
    have hμ0 : μ < 0 := by
      by_contra hle
      push Not at hle
      refine hf μ hle ?_
      rw [← hμ]
      ring
    have hval : complexDet (-(C.bwd t).1) (w - (C.curve t).1) =
        μ * complexDet (-(C.bwd t).1) (C.fwd t).1 := by
      rw [hμ, complexDet_smul_right]
    rcases lt_trichotomy (complexDet (-(C.bwd t).1) (C.fwd t).1) 0 with hlt | heq | hgt
    · have hpos : 0 < complexDet (-(C.bwd t).1) (w - (C.curve t).1) := by
        rw [hval]
        nlinarith
      filter_upwards [continuousAt_const.eventually_lt hc1.continuousAt hpos] with w' hw'
      rw [C.right_of_neg hlt, C.right_of_neg hlt]
      exact ⟨fun h => absurd h.1 (not_lt.2 hw'.le), fun h => absurd h.1 (not_lt.2 hpos.le)⟩
    · exfalso
      apply h1
      rw [hval, heq, mul_zero]
    · have hneg : complexDet (-(C.bwd t).1) (w - (C.curve t).1) < 0 := by
        rw [hval]
        nlinarith
      filter_upwards [hc1.continuousAt.eventually_lt continuousAt_const hneg] with w' hw'
      rw [C.right_of_nonneg hgt.le, C.right_of_nonneg hgt.le]
      exact ⟨fun _ => Or.inl hneg, fun _ => Or.inl hw'⟩
  · filter_upwards [key _ hc1 h1, key _ hc2 h2] with w' hw1 hw2
    unfold Right
    rw [hw1, hw2]

/-! ### The potentials -/

/-- The point `x` of space lies below the point of the curve at time `t`. -/
def Above (x : ℂ × ℝ) (t : ℝ) : Prop :=
  (C.curve t).1 = x.1 ∧ x.2 < (C.curve t).2

/-- Lying above a point is invariant under the translations of the time by the periods. -/
theorem above_add_int_mul (x : ℂ × ℝ) (t : ℝ) (n : ℤ) :
    C.Above x (t + n * C.period) ↔ C.Above x t := by
  unfold Above
  rw [C.curve_periodic.int_mul n]

open Classical in
/-- The potential of one strand: the reflection at its colour on its right side, the identity
elsewhere. -/
noncomputable def pot1 (t : ℝ) (w : ℂ) : Equiv.Perm (ZMod N) :=
  if C.Right t w then colourRefl (C.colF t) else 1

open Classical in
/-- The potential of two strands that complexDet, the first being the upper one: the product of the
potential of the upper strand and of that of the lower strand, taken with the colour of the half
of the lower strand that lies on the left of the upper strand. -/
noncomputable def pot2 (t₁ t₂ : ℝ) (w : ℂ) : Equiv.Perm (ZMod N) :=
  (if C.Right t₁ w then colourRefl (C.colF t₁) else 1) *
    if C.Right t₂ w then
      colourRefl (if 0 < complexDet (C.fwd t₁).1 (C.fwd t₂).1 then C.colF t₂ else C.colB t₂)
    else 1

/-- The potential of one strand is invariant under the translations of the time by the periods. -/
theorem pot1_add_int_mul (t : ℝ) (n : ℤ) (w : ℂ) : C.pot1 (t + n * C.period) w = C.pot1 t w := by
  unfold pot1
  rw [C.colF_periodic.int_mul n t]
  by_cases h : C.Right t w
  · rw [if_pos h, if_pos ((C.right_add_int_mul t n w).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((C.right_add_int_mul t n w).1 h')]

/-- The potential of two strands is invariant under the translations of the two times by the
periods. -/
theorem pot2_add_int_mul (t₁ t₂ : ℝ) (n m : ℤ) (w : ℂ) :
    C.pot2 (t₁ + n * C.period) (t₂ + m * C.period) w = C.pot2 t₁ t₂ w := by
  unfold pot2
  rw [C.colF_periodic.int_mul n t₁, C.colF_periodic.int_mul m t₂, C.colB_periodic.int_mul m t₂,
    C.fwd_periodic.int_mul n t₁, C.fwd_periodic.int_mul m t₂]
  congr 1
  · by_cases h : C.Right t₁ w
    · rw [if_pos h, if_pos ((C.right_add_int_mul t₁ n w).2 h)]
    · rw [if_neg h, if_neg fun h' => h ((C.right_add_int_mul t₁ n w).1 h')]
  · by_cases h : C.Right t₂ w
    · rw [if_pos h, if_pos ((C.right_add_int_mul t₂ m w).2 h)]
    · rw [if_neg h, if_neg fun h' => h ((C.right_add_int_mul t₂ m w).1 h')]

open Classical in
/-- The potential around a point `x` off the curve, as a function of a second point `y`: the
potential of the strands that pass above `x`, at the shadow of `y`. -/
noncomputable def pot (x y : ℂ × ℝ) : Equiv.Perm (ZMod N) :=
  if h : ∃ t₁ t₂, C.Above x t₁ ∧ C.Above x t₂ ∧ (C.curve t₂).2 < (C.curve t₁).2 then
    C.pot2 h.choose h.choose_spec.choose y.1
  else if h : ∃ t, C.Above x t then C.pot1 h.choose y.1 else 1

/-- No strand, one strand or two strands pass above a point. -/
theorem above_cases (x : ℂ × ℝ) :
    (∀ t, ¬ C.Above x t) ∨
    (∃ t₁, C.Above x t₁ ∧ ∀ t, C.Above x t → ∃ n : ℤ, t = t₁ + n * C.period) ∨
    ∃ t₁ t₂, C.Above x t₁ ∧ C.Above x t₂ ∧ (C.curve t₂).2 < (C.curve t₁).2 := by
  rcases C.preimage_cases x.1 with h | ⟨t₁, ht₁, h⟩ | ⟨t₁, t₂, ht₁, ht₂, hlt, h⟩
  · exact Or.inl fun t ht => h t ht.1
  · by_cases ha : x.2 < (C.curve t₁).2
    · exact Or.inr (Or.inl ⟨t₁, ⟨ht₁, ha⟩, fun t ht => h t ht.1⟩)
    · refine Or.inl fun t ht => ha ?_
      obtain ⟨n, rfl⟩ := h t ht.1
      have := ht.2
      rwa [C.curve_periodic.int_mul n] at this
  · by_cases ha₂ : x.2 < (C.curve t₂).2
    · exact Or.inr (Or.inr ⟨t₁, t₂, ⟨ht₁, ha₂.trans hlt⟩, ⟨ht₂, ha₂⟩, hlt⟩)
    by_cases ha₁ : x.2 < (C.curve t₁).2
    · refine Or.inr (Or.inl ⟨t₁, ⟨ht₁, ha₁⟩, fun t ht => ?_⟩)
      rcases h t ht.1 with ⟨n, rfl⟩ | hn
      · exfalso
        have := ht.2
        rw [C.curve_periodic.int_mul n] at this
        exact ha₂ this
      · exact hn
    · refine Or.inl fun t ht => ?_
      rcases h t ht.1 with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have := ht.2
        rw [C.curve_periodic.int_mul n] at this
        exact ha₂ this
      · have := ht.2
        rw [C.curve_periodic.int_mul n] at this
        exact ha₁ this

/-- The potential based at a point with no point of the curve above it is trivial. -/
theorem pot_eq_one {x : ℂ × ℝ} (h : ∀ t, ¬ C.Above x t) (y : ℂ × ℝ) : C.pot x y = 1 := by
  unfold pot
  rw [dif_neg, dif_neg]
  · rintro ⟨t, ht⟩
    exact h t ht
  · rintro ⟨t₁, -, ht₁, -⟩
    exact h t₁ ht₁

/-- The potential based at a point with exactly one point of the curve above it, up to the
periods, is the potential of the strand through that point. -/
theorem pot_eq_pot1 {x : ℂ × ℝ} {t₁ : ℝ} (h₁ : C.Above x t₁)
    (huniq : ∀ t, C.Above x t → ∃ n : ℤ, t = t₁ + n * C.period) (y : ℂ × ℝ) :
    C.pot x y = C.pot1 t₁ y.1 := by
  have hno : ¬ ∃ s₁ s₂, C.Above x s₁ ∧ C.Above x s₂ ∧ (C.curve s₂).2 < (C.curve s₁).2 := by
    rintro ⟨s₁, s₂, hs₁, hs₂, hlt⟩
    obtain ⟨n, rfl⟩ := huniq s₁ hs₁
    obtain ⟨m, rfl⟩ := huniq s₂ hs₂
    rw [C.curve_periodic.int_mul n, C.curve_periodic.int_mul m] at hlt
    exact lt_irrefl _ hlt
  have hex : ∃ t, C.Above x t := ⟨t₁, h₁⟩
  unfold pot
  rw [dif_neg hno, dif_pos hex]
  obtain ⟨n, hn⟩ := huniq _ hex.choose_spec
  rw [hn, C.pot1_add_int_mul]

/-- The potential based at a point with two points of the curve above it, at different heights,
is the potential of the two strands, the higher one first. -/
theorem pot_eq_pot2 {x : ℂ × ℝ} {t₁ t₂ : ℝ} (h₁ : C.Above x t₁) (h₂ : C.Above x t₂)
    (hlt : (C.curve t₂).2 < (C.curve t₁).2) (y : ℂ × ℝ) : C.pot x y = C.pot2 t₁ t₂ y.1 := by
  have hex : ∃ s₁ s₂, C.Above x s₁ ∧ C.Above x s₂ ∧ (C.curve s₂).2 < (C.curve s₁).2 :=
    ⟨t₁, t₂, h₁, h₂, hlt⟩
  unfold pot
  rw [dif_pos hex]
  obtain ⟨hs₁, hs₂, hs⟩ := hex.choose_spec.choose_spec
  have hall := (C.crossing t₂ t₁ (h₂.1.trans h₁.1.symm) hlt).2.2.2.2.2
  have hh : ∀ (s : ℝ) (n : ℤ) (t : ℝ), s = t + n * C.period → (C.curve s).2 = (C.curve t).2 :=
    fun s n t e => by rw [e, C.curve_periodic.int_mul n]
  have e₁ : ∃ n : ℤ, hex.choose = t₁ + n * C.period := by
    rcases hall _ (hs₁.1.trans h₂.1.symm) with ⟨n, hn⟩ | hn
    · exfalso
      have h3 := hh _ n _ hn
      rcases hall _ (hs₂.1.trans h₂.1.symm) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h4 := hh _ m _ hm
        linarith
      · have h4 := hh _ m _ hm
        linarith
    · exact hn
  obtain ⟨n, hn⟩ := e₁
  have e₂ : ∃ m : ℤ, hex.choose_spec.choose = t₂ + m * C.period := by
    rcases hall _ (hs₂.1.trans h₂.1.symm) with hm | ⟨m, hm⟩
    · exact hm
    · exfalso
      have h3 := hh _ n _ hn
      have h4 := hh _ m _ hm
      linarith
  obtain ⟨m, hm⟩ := e₂
  exact (congrArg₂ (fun a b => C.pot2 a b y.1) hn hm).trans (C.pot2_add_int_mul t₁ t₂ n m y.1)

/-- The potential of one strand, when the right side of the strand is described by a decidable
proposition. -/
theorem pot1_eq_ite (t : ℝ) (w : ℂ) {P : Prop} [Decidable P] (h : C.Right t w ↔ P) :
    C.pot1 t w = if P then colourRefl (C.colF t) else 1 := by
  unfold pot1
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.2 hP)]
  · rw [if_neg hP, if_neg fun h' => hP (h.1 h')]

/-- The potential of one strand takes the same value at two points that lie on the same side of
the strand. -/
theorem pot1_congr (t : ℝ) {w w' : ℂ} (h : C.Right t w ↔ C.Right t w') :
    C.pot1 t w = C.pot1 t w' := by
  unfold pot1
  by_cases hP : C.Right t w'
  · rw [if_pos hP, if_pos (h.2 hP)]
  · rw [if_neg hP, if_neg fun h' => hP (h.1 h')]

/-- The potential of a strand at a time where the curve does not turn: the reflection at the
colour on the right of the line of the strand. -/
theorem pot1_of_bwd_eq {t : ℝ} (h : C.bwd t = -C.fwd t) (w : ℂ) :
    C.pot1 t w = if complexDet (C.fwd t).1 (w - (C.curve t).1) < 0 then colourRefl (C.colF t) else 1 :=
  C.pot1_eq_ite t w (C.right_iff_of_bwd_eq h w)

variable {C}

/-- The potential of the strand at a time on the straight piece after `t`. -/
theorem StraightOn.pot1_add {t S μ : ℝ} (h : C.StraightOn t S) (hμ : 0 < μ) (hμS : μ < S)
    (w : ℂ) : C.pot1 (t + μ) w =
      if complexDet (C.fwd t).1 (w - (C.curve t).1) < 0 then colourRefl (C.colF t) else 1 := by
  obtain ⟨e, ef, eb, ec, -⟩ := h.at_add hμ hμS
  rw [C.pot1_of_bwd_eq (by rw [eb, ef]), ef, ec, e, Prod.fst_add, Prod.smul_fst, ← sub_sub,
    complexDet_sub_right, complexDet_smul_right, complexDet_self, mul_zero, sub_zero]

/-- The potential of the strand at a time on the straight piece before `t`. -/
theorem StraightOn.pot1_sub {t S μ : ℝ} (h : C.StraightOn t S) (hμ : 0 < μ) (hμS : μ < S)
    (w : ℂ) : C.pot1 (t - μ) w =
      if complexDet (-(C.bwd t).1) (w - (C.curve t).1) < 0 then colourRefl (C.colB t) else 1 := by
  obtain ⟨e, ef, eb, ec, -⟩ := h.at_sub hμ hμS
  have hcr : complexDet (-(C.bwd t).1) (w - ((C.curve t).1 + μ • (C.bwd t).1)) =
      complexDet (-(C.bwd t).1) (w - (C.curve t).1) := by
    rw [← sub_sub, complexDet_sub_right, complexDet_smul_right, complexDet_neg_left (C.bwd t).1 (C.bwd t).1,
      complexDet_self]
    ring
  rw [C.pot1_of_bwd_eq (by rw [eb, ef, neg_neg]), ef, ec, e, Prod.fst_neg, Prod.fst_add,
    Prod.smul_fst, hcr]

/-- A time on a straight piece around `t` is `t`, or lies after it, or before it. -/
theorem StraightOn.cases {t S t' : ℝ} (h : C.StraightOn t S) (ht : |t' - t| < S) :
    t' = t ∨
    (∃ μ, 0 < μ ∧ μ < S ∧ t' = t + μ ∧ (C.curve t').1 = (C.curve t).1 + μ • (C.fwd t).1) ∨
    ∃ μ, 0 < μ ∧ μ < S ∧ t' = t - μ ∧ (C.curve t').1 = (C.curve t).1 + μ • (C.bwd t).1 := by
  rw [abs_lt] at ht
  rcases lt_trichotomy t' t with hlt | heq | hgt
  · refine Or.inr (Or.inr ⟨t - t', by linarith, by linarith, by ring, ?_⟩)
    have := (h.at_sub (s := t - t') (by linarith) (by linarith)).1
    rw [sub_sub_cancel] at this
    rw [this, Prod.fst_add, Prod.smul_fst]
  · exact Or.inl heq
  · refine Or.inr (Or.inl ⟨t' - t, by linarith, by linarith, by ring, ?_⟩)
    have := (h.at_add (s := t' - t) (by linarith) (by linarith)).1
    rw [add_sub_cancel] at this
    rw [this, Prod.fst_add, Prod.smul_fst]

variable (C)

/-- Near a point of the straight piece after the time `t`, the potential of the strand at `t` is
the reflection at its colour on the right of the line of that piece. -/
theorem eventually_pot1_fwd (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ w in 𝓝 ((C.curve t).1 + μ • (C.fwd t).1), C.pot1 t w =
      if complexDet (C.fwd t).1 (w - (C.curve t).1) < 0 then colourRefl (C.colF t) else 1 := by
  filter_upwards [C.eventually_right_fwd t hμ] with w hw
  exact C.pot1_eq_ite t w hw

/-- Near a point of the straight piece before the time `t`, the potential of the strand at `t`
is the reflection at its colour on the right of the line of that piece. -/
theorem eventually_pot1_bwd (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ w in 𝓝 ((C.curve t).1 + μ • (C.bwd t).1), C.pot1 t w =
      if complexDet (-(C.bwd t).1) (w - (C.curve t).1) < 0 then colourRefl (C.colF t) else 1 := by
  filter_upwards [C.eventually_right_bwd t hμ] with w hw
  exact C.pot1_eq_ite t w hw

/-- The potential of the strand at `t` is locally constant off the two rays that continue the
pieces of the curve after and before `t`. -/
theorem eventually_pot1_eq (t : ℝ) {w : ℂ}
    (hf : ∀ μ : ℝ, 0 ≤ μ → w ≠ (C.curve t).1 + μ • (C.fwd t).1)
    (hb : ∀ μ : ℝ, 0 ≤ μ → w ≠ (C.curve t).1 + μ • (C.bwd t).1) :
    ∀ᶠ w' in 𝓝 w, C.pot1 t w' = C.pot1 t w := by
  filter_upwards [C.eventually_right_iff t hf hb] with w' hw'
  exact C.pot1_congr t hw'

/-- The potential of two strands, when the right sides of the two strands are described by
decidable propositions. -/
theorem pot2_eq_ite (t₁ t₂ : ℝ) (w : ℂ) {P₁ P₂ : Prop} [Decidable P₁] [Decidable P₂]
    (h₁ : C.Right t₁ w ↔ P₁) (h₂ : C.Right t₂ w ↔ P₂) :
    C.pot2 t₁ t₂ w = (if P₁ then colourRefl (C.colF t₁) else 1) *
      if P₂ then colourRefl (if 0 < complexDet (C.fwd t₁).1 (C.fwd t₂).1 then C.colF t₂ else C.colB t₂)
      else 1 := by
  unfold pot2
  congr 1
  · by_cases hP : P₁
    · rw [if_pos hP, if_pos (h₁.2 hP)]
    · rw [if_neg hP, if_neg fun h' => hP (h₁.1 h')]
  · by_cases hP : P₂
    · rw [if_pos hP, if_pos (h₂.2 hP)]
    · rw [if_neg hP, if_neg fun h' => hP (h₂.1 h')]

/-- The side of a line on which a point lies does not change near a point off the line. -/
theorem eventually_complexDet_lt_iff (a c : ℂ) {w : ℂ} (h : complexDet a (w - c) ≠ 0) :
    ∀ᶠ w' in 𝓝 w, (complexDet a (w' - c) < 0 ↔ complexDet a (w - c) < 0) := by
  have hc : Continuous fun w : ℂ => complexDet a (w - c) :=
    (continuous_complexDet_right _).comp (continuous_id.sub continuous_const)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hlt] with w' hw'
    exact ⟨fun _ => hlt, fun _ => hw'⟩
  · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hgt] with w' hw'
    exact ⟨fun h => absurd h (not_lt.2 hw'.le), fun h => absurd h (not_lt.2 hgt.le)⟩

variable {C}

/-- The shadow of a straight strand, with a signed time. -/
theorem StraightOn.fst_signed {t S σ : ℝ} (h : C.StraightOn t S) (hs : C.bwd t = -C.fwd t)
    (hσ : |σ| < S) : (C.curve (t + σ)).1 = (C.curve t).1 + σ • (C.fwd t).1 := by
  rw [abs_lt] at hσ
  rcases lt_trichotomy σ 0 with hlt | heq | hgt
  · have := (h.at_sub (s := -σ) (by linarith) (by linarith)).1
    rw [sub_neg_eq_add] at this
    rw [this, hs, Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_neg, neg_smul, neg_neg]
  · rw [heq, add_zero, zero_smul, add_zero]
  · rw [(h.at_add hgt hσ.2).1, Prod.fst_add, Prod.smul_fst]

/-- The potential of a straight strand at a time near `t`. -/
theorem StraightOn.pot1_signed {t S σ : ℝ} (h : C.StraightOn t S) (hs : C.bwd t = -C.fwd t)
    (hσ : |σ| < S) (hσ0 : σ ≠ 0) (w : ℂ) : C.pot1 (t + σ) w =
      if complexDet (C.fwd t).1 (w - (C.curve t).1) < 0 then
        colourRefl (if 0 < σ then C.colF t else C.colB t) else 1 := by
  rw [abs_lt] at hσ
  rcases lt_or_gt_of_ne hσ0 with hlt | hgt
  · have := h.pot1_sub (μ := -σ) (by linarith) (by linarith) w
    rw [sub_neg_eq_add] at this
    rw [this, if_neg (not_lt.2 hlt.le), hs, Prod.fst_neg, neg_neg]
  · rw [h.pot1_add hgt hσ.2, if_pos hgt]

variable (C)

/-! ### Charts -/

/-- The radius `r` and the time span `S` give a local model of the curve around the point `x`
off the curve, as in `exists_localModel`. -/
structure IsChart (x : ℂ × ℝ) (r S : ℝ) : Prop where
  not_mem : x ∉ range C.curve
  pos : 0 < r
  span_pos : 0 < S
  straight : ∀ t, (C.curve t).1 = x.1 →
    C.StraightOn t S ∧ r ≤ S * ‖(C.fwd t).1‖ ∧ r ≤ S * ‖(C.bwd t).1‖
  near : ∀ t', ‖(C.curve t').1 - x.1‖ < r → ∃ t, (C.curve t).1 = x.1 ∧ |t' - t| < S
  height : ∀ t t', (C.curve t).1 = x.1 → |t' - t| < S → ‖(C.curve t').1 - x.1‖ < r →
    (x.2 < (C.curve t).2 → x.2 + r < (C.curve t').2) ∧
      ((C.curve t).2 < x.2 → (C.curve t').2 < x.2 - r)

/-- Every point off the curve has a chart. -/
theorem exists_isChart (x : ℂ × ℝ) (hx : x ∉ range C.curve) : ∃ r S, C.IsChart x r S := by
  obtain ⟨r, hr, S, hS, h1, h2, h3⟩ := C.exists_localModel x hx
  exact ⟨r, S, hx, hr, hS, h1, h2, h3⟩

namespace IsChart

variable {C} {x y : ℂ × ℝ} {r S : ℝ}

/-- Over a point of the chart, a point of a straight piece through the centre line is above the
point exactly when the piece passes above the centre. -/
theorem above_iff (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) (hy2 : |y.2 - x.2| < r) {t t' : ℝ}
    (ht : (C.curve t).1 = x.1) (htt' : |t' - t| < S) (ht' : (C.curve t').1 = y.1) :
    C.Above y t' ↔ C.Above x t := by
  have h1 := h.height t t' ht htt' (by rw [ht']; exact hy1)
  rw [abs_lt] at hy2
  constructor
  · intro hab
    refine ⟨ht, ?_⟩
    by_contra hnot
    push Not at hnot
    have hne : (C.curve t).2 ≠ x.2 := fun e => h.not_mem ⟨t, Prod.ext ht e⟩
    have := h1.2 (lt_of_le_of_ne hnot hne)
    have := hab.2
    linarith
  · intro hab
    exact ⟨ht', by linarith [h1.1 hab.2]⟩

/-- In a chart around `x`, a time at which the curve passes over or under a point of the chart is
close to a time at which it passes over or under `x`. -/
theorem exists_base (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) {t' : ℝ}
    (ht' : (C.curve t').1 = y.1) : ∃ t, (C.curve t).1 = x.1 ∧ |t' - t| < S :=
  h.near t' (by rw [ht']; exact hy1)

/-- The chart does not meet the curve. -/
theorem not_mem_of_mem (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) (hy2 : |y.2 - x.2| < r) :
    y ∉ range C.curve := by
  rintro ⟨t', rfl⟩
  obtain ⟨t, ht, htt'⟩ := h.exists_base hy1 rfl
  have h1 := h.height t t' ht htt' hy1
  rw [abs_lt] at hy2
  have hne : (C.curve t).2 ≠ x.2 := fun e => h.not_mem ⟨t, Prod.ext ht e⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [h1.2 hlt]
  · linarith [h1.1 hgt]

/-- A point of the chart whose shadow lies on the forward ray of a strand through the centre line
lies on the vertical line of a point of that strand. -/
theorem fwd_mem (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) {t μ : ℝ}
    (ht : (C.curve t).1 = x.1) (hμ : 0 < μ) (e : y.1 = x.1 + μ • (C.fwd t).1) :
    μ < S ∧ (C.curve (t + μ)).1 = y.1 := by
  obtain ⟨hstr, hrf, -⟩ := h.straight t ht
  have hpos : 0 < ‖(C.fwd t).1‖ := norm_pos_iff.2 (C.fwd_ne t)
  have hμS : μ < S := by
    rw [e, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le] at hy1
    by_contra hge
    push Not at hge
    nlinarith
  refine ⟨hμS, ?_⟩
  rw [(hstr.at_add hμ hμS).1, Prod.fst_add, Prod.smul_fst, ht, e]

/-- In a chart around `x`, if the shadow of a point of the chart lies at the parameter `μ` on the
ray that continues the piece of the curve before a time `t` at which the curve passes over or
under `x`, then the curve has this shadow at the time `t - μ`. -/
theorem bwd_mem (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) {t μ : ℝ}
    (ht : (C.curve t).1 = x.1) (hμ : 0 < μ) (e : y.1 = x.1 + μ • (C.bwd t).1) :
    μ < S ∧ (C.curve (t - μ)).1 = y.1 := by
  obtain ⟨hstr, -, hrb⟩ := h.straight t ht
  have hpos : 0 < ‖(C.bwd t).1‖ := norm_pos_iff.2 (C.bwd_ne t)
  have hμS : μ < S := by
    rw [e, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le] at hy1
    by_contra hge
    push Not at hge
    nlinarith
  refine ⟨hμS, ?_⟩
  rw [(hstr.at_sub hμ hμS).1, Prod.fst_add, Prod.smul_fst, ht, e]

/-- If no strand passes above the centre of a chart, none passes above any of its points. -/
theorem not_above (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) (hy2 : |y.2 - x.2| < r)
    (h0 : ∀ t, ¬ C.Above x t) (t' : ℝ) : ¬ C.Above y t' := by
  intro hab
  obtain ⟨t, ht, htt'⟩ := h.exists_base hy1 hab.1
  exact h0 t ((h.above_iff hy1 hy2 ht htt' hab.1).1 hab)

/-- The times above a point of the chart, when exactly one strand passes above the centre. -/
theorem above_cases_one (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) (hy2 : |y.2 - x.2| < r)
    {t₁ : ℝ} (ht₁ : C.Above x t₁)
    (huniq : ∀ t, C.Above x t → ∃ n : ℤ, t = t₁ + n * C.period) {t' : ℝ} (hab : C.Above y t') :
    ∃ n : ℤ, (t' = t₁ + n * C.period ∧ y.1 = x.1) ∨
      (∃ μ, 0 < μ ∧ μ < S ∧ t' = t₁ + μ + n * C.period ∧ y.1 = x.1 + μ • (C.fwd t₁).1) ∨
      ∃ μ, 0 < μ ∧ μ < S ∧ t' = t₁ - μ + n * C.period ∧ y.1 = x.1 + μ • (C.bwd t₁).1 := by
  obtain ⟨t, ht, htt'⟩ := h.exists_base hy1 hab.1
  have habx : C.Above x t := (h.above_iff hy1 hy2 ht htt' hab.1).1 hab
  obtain ⟨n, rfl⟩ := huniq t habx
  refine ⟨n, ?_⟩
  have h2 : |t' - n * C.period - t₁| < S := by
    have e : t' - n * C.period - t₁ = t' - (t₁ + n * C.period) := by ring
    rw [e]
    exact htt'
  have hc' : (C.curve (t' - n * C.period)).1 = y.1 := by
    rw [(C.curve_periodic.int_mul n).sub_eq]
    exact hab.1
  rcases (h.straight t₁ ht₁.1).1.cases h2 with h3 | ⟨μ, h3, h4, h5, h6⟩ | ⟨μ, h3, h4, h5, h6⟩
  · exact Or.inl ⟨by linarith, by rw [← hc', h3, ht₁.1]⟩
  · exact Or.inr (Or.inl ⟨μ, h3, h4, by linarith, by rw [← hc', h6, ht₁.1]⟩)
  · exact Or.inr (Or.inr ⟨μ, h3, h4, by linarith, by rw [← hc', h6, ht₁.1]⟩)

/-- The jump of the potential of a chart with one strand above its centre. -/
theorem jump_one (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) (hy2 : |y.2 - x.2| < r)
    {t₁ : ℝ} (ht₁ : C.Above x t₁)
    (huniq : ∀ t, C.Above x t → ∃ n : ℤ, t = t₁ + n * C.period) :
    ∀ᶠ y' in 𝓝 y, C.pot x y' = C.pot y y' * C.pot x y := by
  have hpx : ∀ y', C.pot x y' = C.pot1 t₁ y'.1 := C.pot_eq_pot1 ht₁ huniq
  obtain ⟨hstr, hrf, hrb⟩ := h.straight t₁ ht₁.1
  have hcol : C.colB t₁ = C.colF t₁ := by
    refine C.col_eq t₁ fun t' ht' => ?_
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := huniq t' ⟨ht'.trans ht₁.1, ht₁.2.trans hgt⟩
    rw [hn, C.curve_periodic.int_mul n] at hgt
    exact lt_irrefl _ hgt
  have hfne : ∀ μ : ℝ, 0 < μ → x.1 ≠ x.1 + μ • (C.fwd t₁).1 := by
    intro μ hμ e
    rcases smul_eq_zero.1 (left_eq_add.1 e) with h' | h'
    · exact hμ.ne' h'
    · exact C.fwd_ne t₁ h'
  have hbne : ∀ μ : ℝ, 0 < μ → x.1 ≠ x.1 + μ • (C.bwd t₁).1 := by
    intro μ hμ e
    rcases smul_eq_zero.1 (left_eq_add.1 e) with h' | h'
    · exact hμ.ne' h'
    · exact C.bwd_ne t₁ h'
  by_cases hyx : y.1 = x.1
  · -- on the vertical line through the centre
    have hab : C.Above y t₁ :=
      (h.above_iff hy1 hy2 ht₁.1 (by simpa using h.span_pos) (ht₁.1.trans hyx.symm)).2 ht₁
    have hu : ∀ t', C.Above y t' → ∃ n : ℤ, t' = t₁ + n * C.period := by
      intro t' hab'
      obtain ⟨n, h' | ⟨μ, h1, -, -, h4⟩ | ⟨μ, h1, -, -, h4⟩⟩ :=
        h.above_cases_one hy1 hy2 ht₁ huniq hab'
      · exact ⟨n, h'.1⟩
      · exact absurd (hyx.symm.trans h4) (hfne μ h1)
      · exact absurd (hyx.symm.trans h4) (hbne μ h1)
    refine Filter.Eventually.of_forall fun y' => ?_
    have e1 : C.pot1 t₁ y.1 = 1 := by
      rw [hyx, ← ht₁.1]
      unfold pot1
      rw [if_neg (C.not_right_self t₁)]
    rw [hpx, hpx, C.pot_eq_pot1 hab hu, e1, mul_one]
  by_cases hab : ∃ t', C.Above y t'
  · obtain ⟨t', hab'⟩ := hab
    obtain ⟨n, h' | ⟨μ, h1, h2, h3, h4⟩ | ⟨μ, h1, h2, h3, h4⟩⟩ :=
      h.above_cases_one hy1 hy2 ht₁ huniq hab'
    · exact absurd h'.2 hyx
    · -- below the straight piece after `t₁`
      have hab₀ : C.Above y (t₁ + μ) := by
        rw [h3, C.above_add_int_mul] at hab'
        exact hab'
      have hu : ∀ t'', C.Above y t'' → ∃ m : ℤ, t'' = t₁ + μ + m * C.period := by
        intro t'' hab''
        obtain ⟨m, h' | ⟨μ', h1', -, h3', h4'⟩ | ⟨μ', h1', -, h3', h4'⟩⟩ :=
          h.above_cases_one hy1 hy2 ht₁ huniq hab''
        · exact absurd h'.2 hyx
        · have e : (μ' - μ) • (C.fwd t₁).1 = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact add_left_cancel (h4'.symm.trans h4)
          have e2 : μ' = μ := by
            rcases smul_eq_zero.1 e with h' | h'
            · linarith
            · exact absurd h' (C.fwd_ne t₁)
          exact ⟨m, by rw [h3', e2]⟩
        · exfalso
          refine C.fwd_ne_smul_bwd t₁ (div_pos h1' h1) ?_
          have e : μ • (C.fwd t₁).1 = μ' • (C.bwd t₁).1 := add_left_cancel (h4.symm.trans h4')
          rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
      have e1 : ∀ y', C.pot y y' = if complexDet (C.fwd t₁).1 (y'.1 - (C.curve t₁).1) < 0
          then colourRefl (C.colF t₁) else 1 := fun y' => by
        rw [C.pot_eq_pot1 hab₀ hu, hstr.pot1_add h1 h2]
      have e2 := C.eventually_pot1_fwd t₁ h1
      rw [ht₁.1, ← h4] at e2
      have e4 : C.pot1 t₁ y.1 = 1 := by
        rw [e2.self_of_nhds, if_neg]
        rw [h4, add_sub_cancel_left, complexDet_smul_right, complexDet_self, mul_zero]
        exact lt_irrefl _
      filter_upwards [(continuous_fst.tendsto y).eventually e2] with y' hy'
      rw [hpx, hpx, e1, e4, mul_one, ht₁.1]
      exact hy'
    · -- below the straight piece before `t₁`
      have hab₀ : C.Above y (t₁ - μ) := by
        rw [h3, C.above_add_int_mul] at hab'
        exact hab'
      have hu : ∀ t'', C.Above y t'' → ∃ m : ℤ, t'' = t₁ - μ + m * C.period := by
        intro t'' hab''
        obtain ⟨m, h' | ⟨μ', h1', -, h3', h4'⟩ | ⟨μ', h1', -, h3', h4'⟩⟩ :=
          h.above_cases_one hy1 hy2 ht₁ huniq hab''
        · exact absurd h'.2 hyx
        · exfalso
          refine C.fwd_ne_smul_bwd t₁ (div_pos h1 h1') ?_
          have e : μ' • (C.fwd t₁).1 = μ • (C.bwd t₁).1 := add_left_cancel (h4'.symm.trans h4)
          rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ h1'.ne', one_smul]
        · have e : (μ' - μ) • (C.bwd t₁).1 = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact add_left_cancel (h4'.symm.trans h4)
          have e2 : μ' = μ := by
            rcases smul_eq_zero.1 e with h' | h'
            · linarith
            · exact absurd h' (C.bwd_ne t₁)
          exact ⟨m, by rw [h3', e2]⟩
      have e1 : ∀ y', C.pot y y' = if complexDet (-(C.bwd t₁).1) (y'.1 - (C.curve t₁).1) < 0
          then colourRefl (C.colF t₁) else 1 := fun y' => by
        rw [C.pot_eq_pot1 hab₀ hu, hstr.pot1_sub h1 h2, hcol]
      have e2 := C.eventually_pot1_bwd t₁ h1
      rw [ht₁.1, ← h4] at e2
      have e4 : C.pot1 t₁ y.1 = 1 := by
        rw [e2.self_of_nhds, if_neg]
        rw [h4, add_sub_cancel_left, complexDet_smul_right, complexDet_neg_left, complexDet_self, neg_zero,
          mul_zero]
        exact lt_irrefl _
      filter_upwards [(continuous_fst.tendsto y).eventually e2] with y' hy'
      rw [hpx, hpx, e1, e4, mul_one, ht₁.1]
      exact hy'
  · -- no strand above `y`
    push Not at hab
    have e1 : ∀ y', C.pot y y' = 1 := C.pot_eq_one hab
    have hf : ∀ μ : ℝ, 0 ≤ μ → y.1 ≠ (C.curve t₁).1 + μ • (C.fwd t₁).1 := by
      intro μ hμ e
      rw [ht₁.1] at e
      rcases hμ.eq_or_lt with h0 | hpos
      · rw [← h0, zero_smul, add_zero] at e
        exact hyx e
      · obtain ⟨h2, h3⟩ := h.fwd_mem hy1 ht₁.1 hpos e
        refine hab (t₁ + μ) ((h.above_iff hy1 hy2 ht₁.1 ?_ h3).2 ht₁)
        rw [add_sub_cancel_left, abs_of_pos hpos]
        exact h2
    have hb : ∀ μ : ℝ, 0 ≤ μ → y.1 ≠ (C.curve t₁).1 + μ • (C.bwd t₁).1 := by
      intro μ hμ e
      rw [ht₁.1] at e
      rcases hμ.eq_or_lt with h0 | hpos
      · rw [← h0, zero_smul, add_zero] at e
        exact hyx e
      · obtain ⟨h2, h3⟩ := h.bwd_mem hy1 ht₁.1 hpos e
        refine hab (t₁ - μ) ((h.above_iff hy1 hy2 ht₁.1 ?_ h3).2 ht₁)
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hpos]
        exact h2
    filter_upwards [(continuous_fst.tendsto y).eventually (C.eventually_pot1_eq t₁ hf hb)]
      with y' hy'
    rw [hpx, hpx, e1, one_mul]
    exact hy'

/-- The times above a point of the chart, when two strands pass above the centre. -/
theorem above_cases_two (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r)
    {t₁ t₂ : ℝ} (ht₁ : C.Above x t₁) (ht₂ : C.Above x t₂)
    (hlt : (C.curve t₂).2 < (C.curve t₁).2) {t' : ℝ} (hab : C.Above y t') :
    ∃ (n : ℤ) (σ : ℝ), |σ| < S ∧
      ((t' = t₁ + σ + n * C.period ∧ y.1 = x.1 + σ • (C.fwd t₁).1) ∨
        (t' = t₂ + σ + n * C.period ∧ y.1 = x.1 + σ • (C.fwd t₂).1)) := by
  obtain ⟨hs₂, hs₁, -, -, -, hall⟩ := C.crossing t₂ t₁ (ht₂.1.trans ht₁.1.symm) hlt
  obtain ⟨t, ht, htt'⟩ := h.exists_base hy1 hab.1
  have key : ∀ (t₀ : ℝ) (n : ℤ), (C.curve t₀).1 = x.1 → C.bwd t₀ = -C.fwd t₀ →
      t = t₀ + n * C.period → |t' - n * C.period - t₀| < S ∧
        t' = t₀ + (t' - n * C.period - t₀) + n * C.period ∧
        y.1 = x.1 + (t' - n * C.period - t₀) • (C.fwd t₀).1 := by
    intro t₀ n ht₀ hs e
    have h2 : |t' - n * C.period - t₀| < S := by
      have e' : t' - n * C.period - t₀ = t' - t := by rw [e]; ring
      rw [e']
      exact htt'
    refine ⟨h2, by ring, ?_⟩
    have h3 := (h.straight t₀ ht₀).1.fst_signed hs h2
    have e' : t₀ + (t' - n * C.period - t₀) = t' - n * C.period := by ring
    rw [e', (C.curve_periodic.int_mul n).sub_eq, hab.1, ht₀] at h3
    exact h3
  rcases hall t (ht.trans ht₂.1.symm) with ⟨n, hn⟩ | ⟨n, hn⟩
  · obtain ⟨h1, h2, h3⟩ := key t₂ n ht₂.1 hs₂ hn
    exact ⟨n, _, h1, Or.inr ⟨h2, h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := key t₁ n ht₁.1 hs₁ hn
    exact ⟨n, _, h1, Or.inl ⟨h2, h3⟩⟩

end IsChart

end ColouredCurve

end Knot

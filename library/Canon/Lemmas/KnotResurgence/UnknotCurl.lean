/-
A loop with a curl on the boundary of a triangulated exterior of the unknot.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.KnotResurgence.SimpleLoops
import Canon.Lemmas.KnotResurgence.UnknotExterior
import Canon.Lemmas.Knot.SphereTube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A meridian with a curl

On the torus of `TuraevViro.UnknotExterior.triangulation` a loop of eight steps winds once around
the knot and not along it, but it cannot be drawn without crossing itself.

## Main results

* `TuraevViro.UnknotExterior.not_isSimpleRealization_curl`: the loop has no simple curve.
* `TuraevViro.UnknotExterior.exists_realization_curl`: it is realised by a path with the winding
  numbers of a meridian.
-/

noncomputable section

open scoped Manifold
open Equiv

namespace TuraevViro.UnknotExterior

/-- A permutation of the vertices by its values. -/
@[reducible] def ord (v w : Fin 4 → Fin 4) (h : ∀ i, w (v i) = i) (h' : ∀ i, v (w i) = i) :
    Perm (Fin 4) :=
  ⟨v, w, h, h'⟩

/-- The loop with a curl. -/
@[reducible] def curl : triangulation.CuspLoop where
  n := 7
  step := ![((false, false), ord ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
    ((false, true), 1),
    ((false, false), ord ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
    ((false, true), ord ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)),
    ((true, true), ord ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
    ((true, false), ord ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)),
    ((true, true), ord ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)),
    ((false, true), ord ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide))]
  ideal_step := by decide
  tet_step_succ := by decide
  vertex_step_succ := by decide

open GluedTetrahedra CuspLoop in
/-- No simple curve runs as the loop: the curl forces a crossing. -/
theorem not_isSimpleRealization_curl {x : Exterior} (γ : Path x x) :
    ¬curl.IsSimpleRealization γ := fun h => by
  obtain ⟨C⟩ := h.nonempty_simpleCurve
  have e0 := C.entry_succ 7
  have e1 := C.entry_succ 0
  have e2 := C.entry_succ 1
  have e3 := C.entry_succ 2
  rw [show (7 + 1 : Fin (curl.n + 1)) = 0 from rfl, if_pos (by decide)] at e0
  rw [show (0 + 1 : Fin (curl.n + 1)) = 1 from rfl, if_neg (by decide)] at e1
  rw [show (1 + 1 : Fin (curl.n + 1)) = 2 from rfl, if_neg (by decide)] at e2
  rw [show (2 + 1 : Fin (curl.n + 1)) = 3 from rfl, if_pos (by decide)] at e3
  have h17 := C.exit_add_exit_lt (i := 1) (j := 7) rfl (by decide)
  have h13 := C.entry_add_entry_lt (i := 1) (j := 3) rfl (by decide)
  obtain ⟨hlt, -⟩ := C.entry_lt_iff (i := 0) (j := 2) (by decide) rfl
  have := hlt.1 (by linarith)
  linarith

/-- The unit ramp. -/
def ramp (u : ℝ) : ℝ := max 0 (min 1 u)

/-- The lift of the turns around the knot. -/
def turns (t : unitInterval) : ℝ :=
  let u := 8 * (t : ℝ)
  1 - (ramp u + ramp (u - 1) + ramp (u - 2)) / 2 + (ramp (u - 5) + ramp (u - 6)) / 2 -
    ramp (u - 7) / 2

/-- The signed height on the circle of the meridian disc. -/
def height (t : unitInterval) : ℝ :=
  let u := 8 * (t : ℝ)
  ramp (u - 3) + ramp (u - 4) - ramp (u - 6) - ramp (u - 7) - 1

/-- The angle along the knot. -/
def angle (t : unitInterval) : ℝ :=
  Real.arccos (1 - max (height t) 0) - Real.arccos (1 + min (height t) 0)

/-- The lifts are continuous. -/
theorem continuous_lifts : Continuous turns ∧ Continuous angle := by
  have hr : Continuous ramp := by unfold ramp; fun_prop
  have hh : Continuous height := by unfold height; fun_prop
  refine ⟨by unfold turns; fun_prop, ?_⟩
  unfold angle
  exact (Real.continuous_arccos.comp (by fun_prop)).sub (Real.continuous_arccos.comp (by fun_prop))

/-- A point of the boundary torus of the tube in the coordinates of the triangulation. -/
theorem tube_eq_vecFour {a b c θ : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c = 1 ∨ c = -1)
    (hcos : Real.cos θ = 2 * b - 1) (hsin : Real.sin θ = c * Real.sqrt (1 - (2 * b - 1) ^ 2)) :
    ((Knot.SphereTube.tube 0) 0 (θ, Complex.exp ((2 * Real.pi * a : ℝ) * Complex.I))).1 =
      vecFour (a, b, c) := by
  have hr : 1 - (((discPoint (a, b, c)).1 ^ 2 + (discPoint (a, b, c)).2 ^ 2) / 2) = 1 / 2 := by
    have h1 : (2 * b - 1) ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    rcases hc with rfl | rfl <;>
      simp [discPoint, axis, mul_pow, Real.sq_sqrt (show 0 ≤ 1 - (2 * b - 1) ^ 2 by linarith)] <;>
      ring
  simp only [vecFour, hr]
  generalize 2 * Real.pi * a = φ
  simp [Knot.SphereTube.tube, Knot.SphereTube.coe_tubeMap, Knot.SphereTube.tubeFun]
  ext i
  fin_cases i <;>
    simp [Knot.SphereTube.rho, Knot.SphereTube.twist, Complex.norm_exp_ofReal_mul_I,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_add_one_eq_two, div_eq_inv_mul,
      discPoint, axis, hcos, hsin] <;>
    rcases hc with rfl | rfl <;> norm_num

/-- The ramp counts the steps that are over. -/
theorem ramp_step (i n : ℕ) (s : unitInterval) :
    ramp (i + s - n) = if n < i then 1 else if i < n then 0 else (s : ℝ) := by
  obtain ⟨s0, s1⟩ := s.2
  unfold ramp
  split_ifs with h h'
  · have : (n : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [min_eq_left (by linarith)]
    norm_num
  · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h'
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · obtain rfl : n = i := by omega
    rw [add_sub_cancel_left, min_eq_right s1, max_eq_right s0]

/-- The lifts give the point with the coordinates `(turns, 1 - |height| / 2, ±1)`. -/
theorem torus_eq {t : unitInterval} {q : ℝ × ℝ × ℝ} (k : ℤ) (ha : q.1 = turns t + k)
    (hb : q.2.1 = 1 - |height t| / 2) (hh : |height t| ≤ 1)
    (hc : 0 ≤ height t ∧ q.2.2 = 1 ∨ height t ≤ 0 ∧ q.2.2 = -1) :
    ((Knot.SphereTube.tube 0) 0 (angle t,
      Complex.exp ((2 * Real.pi * turns t : ℝ) * Complex.I))).1 = vecFour q := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  simp only at ha hb hc
  have hb' : b ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [abs_nonneg (height t)]
  have hv : vecFour (a, b, c) = vecFour (turns t, b, c) := by
    have e : 2 * Real.pi * a = 2 * Real.pi * turns t + k * (2 * Real.pi) := by rw [ha]; ring
    simp only [vecFour, discPoint, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [hv]
  rcases hc with ⟨h, hc⟩ | ⟨h, hc⟩
  · rw [abs_of_nonneg h] at hb
    have hang : angle t = Real.arccos (1 - height t) := by simp [angle, h]
    have e : 2 * b - 1 = 1 - height t := by rw [hb]; ring
    refine tube_eq_vecFour hb' (.inl hc) ?_ ?_ <;> rw [hang, e]
    · exact Real.cos_arccos (by linarith) (by linarith)
    · rw [Real.sin_arccos, hc, one_mul]
  · rw [abs_of_nonpos h] at hb
    have hang : angle t = -Real.arccos (1 + height t) := by simp [angle, h]
    have e : 2 * b - 1 = 1 + height t := by rw [hb]; ring
    refine tube_eq_vecFour hb' (.inr hc) ?_ ?_ <;> rw [hang, e]
    · rw [Real.cos_neg]
      exact Real.cos_arccos (by linarith) (by linarith)
    · rw [Real.sin_neg, Real.sin_arccos, hc, neg_one_mul]

open GluedTetrahedra CuspLoop in
/-- The middle curve of the loop is a closed path on the boundary torus that winds once around the
knot and not along it. -/
theorem exists_realization_curl :
    ∃ (x : Exterior) (γ : Path x x), curl.IsRealization γ ∧ ∃ a b : C(unitInterval, ℝ),
      a 1 - a 0 = ((0 : ℤ) : ℝ) * (2 * Real.pi) ∧ b 1 - b 0 = ((-1 : ℤ) : ℝ) * (2 * Real.pi) ∧
        ∀ t, (γ.map continuous_subtype_val) t =
          (Knot.SphereTube.tube 0) 0 (a t, Complex.exp (b t * Complex.I)) := by
  obtain ⟨x, γ, hγ⟩ := curl.exists_isRealization
  obtain ⟨hc, hc'⟩ := continuous_lifts
  refine ⟨x, γ, hγ, ⟨angle, hc'⟩, ⟨fun t => 2 * Real.pi * turns t, by fun_prop⟩, ?_, ?_,
    fun t => ?_⟩
  · norm_num [angle, height, ramp]
  · norm_num [turns, ramp]
  obtain ⟨i, s, e⟩ : ∃ (i : Fin 8) (s : unitInterval), (t : ℝ) = ((i : ℕ) + (s : ℝ)) / 8 := by
    rcases t.2.2.lt_or_eq with hlt | heq
    · obtain ⟨i, s, -, hs⟩ := exists_time curl hlt
      exact ⟨i, s, by rw [← hs]; simp [time]; norm_num⟩
    · exact ⟨7, 1, by rw [heq]; norm_num⟩
  have h := hγ i s
  rw [show ((i : ℕ) + (s : ℝ)) / ((7 : ℕ) + 1 : ℝ) = (t : ℝ) by rw [e]; norm_num,
    Path.extend_apply γ t.2] at h
  refine (congrArg Subtype.val h).trans (Subtype.ext ?_)
  obtain ⟨s0, s1⟩ := s.2
  symm
  show ((Knot.SphereTube.tube 0) 0 (angle t,
    Complex.exp ((2 * Real.pi * turns t : ℝ) * Complex.I))).1 = vecFour (coord _)
  have hr : ∀ n : ℕ, ramp (8 * (t : ℝ) - n) =
      if n < (i : ℕ) then 1 else if (i : ℕ) < n then 0 else (s : ℝ) := fun n => by
    rw [show 8 * (t : ℝ) = (i : ℕ) + (s : ℝ) by rw [e]; ring]
    exact ramp_step _ _ s
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have r3 := hr 3
  have r4 := hr 4
  have r5 := hr 5
  have r6 := hr 6
  have r7 := hr 7
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7
  rw [sub_zero] at r0
  have hv : turns t = 1 - (ramp (8 * (t : ℝ)) + ramp (8 * (t : ℝ) - 1) + ramp (8 * (t : ℝ) -
      2)) / 2 +
      (ramp (8 * (t : ℝ) - 5) + ramp (8 * (t : ℝ) - 6)) / 2 - ramp (8 * (t : ℝ) - 7) / 2 := rfl
  have hh : height t = ramp (8 * (t : ℝ) - 3) + ramp (8 * (t : ℝ) - 4) - ramp (8 * (t : ℝ) - 6) -
      ramp (8 * (t : ℝ) - 7) - 1 := rfl
  rw [r0, r1, r2, r5, r6, r7] at hv
  rw [r3, r4, r6, r7] at hh
  have key : ∀ (k : ℤ) (q : ℝ × ℝ × ℝ), coord ⟨(curl.step i).1, segmentPoint (curl.step i).2 s,
      segmentPoint_mem _ s _⟩ = q → q.1 = turns t + k → q.2.1 = 1 - |height t| / 2 →
      |height t| ≤ 1 → (0 ≤ height t ∧ q.2.2 = 1 ∨ height t ≤ 0 ∧ q.2.2 = -1) →
      ((Knot.SphereTube.tube 0) 0 (angle t,
        Complex.exp ((2 * Real.pi * turns t : ℝ) * Complex.I))).1 = vecFour q ∧
        coord ⟨(curl.step i).1, segmentPoint (curl.step i).2 s, segmentPoint_mem _ s _⟩ = q :=
    fun k q hq h₁ h₂ h₃ h₄ => ⟨torus_eq k h₁ h₂ h₃ h₄, hq⟩
  suffices ∃ q, ((Knot.SphereTube.tube 0) 0 (angle t,
      Complex.exp ((2 * Real.pi * turns t : ℝ) * Complex.I))).1 = vecFour q ∧
      coord ⟨(curl.step i).1, segmentPoint (curl.step i).2 s, segmentPoint_mem _ s _⟩ = q by
    obtain ⟨q, h1, rfl⟩ := this
    exact h1
  obtain ⟨a0, a1⟩ : |(s : ℝ)| = s ∧ |(s : ℝ) - 1| = 1 - s :=
    ⟨abs_of_nonneg s0, by rw [abs_of_nonpos (by linarith)]; ring⟩
  fin_cases i <;> simp at hv hh <;> norm_num at hv hh
  · refine ⟨_, key 0 (1 - (s : ℝ) / 2, 1 / 2, -1) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [coord, segmentPoint, hv, hh, Prod.ext_iff, abs_le, a0, a1,
          abs_of_nonneg (sub_nonneg.2 s1), s0, s1,
        show Equiv.symm (1 : Perm (Fin 4)) = 1 from rfl] <;>
      (try constructor) <;> (try constructor) <;> (try ring_nf) <;> (try simp [abs_of_nonneg
          (sub_nonneg.2 s1)]) <;> linarith
  · refine ⟨_, key 0 ((1 - (s : ℝ)) / 2, 1 / 2, -1) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [coord, segmentPoint, hv, hh, Prod.ext_iff, abs_le, a0, a1,
          abs_of_nonneg (sub_nonneg.2 s1), s0, s1,
        show Equiv.symm (1 : Perm (Fin 4)) = 1 from rfl] <;>
      (try constructor) <;> (try constructor) <;> (try ring_nf) <;> (try simp [abs_of_nonneg
          (sub_nonneg.2 s1)]) <;> linarith
  · refine ⟨_, key 1 (1 - (s : ℝ) / 2, 1 / 2, -1) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [coord, segmentPoint, hv, hh, Prod.ext_iff, abs_le, a0, a1,
          abs_of_nonneg (sub_nonneg.2 s1), s0, s1,
        show Equiv.symm (1 : Perm (Fin 4)) = 1 from rfl] <;>
      (try constructor) <;> (try constructor) <;> (try ring_nf) <;> (try simp [abs_of_nonneg
          (sub_nonneg.2 s1)]) <;> linarith
  · refine ⟨_, key 1 (1 / 2, (1 + (s : ℝ)) / 2, -1) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [coord, segmentPoint, hv, hh, Prod.ext_iff, abs_le, a0, a1,
          abs_of_nonneg (sub_nonneg.2 s1), s0, s1,
        show Equiv.symm (1 : Perm (Fin 4)) = 1 from rfl] <;>
      (try constructor) <;> (try constructor) <;> (try ring_nf) <;> (try simp [abs_of_nonneg
          (sub_nonneg.2 s1)]) <;> linarith
  · refine ⟨_, key 1 (1 / 2, 1 - (s : ℝ) / 2, 1) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [coord, segmentPoint, hv, hh, Prod.ext_iff, abs_le, a0, a1,
          abs_of_nonneg (sub_nonneg.2 s1), s0, s1,
        show Equiv.symm (1 : Perm (Fin 4)) = 1 from rfl] <;>
      (try constructor) <;> (try constructor) <;> (try ring_nf) <;> (try simp [abs_of_nonneg
          (sub_nonneg.2 s1)]) <;> linarith
  · refine ⟨_, key 1 ((1 + (s : ℝ)) / 2, 1 / 2, 1) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [coord, segmentPoint, hv, hh, Prod.ext_iff, abs_le, a0, a1,
          abs_of_nonneg (sub_nonneg.2 s1), s0, s1,
        show Equiv.symm (1 : Perm (Fin 4)) = 1 from rfl] <;>
      (try constructor) <;> (try constructor) <;> (try ring_nf) <;> (try simp [abs_of_nonneg
          (sub_nonneg.2 s1)]) <;> linarith
  · refine ⟨_, key 0 ((s : ℝ) / 2, (1 + (s : ℝ)) / 2, 1) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [coord, segmentPoint, hv, hh, Prod.ext_iff, abs_le, a0, a1,
          abs_of_nonneg (sub_nonneg.2 s1), s0, s1,
        show Equiv.symm (1 : Perm (Fin 4)) = 1 from rfl] <;>
      (try constructor) <;> (try constructor) <;> (try ring_nf) <;> (try simp [abs_of_nonneg
          (sub_nonneg.2 s1)]) <;> linarith
  · refine ⟨_, key 0 ((1 - (s : ℝ)) / 2, 1 - (s : ℝ) / 2, -1) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [coord, segmentPoint, hv, hh, Prod.ext_iff, abs_le, a0, a1,
          abs_of_nonneg (sub_nonneg.2 s1), s0, s1,
        show Equiv.symm (1 : Perm (Fin 4)) = 1 from rfl] <;>
      (try constructor) <;> (try constructor) <;> (try ring_nf) <;> (try simp [abs_of_nonneg
          (sub_nonneg.2 s1)]) <;> linarith

end TuraevViro.UnknotExterior

end

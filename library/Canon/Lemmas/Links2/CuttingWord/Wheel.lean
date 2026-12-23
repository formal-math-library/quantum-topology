import Canon.Lemmas.Links2.CuttingWord.PlaneBasis
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A circle and the spokes of a wheel

The unit circle of the plane, run through counterclockwise, and the `n` spokes of a wheel about the
origin, segments of length `2` in `n` equally spaced directions.

## Main definitions and statements

* `Published2.CuttingWord.circle`, `Published2.CuttingWord.spoke`: the circle and the spokes.
* `Published2.CuttingWord.circle_mem_iff`: the points of the circle on the wheel.
-/

open Module Real Set
open scoped Manifold

namespace Published2.CuttingWord

noncomputable section

/-- The unit circle of the plane, run through once counterclockwise in the time `1`. -/
def circle (s : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[cos (2 * π * s), sin (2 * π * s)]

/-- The spoke number `k` of a wheel with `n` spokes of length `2`, run through outwards. -/
def spoke (n : ℕ) (k : Fin n) (p : ℝ) : EuclideanSpace ℝ (Fin 2) := (2 * p) • circle (k / n)

/-- The vertical segment that touches the circle in its middle point `(1, 0)`, run through upwards.
-/
def tangent (p : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[1, 2 * p - 1]

/-- The circle is closed. -/
theorem periodic_circle : Function.Periodic circle 1 := fun s => by
  simp [circle, mul_add]

/-- A curve of the plane with differentiable coordinates has the derivatives as its velocity. -/
theorem mfderiv_curve {x y : ℝ → ℝ} {x' y' s : ℝ} (hx : HasDerivAt x x' s)
    (hy : HasDerivAt y y' s) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => (!₂[x u, y u] : EuclideanSpace ℝ (Fin 2))) s (1 : ℝ) =
      (!₂[x', y'] : EuclideanSpace ℝ (Fin 2)) := by
  have h : HasDerivAt (fun u => (!₂[x u, y u] : EuclideanSpace ℝ (Fin 2))) !₂[x', y'] s := by
    have hp : HasDerivAt (fun u => (![x u, y u] : Fin 2 → ℝ)) ![x', y'] s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hx
      · exact hy
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      s hp
  rw [mfderiv_eq_fderiv]
  exact h.deriv

/-- The velocity of the circle. -/
theorem mfderiv_circle (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) circle s (1 : ℝ) =
      (!₂[-sin (2 * π * s) * (2 * π), cos (2 * π * s) * (2 * π)] : EuclideanSpace ℝ (Fin 2)) := by
  have h : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  exact mfderiv_curve h.cos h.sin

/-- The velocity of a spoke. -/
theorem mfderiv_spoke (n : ℕ) (k : Fin n) (p : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (spoke n k) p (1 : ℝ) =
      (!₂[2 * cos (2 * π * (k / n)), 2 * sin (2 * π * (k / n))] : EuclideanSpace ℝ (Fin 2)) := by
  have h : HasDerivAt (fun u : ℝ => 2 * u) 2 p := by
    simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
  have e : spoke n k = fun u => (!₂[2 * u * cos (2 * π * (k / n)), 2 * u * sin (2 * π * (k / n))] :
      EuclideanSpace ℝ (Fin 2)) := by
    funext u
    ext i
    fin_cases i <;> simp [spoke, circle]
  rw [e]
  exact mfderiv_curve (h.mul_const _) (h.mul_const _)

/-- In the middle of a spoke the velocity of the circle and the inward direction of the spoke form a
positive basis of the plane. -/
theorem exists_basis_wheel {n : ℕ} (k : Fin n) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b.orientation = (Manifold.Orientation.euclidean 2).toFun (circle (k / n)) ∧
      List.ofFn b = [mfderiv 𝓘(ℝ, ℝ) (𝓡 2) circle (k / n) (1 : ℝ),
        (-1 : ℤˣ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (spoke n k) (1 / 2) (1 : ℝ)] := by
  have key : ∀ (x : ℝ) (v w : EuclideanSpace ℝ (Fin 2)), v = !₂[-sin x * (2 * π), cos x * (2 * π)] →
      w = !₂[2 * cos x, 2 * sin x] →
      0 < v 0 * ((-1 : ℤˣ) • w) 1 - v 1 * ((-1 : ℤˣ) • w) 0 := by
    rintro x _ _ rfl rfl
    have h : 0 < 2 * (2 * π) * (sin x ^ 2 + cos x ^ 2) := by rw [sin_sq_add_cos_sq]; positivity
    simp only [Units.neg_smul, one_smul, PiLp.neg_apply]
    change 0 < -sin x * (2 * π) * -(2 * sin x) - cos x * (2 * π) * -(2 * cos x)
    linarith
  exact (exists_basis_iff _ _ _).2 (key _ _ _ (mfderiv_circle _) (mfderiv_spoke n k _))

/-- The velocity of the touching segment. -/
theorem mfderiv_tangent (p : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) tangent p (1 : ℝ) = (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) := by
  have h : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 p := by
    simpa using ((hasDerivAt_id p).const_mul (2 : ℝ)).sub_const 1
  exact mfderiv_curve (hasDerivAt_const p 1) h

/-- A point of the plane other than the origin is in one way a positive multiple of a point of the
circle. -/
theorem eq_and_eq_of_smul_circle_eq {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (h : a • circle s = b • circle t) : a = b ∧ s = t := by
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  replace e0 : a * cos (2 * π * s) = b * cos (2 * π * t) := by simpa [circle] using e0
  replace e1 : a * sin (2 * π * s) = b * sin (2 * π * t) := by simpa [circle] using e1
  have hab : a = b := by
    have h1 := cos_sq_add_sin_sq (2 * π * s)
    have h2 := cos_sq_add_sin_sq (2 * π * t)
    have h3 : a ^ 2 = b ^ 2 := by
      linear_combination (a * cos (2 * π * s) + b * cos (2 * π * t)) * e0 +
        (a * sin (2 * π * s) + b * sin (2 * π * t)) * e1 - a ^ 2 * h1 + b ^ 2 * h2
    nlinarith
  subst hab
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hb.ne' e0) (mul_left_cancel₀ hb.ne' e1))
  have hm' : s - t = m := mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith)
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
    have h2 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h3 : (-1 : ℤ) < m := by exact_mod_cast h1
    have h4 : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hm0, Int.cast_zero] at hm'
  exact ⟨rfl, sub_eq_zero.1 hm'⟩

/-- The directions of the spokes are points of one turn of the circle. -/
theorem div_mem_Ico {n : ℕ} (k : Fin n) : (k / n : ℝ) ∈ Ico (0 : ℝ) 1 :=
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (k.1.zero_le.trans_lt k.2)
  ⟨by positivity, (div_lt_one hn).2 (Nat.cast_lt.2 k.2)⟩

/-- Different spokes meet in the hub only. -/
theorem spoke_injective {n : ℕ} {j k : Fin n} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : spoke n j p = spoke n k q) : j = k ∧ p = q := by
  obtain ⟨h1, h2⟩ := eq_and_eq_of_smul_circle_eq (by positivity) (by positivity) (div_mem_Ico j)
    (div_mem_Ico k) h
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 (k.1.zero_le.trans_lt k.2)).ne'
  exact ⟨Fin.ext (by exact_mod_cast (div_left_inj' hn).1 h2), by linarith⟩

/-- The points of the circle that lie on the wheel, its hub and the ends of its spokes included, are
the middle points of the spokes. -/
theorem circle_mem_iff (n : ℕ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    circle s ∈ closure (⋃ k, spoke n k '' Ioo 0 1) ↔ ∃ k : Fin n, s = k / n := by
  constructor
  · intro h
    have hc : ∀ k, Continuous (spoke n k) := fun k => by unfold spoke; fun_prop
    have hcl : IsClosed (⋃ k, spoke n k '' Icc 0 1) :=
      isClosed_iUnion_of_finite fun k => (isCompact_Icc.image (hc k)).isClosed
    obtain ⟨k, p, hp, e⟩ := mem_iUnion.1 (closure_minimal
      (iUnion_mono fun k => image_mono Ioo_subset_Icc_self) hcl h)
    exact ⟨k, (eq_and_eq_of_smul_circle_eq (b := 1) (mul_nonneg two_pos.le hp.1) one_pos
      (div_mem_Ico k) hs (by rw [one_smul]; exact e)).2.symm⟩
  · rintro ⟨k, rfl⟩
    refine subset_closure (mem_iUnion.2 ⟨k, 1 / 2, by norm_num, ?_⟩)
    simp [spoke]

end

end Published2.CuttingWord

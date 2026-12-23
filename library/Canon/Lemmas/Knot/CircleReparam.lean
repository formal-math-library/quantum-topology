/-
Orientation-preserving reparametrisations of the circle and their isotopy to the identity.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Reparametrisations of the circle by increasing lifts

A continuous, strictly increasing map `f : ℝ → ℝ` with `f (x + 2π) = f x + 2π` descends to a
homeomorphism `e^{ix} ↦ e^{i f x}` of the circle, and every orientation-preserving homeomorphism
of the circle arises so. The straight-line homotopy `(1 - t) x + t f x` consists of maps of the
same kind, so it gives a level-preserving homeomorphism of the cylinder `Circle × [0, 1]` that is
the identity at `t = 0` and the reparametrisation at `t = 1`.

## Main definitions

* `Knot.CircleReparam.circleMap h`: the self-map `z ↦ exp (h (arg z))` of the circle.
* `Knot.CircleReparam.isotopy f hc hm hp`: the homeomorphism of `m` cylinders
  `Fin m × Circle × [0, 1]` that reparametrises the circle of the `i`-th cylinder at height `t`
  by the lift `(1 - t) x + t f i x`.

## Main results

* `Knot.CircleReparam.circleMap_exp`: `circleMap h (exp x) = exp (h x)` for a lift `h`.
* `Knot.CircleReparam.circleMap_bijective`: the map of a continuous strictly increasing lift is
  bijective.
* `Knot.CircleReparam.continuous_circleMap`: joint continuity in a parameter.
-/

open Set Topology

namespace Knot.CircleReparam

/-- The self-map `z ↦ exp (h (arg z))` of the circle attached to a map `h : ℝ → ℝ`. -/
noncomputable def circleMap (h : ℝ → ℝ) (z : Circle) : Circle :=
  Circle.exp (h (Complex.arg (z : ℂ)))

/-- A map `h` with `h (x + 2π) = h x + 2π` shifts by every integer multiple of `2π`. -/
theorem apply_add_int_mul {h : ℝ → ℝ} (hp : ∀ x, h (x + 2 * Real.pi) = h x + 2 * Real.pi)
    (x : ℝ) (m : ℤ) : h (x + m * (2 * Real.pi)) = h x + m * (2 * Real.pi) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e : x + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = x + (n : ℤ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast
      ring
    rw [e, hp, ih]
    push_cast
    ring
  | pred n ih =>
    have e : x + (-(n : ℤ) : ℤ) * (2 * Real.pi) =
        x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast
      ring
    have h1 := hp (x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi))
    rw [← e, ih] at h1
    have h2 : h (x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi)) =
        h x + (-(n : ℤ) : ℤ) * (2 * Real.pi) - 2 * Real.pi := by
      rw [h1]
      ring
    rw [h2]
    push_cast
    ring

/-- The value of `circleMap h` at `z` may be computed from any angle of `z`. -/
theorem circleMap_of_exp_eq {h : ℝ → ℝ} (hp : ∀ x, h (x + 2 * Real.pi) = h x + 2 * Real.pi)
    {z : Circle} {y : ℝ} (hy : Circle.exp y = z) : circleMap h z = Circle.exp (h y) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((Circle.exp_arg z).trans hy.symm)
  rw [circleMap, hm, apply_add_int_mul hp, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- `circleMap h (exp x) = exp (h x)`. -/
theorem circleMap_exp {h : ℝ → ℝ} (hp : ∀ x, h (x + 2 * Real.pi) = h x + 2 * Real.pi) (x : ℝ) :
    circleMap h (Circle.exp x) = Circle.exp (h x) :=
  circleMap_of_exp_eq hp rfl

/-- The identity lift gives the identity of the circle. -/
theorem circleMap_id (z : Circle) : circleMap (fun x => x) z = z :=
  Circle.exp_arg z

/-- A strictly increasing lift gives an injective map of the circle. -/
theorem circleMap_injective {h : ℝ → ℝ} (hm : StrictMono h)
    (hp : ∀ x, h (x + 2 * Real.pi) = h x + 2 * Real.pi) : Function.Injective (circleMap h) := by
  intro z w hzw
  obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 hzw
  rw [← apply_add_int_mul hp] at hm'
  have h1 : Complex.arg (z : ℂ) = Complex.arg (w : ℂ) + m * (2 * Real.pi) := hm.injective hm'
  rw [← Circle.exp_arg z, ← Circle.exp_arg w, h1, Circle.exp_add, Circle.exp_int_mul_two_pi,
    mul_one]

/-- A continuous strictly increasing lift is onto the real line. -/
theorem lift_surjective {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMono h)
    (hp : ∀ x, h (x + 2 * Real.pi) = h x + 2 * Real.pi) : Function.Surjective h := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine hc.surjective (hm.monotone.tendsto_atTop_atTop fun b => ?_)
    (hm.monotone.tendsto_atBot_atBot fun b => ?_)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((b - h 0) / (2 * Real.pi))
    refine ⟨0 + (n : ℤ) * (2 * Real.pi), ?_⟩
    rw [apply_add_int_mul hp]
    have h1 : b - h 0 < n * (2 * Real.pi) := (div_lt_iff₀ hpi).1 hn
    push_cast
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt ((h 0 - b) / (2 * Real.pi))
    refine ⟨0 + (-(n : ℤ) : ℤ) * (2 * Real.pi), ?_⟩
    rw [apply_add_int_mul hp]
    have h1 : h 0 - b < n * (2 * Real.pi) := (div_lt_iff₀ hpi).1 hn
    push_cast
    linarith

/-- A continuous strictly increasing lift gives a bijective map of the circle. -/
theorem circleMap_bijective {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMono h)
    (hp : ∀ x, h (x + 2 * Real.pi) = h x + 2 * Real.pi) : Function.Bijective (circleMap h) := by
  refine ⟨circleMap_injective hm hp, fun w => ?_⟩
  obtain ⟨x, hx⟩ := lift_surjective hc hm hp (Complex.arg (w : ℂ))
  exact ⟨Circle.exp x, by rw [circleMap_exp hp, hx, Circle.exp_arg]⟩

/-- `exp π = -1` on the circle. -/
theorem exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  simp

/-- Joint continuity: for a continuous family `H (x, t)` of lifts, `(z, t) ↦ circleMap (H (·, t)) z`
is continuous. Away from `z = -1` this is the continuity of the argument; near `z = -1` the value
is computed from the angle `arg (-z) + π`. -/
theorem continuous_circleMap {T : Type*} [TopologicalSpace T] {H : ℝ × T → ℝ} (hH : Continuous H)
    (hp : ∀ x t, H (x + 2 * Real.pi, t) = H (x, t) + 2 * Real.pi) :
    Continuous fun p : Circle × T => circleMap (fun x => H (x, p.2)) p.1 := by
  have hcoe : Continuous fun p : Circle × T => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases hz : (p₀.1 : ℂ) ∈ Complex.slitPlane
  · have h1 : ContinuousAt (fun p : Circle × T => Complex.arg (p.1 : ℂ)) p₀ :=
      ContinuousAt.comp (f := fun p : Circle × T => (p.1 : ℂ)) (Complex.continuousAt_arg hz)
        hcoe.continuousAt
    have h2 : ContinuousAt (fun p : Circle × T => H (Complex.arg (p.1 : ℂ), p.2)) p₀ :=
      hH.continuousAt.comp (h1.prodMk continuousAt_snd)
    exact Circle.exp.continuous.continuousAt.comp h2
  · have hz' : (-(p₀.1 : ℂ)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hz ⊢
      push Not at hz
      obtain ⟨hre, him⟩ := hz
      left
      have hne : (p₀.1 : ℂ).re ≠ 0 := fun h0 =>
        Circle.coe_ne_zero p₀.1 (Complex.ext h0 him)
      rw [Complex.neg_re]
      exact neg_pos.2 (lt_of_le_of_ne hre hne)
    have h1 : ContinuousAt (fun p : Circle × T => Complex.arg (-(p.1 : ℂ)) + Real.pi) p₀ :=
      (ContinuousAt.comp (f := fun p : Circle × T => -(p.1 : ℂ))
        (Complex.continuousAt_arg hz') hcoe.neg.continuousAt).add continuousAt_const
    have h2 : ContinuousAt
        (fun p : Circle × T => H (Complex.arg (-(p.1 : ℂ)) + Real.pi, p.2)) p₀ :=
      hH.continuousAt.comp (h1.prodMk continuousAt_snd)
    have h3 : ContinuousAt (fun p : Circle × T =>
        Circle.exp (H (Complex.arg (-(p.1 : ℂ)) + Real.pi, p.2))) p₀ :=
      Circle.exp.continuous.continuousAt.comp h2
    refine h3.congr (Filter.Eventually.of_forall fun p => ?_)
    have hy : Circle.exp (Complex.arg (-(p.1 : ℂ)) + Real.pi) = p.1 := by
      rw [Circle.exp_add, exp_pi, ← Circle.coe_neg, Circle.exp_arg, mul_neg_one, neg_neg]
    exact (circleMap_of_exp_eq (h := fun x => H (x, p.2)) (fun x => hp x p.2) hy).symm

section Isotopy

variable {m : ℕ} (f : Fin m → ℝ → ℝ)

/-- The straight-line homotopy from the identity lift to the lift `f i`, at height `t`. -/
def lineLift (i : Fin m) (t : unitInterval) (x : ℝ) : ℝ :=
  (1 - (t : ℝ)) * x + t * f i x

/-- At the height `0`, the straight-line homotopy `lineLift f i` is the identity. -/
theorem lineLift_zero (i : Fin m) (x : ℝ) : lineLift f i 0 x = x := by
  simp [lineLift]

/-- At the height `1`, the straight-line homotopy `lineLift f i` is the lift `f i`. -/
theorem lineLift_one (i : Fin m) (x : ℝ) : lineLift f i 1 x = f i x := by
  simp [lineLift]

/-- If every `f i` commutes with the translation by `2π`, then so does `lineLift f i t`. -/
theorem lineLift_add_two_pi (hp : ∀ i x, f i (x + 2 * Real.pi) = f i x + 2 * Real.pi)
    (i : Fin m) (t : unitInterval) (x : ℝ) :
    lineLift f i t (x + 2 * Real.pi) = lineLift f i t x + 2 * Real.pi := by
  rw [lineLift, lineLift, hp]
  ring

/-- If every `f i` is strictly increasing, then so is `lineLift f i t`. -/
theorem strictMono_lineLift (hm : ∀ i, StrictMono (f i)) (i : Fin m) (t : unitInterval) :
    StrictMono (lineLift f i t) := by
  intro x y hxy
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have hf : f i x < f i y := hm i hxy
  rcases eq_or_lt_of_le h0 with h | h
  · rw [lineLift, lineLift, ← h]
    linarith
  · have h2 : (t : ℝ) * f i x < t * f i y := mul_lt_mul_of_pos_left hf h
    have h3 : (1 - (t : ℝ)) * x ≤ (1 - (t : ℝ)) * y :=
      mul_le_mul_of_nonneg_left hxy.le (by linarith)
    rw [lineLift, lineLift]
    linarith

/-- If every `f i` is continuous, then so is `lineLift f i t`. -/
theorem continuous_lineLift (hc : ∀ i, Continuous (f i)) (i : Fin m) (t : unitInterval) :
    Continuous (lineLift f i t) := by
  have := hc i
  unfold lineLift
  fun_prop

/-- The reparametrisation of the `m` cylinders by the straight-line homotopy of the lifts, as a
bijection. -/
noncomputable def isotopyEquiv (hc : ∀ i, Continuous (f i)) (hm : ∀ i, StrictMono (f i))
    (hp : ∀ i x, f i (x + 2 * Real.pi) = f i x + 2 * Real.pi) :
    Fin m × Circle × unitInterval ≃ Fin m × Circle × unitInterval :=
  Equiv.ofBijective (fun p => (p.1, circleMap (lineLift f p.1 p.2.2) p.2.1, p.2.2)) (by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · obtain ⟨i, z, t⟩ := p
      obtain ⟨j, w, s⟩ := q
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨rfl, hzw, rfl⟩ := hpq
      rw [circleMap_injective (strictMono_lineLift f hm i t) (lineLift_add_two_pi f hp i t) hzw]
    · obtain ⟨i, w, t⟩ := q
      obtain ⟨z, hz⟩ := (circleMap_bijective (continuous_lineLift f hc i t)
        (strictMono_lineLift f hm i t) (lineLift_add_two_pi f hp i t)).2 w
      exact ⟨(i, z, t), by simp only [hz]⟩)

/-- The homeomorphism of the `m` cylinders `Fin m × Circle × [0, 1]` that reparametrises the
circle of the `i`-th cylinder at height `t` by the lift `(1 - t) x + t f i x`: it keeps the
heights, is the identity at height `0`, and at height `1` it is `e^{ix} ↦ e^{i f i x}`. -/
noncomputable def isotopy (hc : ∀ i, Continuous (f i)) (hm : ∀ i, StrictMono (f i))
    (hp : ∀ i x, f i (x + 2 * Real.pi) = f i x + 2 * Real.pi) :
    Fin m × Circle × unitInterval ≃ₜ Fin m × Circle × unitInterval :=
  Continuous.homeoOfEquivCompactToT2 (f := isotopyEquiv f hc hm hp) (by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    have hH : Continuous fun q : ℝ × unitInterval => (1 - (q.2 : ℝ)) * q.1 + q.2 * f i q.1 := by
      have := hc i
      fun_prop
    have h1 := continuous_circleMap hH fun x t => lineLift_add_two_pi f hp i t x
    exact continuous_const.prodMk (h1.prodMk continuous_snd))

/-- The map `isotopy f hc hm hp` sends `(i, z, t)` to `(i, circleMap (lineLift f i t) z, t)`. -/
theorem isotopy_apply (hc : ∀ i, Continuous (f i)) (hm : ∀ i, StrictMono (f i))
    (hp : ∀ i x, f i (x + 2 * Real.pi) = f i x + 2 * Real.pi) (i : Fin m) (z : Circle)
    (t : unitInterval) :
    isotopy f hc hm hp (i, z, t) = (i, circleMap (lineLift f i t) z, t) :=
  rfl

/-- The map `isotopy f hc hm hp` fixes every point `(i, z, 0)` at the height `0`. -/
theorem isotopy_zero (hc : ∀ i, Continuous (f i)) (hm : ∀ i, StrictMono (f i))
    (hp : ∀ i x, f i (x + 2 * Real.pi) = f i x + 2 * Real.pi) (i : Fin m) (z : Circle) :
    isotopy f hc hm hp (i, z, 0) = (i, z, 0) := by
  rw [isotopy_apply]
  have h : lineLift f i 0 = fun x => x := funext (lineLift_zero f i)
  rw [h, circleMap_id]

/-- The map `isotopy f hc hm hp` sends the point `(i, z, 1)` at the height `1` to `(i, Circle.exp (f
i (Complex.arg z)), 1)`. -/
theorem isotopy_one (hc : ∀ i, Continuous (f i)) (hm : ∀ i, StrictMono (f i))
    (hp : ∀ i x, f i (x + 2 * Real.pi) = f i x + 2 * Real.pi) (i : Fin m) (z : Circle) :
    isotopy f hc hm hp (i, z, 1) = (i, Circle.exp (f i (Complex.arg (z : ℂ))), 1) := by
  rw [isotopy_apply]
  have h : lineLift f i 1 = f i := funext (lineLift_one f i)
  rw [h]
  rfl

end Isotopy

end Knot.CircleReparam

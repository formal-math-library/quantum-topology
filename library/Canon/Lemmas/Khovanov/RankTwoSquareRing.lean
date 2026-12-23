/-
The cube of resolutions of a rank two Frobenius system over any commutative ring is a complex.
-/
import Canon.Lemmas.Khovanov.RankTwoSquare
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots

/-!
# Squares in the cube of a rank two Frobenius system over a commutative ring

An identity between polynomials in `h` and `t` that holds at all `h = 2 a`, `t = l² - a²` with
`l ≠ 0` holds identically.  So the incidence matrix of the system `K[X]/(X² - h X - t)` squares
to zero for all elements `h`, `t` of every commutative ring `K`.

## Main results

* `KhovanovB.RankTwo.eq_zero_of_eval_eq_zero`: the polynomial identity.
* `KhovanovB.RankTwo.sum_incidence_mul_eq_zero`: the incidence matrix squares to zero.
-/

namespace KhovanovB

namespace RankTwo

open Finset CubeCommutes

/-- A polynomial in two variables that vanishes at all `(2 a, l² - a²)` with `l ≠ 0` is zero. -/
theorem eq_zero_of_eval_eq_zero (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ a l : ℤ, l ≠ 0 → MvPolynomial.eval ![2 * a, l ^ 2 - a ^ 2] P = 0) : P = 0 := by
  -- freezing one variable gives a polynomial in one variable
  have freeze : ∀ (f : Fin 2 → Polynomial ℤ) (x : ℤ),
      (MvPolynomial.aeval f P).eval x = MvPolynomial.eval (fun i => (f i).eval x) P := fun f x => by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      MvPolynomial.aeval_eq_eval]
  have hsnd : ∀ a t : ℤ, MvPolynomial.eval ![2 * a, t] P = 0 := fun a t => by
    let q : Polynomial ℤ := MvPolynomial.aeval ![Polynomial.C (2 * a), Polynomial.X] P
    have hq : ∀ x, q.eval x = MvPolynomial.eval ![2 * a, x] P := fun x => by
      rw [freeze]
      refine congrArg (fun g => MvPolynomial.eval g P) (funext fun i => ?_)
      fin_cases i <;> simp
    have h0 : q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot q (Set.Infinite.mono ?_
        (Set.infinite_range_of_injective (f := fun l : ℕ => ((l : ℤ) + 1) ^ 2 - a ^ 2) fun i j hij => ?_))
      · rintro _ ⟨l, rfl⟩
        exact (hq _).trans (h a _ (by omega))
      · simp only [sub_left_inj] at hij
        have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hij
        omega
    rw [← hq, h0, Polynomial.eval_zero]
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  let r : Polynomial ℤ := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] P
  have hr : ∀ u, r.eval u = MvPolynomial.eval ![u, x 1] P := fun u => by
    rw [freeze]
    refine congrArg (fun g => MvPolynomial.eval g P) (funext fun i => ?_)
    fin_cases i <;> simp
  have h0 : r = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot r (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun a : ℤ => 2 * a) fun i j hij => by simpa using hij))
    rintro _ ⟨a, rfl⟩
    exact (hr _).trans (hsnd a _)
  have hx : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> simp
  rw [← hx, ← hr, h0, Polynomial.eval_zero]

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- **The cube of a rank two Frobenius system is a complex** over every commutative ring: for all
`h` and `t` the incidence matrix of `X² = h X + t`, `Δ 1 = 1 ⊗ X + X ⊗ 1 - h 1 ⊗ 1`,
`Δ X = X ⊗ X + t 1 ⊗ 1` squares to zero. -/
theorem sum_incidence_mul_eq_zero {K : Type*} [CommRing K] (circleOf : ∀ s, X → Circ s)
    (p q : Fin n → X) (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (h t : K) (m Δ : Bool → Bool → Bool → K)
    (hm : ∀ u v w, m u v w = if u && v then (if w then h else t)
      else if w = (u || v) then 1 else 0)
    (hΔ : ∀ u v w, Δ u v w = if u then (if v && w then 1 else if !v && !w then t else 0)
      else if v != w then 1 else if !v && !w then -h else 0)
    (inc : (Σ s : Fin n → Bool, Circ s → Bool) → (Σ s : Fin n → Bool, Circ s → Bool) → K)
    (hinc : ∀ x y, inc x y = ∑ c : Fin n,
      if x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
          ∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) → circleOf x.1 z ≠ circleOf x.1 (q c) →
            y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) then
        (edgeSign x.1 c : K) *
          (if circleOf x.1 (p c) = circleOf x.1 (q c) then
            Δ (x.2 (circleOf x.1 (p c))) (y.2 (circleOf y.1 (p c))) (y.2 (circleOf y.1 (q c)))
          else
            m (x.2 (circleOf x.1 (p c))) (x.2 (circleOf x.1 (q c))) (y.2 (circleOf y.1 (p c))))
      else 0)
    (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, inc x y * inc y z = 0 := by
  classical
  let mP : Bool → Bool → Bool → MvPolynomial (Fin 2) ℤ := fun u v w =>
    if u && v then (if w then MvPolynomial.X 0 else MvPolynomial.X 1)
    else if w = (u || v) then 1 else 0
  let ΔP : Bool → Bool → Bool → MvPolynomial (Fin 2) ℤ := fun u v w =>
    if u then (if v && w then 1 else if !v && !w then MvPolynomial.X 1 else 0)
    else if v != w then 1 else if !v && !w then -MvPolynomial.X 0 else 0
  let incP : (Σ s : Fin n → Bool, Circ s → Bool) → (Σ s : Fin n → Bool, Circ s → Bool) →
      MvPolynomial (Fin 2) ℤ := fun x y => ∑ c : Fin n,
    if x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
        ∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) → circleOf x.1 z ≠ circleOf x.1 (q c) →
          y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) then
      (edgeSign x.1 c : MvPolynomial (Fin 2) ℤ) *
        (if circleOf x.1 (p c) = circleOf x.1 (q c) then
          ΔP (x.2 (circleOf x.1 (p c))) (y.2 (circleOf y.1 (p c))) (y.2 (circleOf y.1 (q c)))
        else
          mP (x.2 (circleOf x.1 (p c))) (x.2 (circleOf x.1 (q c))) (y.2 (circleOf y.1 (p c))))
    else 0
  have hz : ∑ y, incP x y * incP y z = 0 := by
    refine eq_zero_of_eval_eq_zero _ fun a l hl => ?_
    let ev := MvPolynomial.eval ![2 * a, l ^ 2 - a ^ 2]
    have key : ∀ x y, ev (incP x y) = cubeIncidence circleOf p q
        (fun u v w => ev (mP u v w)) (fun u v w => ev (ΔP u v w)) x y := fun x y => by
      simp only [incP, cubeIncidence, map_sum, apply_ite ev, map_zero, map_mul, map_intCast,
        Int.cast_id]
    rw [map_sum]
    show ∑ y, ev (incP x y * incP y z) = 0
    simp only [map_mul, key]
    refine sum_cubeIncidence_mul_eq_zero circleOf p q hsurj hMS (a := a) hl _ _ (fun u v w => ?_)
      (fun u v w => ?_) x z
    · simp only [mP, ev, apply_ite (MvPolynomial.eval _), MvPolynomial.eval_X, map_one, map_zero]
      rfl
    · simp only [ΔP, ev, apply_ite (MvPolynomial.eval _), MvPolynomial.eval_X, map_one, map_zero,
        map_neg]
      rfl
  let φ : MvPolynomial (Fin 2) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) ![h, t]
  have key : ∀ x y, φ (incP x y) = inc x y := fun x y => by
    rw [hinc]
    simp only [incP, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [apply_ite φ, map_zero, map_mul, map_intCast, hm, hΔ, mP, ΔP]
    simp [φ]
  have := congrArg φ hz
  simpa only [map_sum, map_mul, map_zero, key] using this

end RankTwo

end KhovanovB

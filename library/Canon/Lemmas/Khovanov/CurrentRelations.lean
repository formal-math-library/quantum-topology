/-
The relations of the exterior current algebra of sl2 at chain level and up to homotopy.
-/
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Operators that give an action of the exterior current algebra of `sl₂` up to homotopy

In a ring (of endomorphisms of a chain group) let `d₀` be the differential, `dMinus`, `leeZero`,
`leePlus` three odd elements and `e`, `f`, `h` three even ones with the relations of
`KhovanovB.CurrentRelations`.  These are the relations that hold on an annular Khovanov complex.
The odd element `vZero = [e, dMinus] = -[f, leePlus]` completes `leePlus`, `dMinus` to a triple
that transforms under `e`, `f`, `h` like the adjoint representation, all six operators are
cycles for `[d₀, -]`, and the brackets of two odd ones are boundaries: multiples of
`d₀ leeZero + leeZero d₀`.  So `e`, `f`, `h`, `leePlus`, `vZero`, `dMinus` satisfy the relations
of `sl₂ ⊗ ℂ[ω]/(ω²)` on the homology of `d₀`.
-/

namespace KhovanovB

/-- The relations among the operators `e`, `f`, `h` and the four parts `d₀`, `dMinus`, `leeZero`,
`leePlus` of the Khovanov differential and of Lee's deformation. -/
structure CurrentRelations {A : Type*} [Ring A] (e f h d₀ dMinus leeZero leePlus : A) : Prop where
  e_f : e * f - f * e = h
  h_e : h * e - e * h = e + e
  h_f : h * f - f * h = -(f + f)
  h_d₀ : Commute h d₀
  h_leeZero : Commute h leeZero
  h_dMinus : h * dMinus - dMinus * h = -(dMinus + dMinus)
  h_leePlus : h * leePlus - leePlus * h = leePlus + leePlus
  e_d₀ : Commute e d₀
  f_d₀ : Commute f d₀
  e_leeZero : Commute e leeZero
  f_leeZero : Commute f leeZero
  e_leePlus : Commute e leePlus
  f_dMinus : Commute f dMinus
  e_dMinus : e * dMinus - dMinus * e + (f * leePlus - leePlus * f) = 0
  d₀_d₀ : d₀ * d₀ = 0
  dMinus_dMinus : dMinus * dMinus = 0
  leePlus_leePlus : leePlus * leePlus = 0
  leeZero_leeZero : leeZero * leeZero = 0
  d₀_dMinus : d₀ * dMinus + dMinus * d₀ = 0
  d₀_leePlus : d₀ * leePlus + leePlus * d₀ = 0
  leeZero_dMinus : leeZero * dMinus + dMinus * leeZero = 0
  leeZero_leePlus : leeZero * leePlus + leePlus * leeZero = 0
  leePlus_dMinus : leePlus * dMinus + dMinus * leePlus + (d₀ * leeZero + leeZero * d₀) = 0

namespace CurrentRelations

variable {A : Type*} [Ring A] {e f h d₀ dMinus leeZero leePlus : A}

/-- The middle odd operator `[e, dMinus]`. -/
def vZero (e dMinus : A) : A := e * dMinus - dMinus * e

/-- The relations are carried along by a homomorphism of rings. -/
theorem map {B : Type*} [Ring B] (φ : A →+* B)
    (r : CurrentRelations e f h d₀ dMinus leeZero leePlus) :
    CurrentRelations (φ e) (φ f) (φ h) (φ d₀) (φ dMinus) (φ leeZero) (φ leePlus) where
  e_f := by rw [← map_mul, ← map_mul, ← map_sub, r.e_f]
  h_e := by rw [← map_mul, ← map_mul, ← map_sub, r.h_e, map_add]
  h_f := by rw [← map_mul, ← map_mul, ← map_sub, r.h_f, map_neg, map_add]
  h_d₀ := Commute.map r.h_d₀ φ
  h_leeZero := Commute.map r.h_leeZero φ
  h_dMinus := by rw [← map_mul, ← map_mul, ← map_sub, r.h_dMinus, map_neg, map_add]
  h_leePlus := by rw [← map_mul, ← map_mul, ← map_sub, r.h_leePlus, map_add]
  e_d₀ := Commute.map r.e_d₀ φ
  f_d₀ := Commute.map r.f_d₀ φ
  e_leeZero := Commute.map r.e_leeZero φ
  f_leeZero := Commute.map r.f_leeZero φ
  e_leePlus := Commute.map r.e_leePlus φ
  f_dMinus := Commute.map r.f_dMinus φ
  e_dMinus := by simp only [← map_mul, ← map_sub, ← map_add, r.e_dMinus, map_zero]
  d₀_d₀ := by rw [← map_mul, r.d₀_d₀, map_zero]
  dMinus_dMinus := by rw [← map_mul, r.dMinus_dMinus, map_zero]
  leePlus_leePlus := by rw [← map_mul, r.leePlus_leePlus, map_zero]
  leeZero_leeZero := by rw [← map_mul, r.leeZero_leeZero, map_zero]
  d₀_dMinus := by simp only [← map_mul, ← map_add, r.d₀_dMinus, map_zero]
  d₀_leePlus := by simp only [← map_mul, ← map_add, r.d₀_leePlus, map_zero]
  leeZero_dMinus := by simp only [← map_mul, ← map_add, r.leeZero_dMinus, map_zero]
  leeZero_leePlus := by simp only [← map_mul, ← map_add, r.leeZero_leePlus, map_zero]
  leePlus_dMinus := by simp only [← map_mul, ← map_add, r.leePlus_dMinus, map_zero]

variable (r : CurrentRelations e f h d₀ dMinus leeZero leePlus)
include r

/-- `vZero` is also `-[f, leePlus]`. -/
theorem vZero_eq : vZero e dMinus = leePlus * f - f * leePlus := by
  rw [vZero, eq_neg_of_add_eq_zero_left r.e_dMinus]
  abel

/-- `h` commutes with `vZero`. -/
theorem h_vZero : Commute h (vZero e dMinus) := by
  refine sub_eq_zero.1 ?_
  rw [show h * vZero e dMinus - vZero e dMinus * h =
      (h * e - e * h) * dMinus + e * (h * dMinus - dMinus * h) -
        (h * dMinus - dMinus * h) * e - dMinus * (h * e - e * h) by rw [vZero]; noncomm_ring,
    r.h_e, r.h_dMinus]
  noncomm_ring

/-- `[e, vZero] = -2 leePlus`. -/
theorem e_vZero : e * vZero e dMinus - vZero e dMinus * e = -(leePlus + leePlus) := by
  rw [r.vZero_eq, show e * (leePlus * f - f * leePlus) - (leePlus * f - f * leePlus) * e =
      (e * leePlus - leePlus * e) * f - f * (e * leePlus - leePlus * e) +
        leePlus * (e * f - f * e) - (e * f - f * e) * leePlus by noncomm_ring,
    sub_eq_zero.2 r.e_leePlus.eq, r.e_f, ← r.h_leePlus]
  noncomm_ring

/-- `[f, vZero] = 2 dMinus`. -/
theorem f_vZero : f * vZero e dMinus - vZero e dMinus * f = dMinus + dMinus := by
  rw [show f * vZero e dMinus - vZero e dMinus * f =
      e * (f * dMinus - dMinus * f) - (f * dMinus - dMinus * f) * e -
        (e * f - f * e) * dMinus + dMinus * (e * f - f * e) by rw [vZero]; noncomm_ring,
    sub_eq_zero.2 r.f_dMinus.eq, r.e_f, ← neg_neg (dMinus + dMinus), ← r.h_dMinus]
  noncomm_ring

/-- `vZero` anticommutes with `d₀`. -/
theorem d₀_vZero : d₀ * vZero e dMinus + vZero e dMinus * d₀ = 0 := by
  rw [show d₀ * vZero e dMinus + vZero e dMinus * d₀ =
      e * (d₀ * dMinus + dMinus * d₀) - (d₀ * dMinus + dMinus * d₀) * e -
        (e * d₀ - d₀ * e) * dMinus - dMinus * (e * d₀ - d₀ * e) by rw [vZero]; noncomm_ring,
    r.d₀_dMinus, sub_eq_zero.2 r.e_d₀.eq]
  noncomm_ring

/-- `vZero` anticommutes with `leePlus`. -/
theorem leePlus_vZero : leePlus * vZero e dMinus + vZero e dMinus * leePlus = 0 := by
  rw [show leePlus * vZero e dMinus + vZero e dMinus * leePlus =
      e * (leePlus * dMinus + dMinus * leePlus + (d₀ * leeZero + leeZero * d₀)) -
        (leePlus * dMinus + dMinus * leePlus + (d₀ * leeZero + leeZero * d₀)) * e -
        (e * leePlus - leePlus * e) * dMinus - dMinus * (e * leePlus - leePlus * e) -
        (e * d₀ - d₀ * e) * leeZero - d₀ * (e * leeZero - leeZero * e) -
        (e * leeZero - leeZero * e) * d₀ - leeZero * (e * d₀ - d₀ * e)
      by rw [vZero]; noncomm_ring,
    r.leePlus_dMinus, sub_eq_zero.2 r.e_leePlus.eq, sub_eq_zero.2 r.e_d₀.eq,
    sub_eq_zero.2 r.e_leeZero.eq]
  noncomm_ring

/-- `vZero` anticommutes with `dMinus`. -/
theorem dMinus_vZero : dMinus * vZero e dMinus + vZero e dMinus * dMinus = 0 := by
  rw [show dMinus * vZero e dMinus + vZero e dMinus * dMinus =
      e * (dMinus * dMinus) - dMinus * dMinus * e by rw [vZero]; noncomm_ring,
    r.dMinus_dMinus]
  noncomm_ring

/-- The square of `vZero` is the bracket of `leePlus` and `dMinus`, hence null-homotopic, where
two is not a zero divisor. -/
theorem vZero_vZero (htwo : ∀ a : A, a + a = 0 → a = 0) :
    vZero e dMinus * vZero e dMinus = leePlus * dMinus + dMinus * leePlus := by
  refine sub_eq_zero.1 (htwo _ ?_)
  have key : vZero e dMinus * vZero e dMinus + vZero e dMinus * vZero e dMinus =
      e * (dMinus * vZero e dMinus + vZero e dMinus * dMinus) -
        (dMinus * vZero e dMinus + vZero e dMinus * dMinus) * e -
        dMinus * (e * vZero e dMinus - vZero e dMinus * e) -
        (e * vZero e dMinus - vZero e dMinus * e) * dMinus := by
    rw [vZero]; noncomm_ring
  rw [r.dMinus_vZero, r.e_vZero] at key
  rw [show ∀ a b : A, a - b + (a - b) = a + a - (b + b) from fun a b => by abel, key]
  noncomm_ring

end CurrentRelations

end KhovanovB

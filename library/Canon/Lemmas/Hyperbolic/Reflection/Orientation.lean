/-
The orientation of three orthogonal planes and mirror images of families of planes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CuspedPattern

/-!
# Orientation and mirror images

Three pairwise orthogonal planes meet in a point of hyperbolic space. Their orientation is the
sign of the determinant `planeDet` of the coefficients of `N / t` and `z / t`, which never
vanishes, and the determinant with a timelike fourth row has the same sign. Complex conjugation
carries a family of planes to its mirror image: products and cusps are kept and orientations are
reversed.

## Main results

* `Hyperbolic.Wall.planeDet_mul_planeDetCo`: the sign of the two determinants.
* `Hyperbolic.RightAngledWalls.mirror`, `Hyperbolic.RightAngledWalls.IsCuspedPattern.mirror`.
-/

open Complex ComplexConjugate
open scoped OnePoint

noncomputable section

namespace Hyperbolic

namespace Wall

variable (u v w : Wall)

/-- The determinant of the coefficients `a` and `b` of three planes. -/
def planeDet : ℝ :=
  u.a * (v.b.re * w.b.im - v.b.im * w.b.re) - u.b.re * (v.a * w.b.im - v.b.im * w.a) +
    u.b.im * (v.a * w.b.re - v.b.re * w.a)

/-- The determinant of the coefficients `b` and `d` of three planes. -/
def planeDetCo : ℝ :=
  u.b.re * (v.b.im * w.d - v.d * w.b.im) - u.b.im * (v.b.re * w.d - v.d * w.b.re) +
    u.d * (v.b.re * w.b.im - v.b.im * w.b.re)

/-- Cyclic permutations keep the determinant. -/
theorem planeDet_rotate : planeDet v w u = planeDet u v w := by
  simp only [planeDet]; ring

/-- A transposition negates the determinant. -/
theorem planeDet_swap : planeDet v u w = -planeDet u v w := by
  simp only [planeDet]; ring

variable {u v w}

/-- Three pairwise orthogonal planes: the two determinants have opposite signs. -/
theorem planeDet_mul_planeDetCo (huv : u.inner v = 0) (hvw : v.inner w = 0)
    (hwu : w.inner u = 0) : planeDet u v w * planeDetCo u v w ≤ -1 := by
  set m₂ := u.a * (v.b.im * w.d - v.d * w.b.im) - u.b.im * (v.a * w.d - v.d * w.a) +
    u.d * (v.a * w.b.im - v.b.im * w.a)
  set m₃ := u.a * (v.b.re * w.d - v.d * w.b.re) - u.b.re * (v.a * w.d - v.d * w.a) +
    u.d * (v.a * w.b.re - v.b.re * w.a)
  have key : planeDet u v w * planeDetCo u v w = -(m₂ ^ 2 + m₃ ^ 2) / 4 -
      (u.inner u * v.inner v * w.inner w + 2 * (u.inner v * v.inner w * w.inner u) -
        u.inner u * v.inner w ^ 2 - v.inner v * w.inner u ^ 2 - w.inner w * u.inner v ^ 2) := by
    simp only [m₂, m₃, planeDet, planeDetCo, inner, mul_re, conj_re, conj_im]
    ring
  rw [key, huv, hvw, hwu, inner_self, inner_self, inner_self]
  nlinarith [sq_nonneg m₂, sq_nonneg m₃]

/-- The mirror image of a plane under complex conjugation. -/
def mirror (u : Wall) : Wall where
  a := u.a
  b := conj u.b
  d := u.d
  normal := by rw [normSq_conj]; exact u.normal

/-- Mirror images have the same products. -/
theorem inner_mirror : (mirror u).inner (mirror v) = u.inner v := by
  simp only [inner, mirror, mul_re, conj_re, conj_im]; ring

/-- Mirror images have the opposite orientation. -/
theorem planeDet_mirror : planeDet (mirror u) (mirror v) (mirror w) = -planeDet u v w := by
  simp only [planeDet, mirror, conj_re, conj_im]; ring

/-- The function of the mirror image at the mirror point. -/
theorem value_mirror (p : UpperHalfSpace) :
    (mirror u).value (UpperHalfSpace.mk (conj p.z) p.t p.t_pos) = u.value p := by
  simp only [value, mirror, coordN, coordW, coordD, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t,
    normSq_conj, conj_conj, mul_re, conj_re, conj_im, div_ofReal_re, div_ofReal_im]
  ring

/-- The ideal value and normal of the mirror image at the mirror point. -/
theorem idealValue_mirror (x : OnePoint ℂ) :
    (mirror u).idealValue (x.map conj) = u.idealValue x ∧
      (mirror u).idealNormal (x.map conj) = conj (u.idealNormal x) := by
  induction x using OnePoint.rec with
  | infty => exact ⟨rfl, rfl⟩
  | coe z =>
    refine ⟨?_, ?_⟩
    · simp only [OnePoint.map_some, idealValue_coe, boundaryValue, mirror, normSq_conj, conj_conj,
        mul_re, conj_re, conj_im]
      ring
    · simp [idealNormal, normalAt, mirror]

end Wall

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι)

/-- The mirror image of a family of planes. -/
def mirror : RightAngledWalls ι where
  wall i := (P.wall i).mirror
  inner_eq_zero_or_le i j h := by rw [Wall.inner_mirror]; exact P.inner_eq_zero_or_le i j h
  base := UpperHalfSpace.mk (conj P.base.z) P.base.t P.base.t_pos
  value_base_pos i := by rw [Wall.value_mirror]; exact P.value_base_pos i

variable {P}

/-- The mirror image of a cusped pattern is one. -/
theorem IsCuspedPattern.mirror (h : P.IsCuspedPattern) : P.mirror.IsCuspedPattern := fun y => by
  obtain ⟨x, rfl⟩ : ∃ x : OnePoint ℂ, x.map conj = y := ⟨y.map conj, by
    induction y using OnePoint.rec <;> simp⟩
  rcases h x with ⟨i, hi⟩ | hc
  · refine Or.inl ⟨i, ?_⟩
    show ((P.wall i).mirror).idealValue _ < 0
    rwa [((P.wall i).idealValue_mirror x).1]
  · refine Or.inr fun z hz => ?_
    obtain ⟨i, hi, hlt⟩ := hc (conj z) ((map_ne_zero (starRingEnd ℂ)).2 hz)
    refine ⟨i, ?_, ?_⟩
    · show ((P.wall i).mirror).idealValue _ = 0
      rwa [((P.wall i).idealValue_mirror x).1]
    · show (conj (((P.wall i).mirror).idealNormal _) * z).re < 0
      rw [((P.wall i).idealValue_mirror x).2]
      simpa [mul_re] using hlt

end RightAngledWalls

end Hyperbolic

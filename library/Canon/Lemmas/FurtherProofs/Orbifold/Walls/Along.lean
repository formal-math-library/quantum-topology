/-
Walls of a four-orbifold along the zeros of functions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.LiesIn

/-!
# Walls along the zeros of functions

A thin wall lies along the zeros of a function if it has a multiple of this function as its place.
Then it is apart from all walls which lie on one side, where the function has larger values.

## Main definition

* `FurtherProofs.Orbifold.Wall.IsAlong w f`: the wall `w` lies along the zeros of `f`.

## Main results

* `FurtherProofs.Orbifold.Wall.LiesIn.areApart_of_isAlong`,
  `FurtherProofs.Orbifold.Wall.IsAlong.areApart`
-/

open Set

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N N' : SliceDatum J} {r ε : ℝ} {w : Wall F N r}
  {w' : Wall F N' r} {A : Set M} {f g : M → ℝ}

/-- The wall `w` lies along the zeros of the function `f`. -/
structure Wall.IsAlong (w : Wall F N r) (f : M → ℝ) : Prop where
  place_eq (x : M) : w.place x = 4 * (r + 4) * f x
  abs_lt_one {x : M} : x ∈ w.core → |f x| < 1

/-- **Closed walls** which lie far from the zeros of `g` are apart from walls along them. -/
theorem Wall.LiesIn.areApart_of_isAlong (h : w.LiesIn A) (h' : w'.IsAlong g) (hr : 0 ≤ r)
    (hε : |ε| = 1) (hA : ∀ x ∈ A, ε * g x ≤ -1) : w.AreApart w' 1 ε :=
  h.areApart fun x hx => by
    have h1 := hA x hx
    refine ⟨fun hx' => ?_, ?_⟩
    · have h2 := (neg_le_abs (ε * g x)).trans_eq (abs_mul ε (g x))
      rw [hε, one_mul] at h2
      linarith [h'.abs_lt_one hx']
    · rw [h'.place_eq]
      nlinarith

/-- **Walls along the zeros of two functions** are apart if one of them is larger than the other. -/
theorem Wall.IsAlong.areApart (h : w.IsAlong f) (h' : w'.IsAlong g) (hr : 0 ≤ r)
    (hfg : ∀ x, g x + 2 ≤ f x) : w.AreApart w' 1 1 :=
  LiesIn.areApart_of_isAlong (A := {x | f x < 1}) ⟨fun _ hx => (abs_lt.1 (h.abs_lt_one hx)).2,
    fun {x} hx => by
      rw [h.place_eq] at hx
      show f x < 1
      nlinarith⟩ h' hr abs_one fun x (hx : f x < 1) => by linarith [hfg x]

end FurtherProofs.Orbifold

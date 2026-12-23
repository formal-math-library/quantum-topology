/-
The chords to the extra strand of a series given by its coefficients, degree by degree.
-/
import Canon.Lemmas.Jacobi.Forest.StarDefs

/-!
# The chords of a series to the extra strand, degree by degree

A noncommutative power series in the variables `A_1, …, A_m` is given by its coefficients, a
function `c` on the words `List (Fin m)`.  Its part of degree `a` is a polynomial, and
`Jacobi.Forest.topDeg a c` is the image of that polynomial under `Jacobi.Forest.top`: the sum,
over the words `u` of length `a`, of `c u` times the class of the diagram of the chords from the
strands of the letters of `u` to the extra strand `*`.

## Main definitions

* `Jacobi.Forest.topDeg a c`: the part of degree `a` of the chords of the series `c`.

## Main results

* `Jacobi.Forest.topDeg_add`, `Jacobi.Forest.topDeg_smul`: it is linear in the series.
* `Jacobi.Forest.topDeg_single`: the series with the single word `v`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace Forest

variable {k : Type*} [CommRing k] {m : ℕ}

/-- The part of degree `a` of the chords to the extra strand `*` of the noncommutative series
with the coefficients `c`: the sum, over the words `u` of `a` letters, of the coefficient `c u`
times the class of the diagram of the chords from the strands of the letters of `u` to `*`, met
along `*` in the order of the letters. -/
def topDeg (a : ℕ) (c : List (Fin m) → k) : TangleSpace k (starKinds m) :=
  ∑ u : Fin a → Fin m, c (List.ofFn u) • of k (starKinds m) (topDiagram (List.ofFn u))

/-- The chords of a sum of two series. -/
theorem topDeg_add (a : ℕ) (c c' : List (Fin m) → k) :
    topDeg a (c + c') = topDeg a c + topDeg a c' := by
  simp only [topDeg, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The chords of a multiple of a series. -/
theorem topDeg_smul (a : ℕ) (r : k) (c : List (Fin m) → k) :
    topDeg a (r • c) = r • topDeg a c := by
  simp only [topDeg, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The chords of the series with the single word `v`: the class of the diagram of the chords
of `v`, in the degree of `v`. -/
theorem topDeg_single [DecidableEq (Fin m)] (a : ℕ) (v : List (Fin m)) :
    topDeg (k := k) a (fun w => if w = v then 1 else 0) =
      if v.length = a then of k (starKinds m) (topDiagram v) else 0 := by
  unfold topDeg
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (fun i => v.get i)]
    · rw [List.ofFn_get]
      simp only [if_true, one_smul]
    · intro u _ hu
      have : ¬ List.ofFn u = v := fun huv =>
        hu (List.ofFn_injective (huv.trans (List.ofFn_get v).symm))
      simp only [if_neg this, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun u _ => ?_
    have : ¬ List.ofFn u = v := fun huv => h (by rw [← huv, List.length_ofFn])
    simp only [if_neg this, zero_smul]

end Forest

end Jacobi

end

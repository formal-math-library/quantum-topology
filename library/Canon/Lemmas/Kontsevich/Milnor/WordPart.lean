/-
The homogeneous parts of a series of words, as noncommutative polynomials.
-/
import Canon.Lemmas.Kontsevich.Milnor.KontsevichLimit
import Canon.Lemmas.Kontsevich.Milnor.SeriesCoeff

/-!
# The homogeneous parts of a series of words

A noncommutative power series in the variables `A_1, …, A_m` is given by its coefficients, a
function on the words `List (Fin m)`; the solutions of the Wirtinger–KZ system of a string
picture are such series.  Its part of degree `d` is a noncommutative polynomial,
`Kontsevich.Milnor.wordPart c d`.  This file computes these polynomials from the coefficients
and rewrites the relation `Kontsevich.Milnor.kzRelation` of the Kontsevich side with them.

## Main definitions

* `Kontsevich.Milnor.wordPart c d`: the part of degree `d` of the series with coefficients `c`.

## Main results

* `Kontsevich.Milnor.component_ofSeriesCoeff`: it is the term of degree `d` of the series.
* `Kontsevich.Milnor.kzRelation_eq_wordPart`: the relation of the Kontsevich side in terms of
  the chords of the polynomials `wordPart`.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi Jacobi.Forest Jacobi.TangleSpace

variable {m : ℕ}

/-- The part of degree `d` of the noncommutative power series with the coefficients `c`: the
sum, over the words `u` of `d` letters, of the coefficient `c u` times the word. -/
def wordPart (c : List (Fin m) → ℂ) (d : ℕ) : FreeAlgebra ℂ (Fin m) :=
  ∑ u : Fin d → Fin m, c (List.ofFn u) • ((List.ofFn u).map (FreeAlgebra.ι ℂ)).prod

/-- The term of degree `d` of the series with the coefficients `c` is its part of degree `d`. -/
theorem component_ofSeriesCoeff (c : List (Fin m) → ℂ) (d : ℕ) :
    (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin m)) d (ofSeriesCoeff c) :
      FreeAlgebra ℂ (Fin m)) = wordPart c d := by
  rw [ofSeriesCoeff, FreeAlgebra.ofWordCoeff, GradedCompletion.component_mk]
  change ∑ v : Fin d → Fin m, _ = _
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [FreeAlgebra.basisFreeMonoid_apply]
  congr 1
  exact FreeMonoid.lift_apply _ _

/-- The part of degree `d` of a series without words of length `d` is zero. -/
theorem wordPart_eq_zero {c : List (Fin m) → ℂ} {d : ℕ}
    (h : ∀ u : List (Fin m), u.length = d → c u = 0) : wordPart c d = 0 :=
  Finset.sum_eq_zero fun u _ => by rw [h _ (List.length_ofFn), zero_smul]

/-- The part of degree one of a series whose only word of one letter is the variable `A_j`. -/
theorem wordPart_one {c : List (Fin m) → ℂ} {j : Fin m}
    (h : ∀ i, c [i] = if i = j then 1 else 0) : wordPart c 1 = FreeAlgebra.ι ℂ j := by
  classical
  unfold wordPart
  rw [Finset.sum_eq_single (fun _ => j)]
  · simp [h]
  · intro u _ hu
    have : u 0 ≠ j := fun e => hu (funext fun i => by rw [Subsingleton.elim i 0, e])
    simp [h, this]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

/-- The relation of the Kontsevich side between a series `Z` of diagrams and a series `t` of
words, with the words of each length collected into the chords of a polynomial: the stacking of
`Z d` on the chord from the strand `j` to `*`, minus the sum over `a + b = d + 1` of the
stacking of the chords of the part of degree `a` of `t` on `Z b`. -/
theorem kzRelation_eq_wordPart (j : Fin m) (d : ℕ)
    (Z : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) (t : List (Fin m) → ℂ) :
    kzRelation j d Z t =
      stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (Z d)) (strutClass ℂ m j) -
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
          stack ℂ (starKinds m) (starKinds_free m) (top ℂ m (wordPart t q.1))
            (emb ℂ m (Z q.2)) := by
  unfold kzRelation
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [wordPart, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, top_prod_ι]

end Milnor

end Kontsevich

end

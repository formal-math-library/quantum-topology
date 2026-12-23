/-
Degrees of the coefficients of families of series on the vertices of a cube.
-/
import Canon.Lemmas.Kontsevich.MilnorFiniteType.CubeDegree
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# Degrees of the coefficients of series on a cube

For a family of power series in non-commuting variables, indexed by a parameter and by the
vertices of a cube, the coefficient of a word is a family of functions on the cube. This file
follows the degrees of these functions through products and conjugations: if the coefficients of
length `e` have degree below `e` for all `e < d`, then modulo degree `d - 1` the coefficient of
length `d` of a product is the sum of those of the factors, and conjugating by a series chosen
by one coordinate does not change it.

## Main results

* `CubeFunction.wordCoeffL_mul_eq`: the coefficient of a product, with the two end terms apart.
* `CubeFunction.coeff_mul_sub_add_mem`: additivity modulo lower degree.
* `CubeFunction.coeff_sub_mem_of_mul_eq_mul`: conjugation modulo lower degree.
-/

open Filter GradedCompletion FreeAlgebra

namespace CubeFunction

variable {R : Type*} [CommRing R] {X : Type*}

/-- The coefficient of a nonempty word in a product of series with constant term `1`: the two
coefficients and the sum over the proper ways of cutting the word. -/
theorem wordCoeffL_mul_eq {w : FreeMonoid X} (hw : w ≠ 1)
    {x y : GradedCompletion (gradedPart R X)} (hx : wordCoeffL R 1 x = 1)
    (hy : wordCoeffL R 1 y = 1) :
    wordCoeffL R w (x * y) = wordCoeffL R w x + wordCoeffL R w y +
      ∑ i ∈ Finset.Ico 1 w.length,
        wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).take i)) x *
          wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) y := by
  have hl : 0 < w.length := Nat.pos_of_ne_zero fun h => hw (FreeMonoid.length_eq_zero.1 h)
  rw [wordCoeffL_mul, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hl]
  have e1 : FreeMonoid.ofList ((FreeMonoid.toList w).take w.length) = w := List.take_length
  have e2 : FreeMonoid.ofList ((FreeMonoid.toList w).drop w.length) = 1 := List.drop_length
  have e3 : FreeMonoid.ofList ((FreeMonoid.toList w).take 0) = 1 := rfl
  have e4 : FreeMonoid.ofList ((FreeMonoid.toList w).drop 0) = w := rfl
  rw [e1, e2, e3, e4, hx, hy, one_mul, mul_one]
  ring

/-- The length of an initial piece of a word. -/
theorem length_ofList_take {w : FreeMonoid X} {i : ℕ} (hi : i ≤ w.length) :
    (FreeMonoid.ofList ((FreeMonoid.toList w).take i)).length = i := by
  change ((FreeMonoid.toList w).take i).length = i
  rw [List.length_take]
  exact min_eq_left hi

/-- The length of an end piece of a word. -/
theorem length_ofList_drop (w : FreeMonoid X) (i : ℕ) :
    (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)).length = w.length - i := by
  change ((FreeMonoid.toList w).drop i).length = _
  rw [List.length_drop]
  rfl

variable {k : ℕ} {Z : Type*} {l : Filter Z}

/-- The family of the coefficients of a word in a family of series. -/
noncomputable def coeff (w : FreeMonoid X)
    (x : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X)) : Z → (Fin k → Bool) → R :=
  fun z ε => wordCoeffL R w (x z ε)

variable (l) in
/-- The coefficients of the words of length `e`, `0 < e < d`, in the family `x` have degree at
most `e - 1 + c`. -/
def DegreeBelow (d c : ℕ) (x : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X)) :
    Prop :=
  ∀ w : FreeMonoid X, 0 < w.length → w.length < d →
    coeff w x ∈ evDegreeLE l k R (w.length - 1 + c)

/-- The proper part of the coefficient of a product has degree at most the sum of the degrees
of the factors. -/
theorem sum_Ico_coeff_mul_mem {d c c' e : ℕ}
    {x y : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X)}
    (hx : DegreeBelow l d c x) (hy : DegreeBelow l d c' y) {w : FreeMonoid X}
    (hw : w.length ≤ d) (he : w.length - 2 + c + c' ≤ e) :
    (fun z ε => ∑ i ∈ Finset.Ico 1 w.length,
      wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).take i)) (x z ε) *
        wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) (y z ε)) ∈
      evDegreeLE l k R e := by
  have h : (fun z ε => ∑ i ∈ Finset.Ico 1 w.length,
      wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).take i)) (x z ε) *
        wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) (y z ε)) =
      ∑ i ∈ Finset.Ico 1 w.length, coeff (FreeMonoid.ofList ((FreeMonoid.toList w).take i)) x *
        coeff (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) y := by
    funext z ε
    simp [Finset.sum_apply, coeff]
  rw [h]
  refine Submodule.sum_mem _ fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
  have ht := length_ofList_take h2.le
  have hd := length_ofList_drop w i
  refine evDegreeLE_mono ?_
    (mul_mem_evDegreeLE (hx _ (by omega) (by omega)) (hy _ (by omega) (by omega)))
  omega

/-- **Additivity modulo lower degree.** For a word of length `d ≥ 1` the coefficient in a product
is the sum of the coefficients in the factors up to degree `d - 1`, if those of the shorter words
have degree below their length. -/
theorem coeff_mul_sub_add_mem {d : ℕ}
    {x y : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X)}
    (hx1 : ∀ᶠ z in l, ∀ ε, wordCoeffL R 1 (x z ε) = 1)
    (hy1 : ∀ᶠ z in l, ∀ ε, wordCoeffL R 1 (y z ε) = 1)
    (hx : DegreeBelow l d 0 x) (hy : DegreeBelow l d 0 y) {w : FreeMonoid X}
    (hw : w.length = d) (hd : 0 < d) :
    coeff w (x * y) - (coeff w x + coeff w y) ∈ evDegreeLE l k R (d - 1) := by
  refine evDegreeLE_congr ?_ (sum_Ico_coeff_mul_mem hx hy hw.le (e := d - 1) (by omega))
  filter_upwards [hx1, hy1] with z h1 h2
  funext ε
  have hne : w ≠ 1 := fun h => by
    subst h
    rw [FreeMonoid.length_one] at hw
    omega
  simp only [coeff, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    wordCoeffL_mul_eq hne (h1 ε) (h2 ε)]
  ring

/-- **Conjugation modulo lower degree.** If `y * h = h * x`, the coefficients of the words
shorter than `d` in `x` and `y` have degree below their length and those in `h` at most their
length, then the coefficients of length `d` in `y` and in `x` agree modulo degree `d - 1`. -/
theorem coeff_sub_mem_of_mul_eq_mul {d : ℕ}
    {x y h : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X)}
    (heq : ∀ᶠ z in l, ∀ ε, y z ε * h z ε = h z ε * x z ε)
    (hx1 : ∀ᶠ z in l, ∀ ε, wordCoeffL R 1 (x z ε) = 1)
    (hy1 : ∀ᶠ z in l, ∀ ε, wordCoeffL R 1 (y z ε) = 1)
    (hh1 : ∀ᶠ z in l, ∀ ε, wordCoeffL R 1 (h z ε) = 1)
    (hx : DegreeBelow l d 0 x) (hy : DegreeBelow l d 0 y) (hh : DegreeBelow l d 1 h)
    {w : FreeMonoid X} (hw : w.length = d) (hd : 0 < d) :
    coeff w y - coeff w x ∈ evDegreeLE l k R (d - 1) := by
  rcases Nat.lt_or_ge d 2 with h2 | h2
  · refine evDegreeLE_congr ?_ (zero_mem (evDegreeLE l k R (d - 1)))
    filter_upwards [heq, hx1, hy1, hh1] with z he h1 h1' h1''
    funext ε
    have hne : w ≠ 1 := fun h' => by
      subst h'
      rw [FreeMonoid.length_one] at hw
      omega
    have e := congrArg (wordCoeffL R w) (he ε)
    rw [wordCoeffL_mul_eq hne (h1' ε) (h1'' ε), wordCoeffL_mul_eq hne (h1'' ε) (h1 ε),
      Finset.Ico_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty, add_zero, add_zero,
      add_comm] at e
    simp only [coeff, Pi.zero_apply, Pi.sub_apply]
    rw [add_left_cancel e, sub_self]
  refine evDegreeLE_congr ?_ (sub_mem (sum_Ico_coeff_mul_mem hh hx hw.le (e := d - 1) (by omega))
    (sum_Ico_coeff_mul_mem hy hh hw.le (e := d - 1) (by omega)))
  filter_upwards [heq, hx1, hy1, hh1] with z he h1 h1' h1''
  funext ε
  have hne : w ≠ 1 := fun h' => by
    subst h'
    rw [FreeMonoid.length_one] at hw
    omega
  have e := congrArg (wordCoeffL R w) (he ε)
  rw [wordCoeffL_mul_eq hne (h1' ε) (h1'' ε), wordCoeffL_mul_eq hne (h1'' ε) (h1 ε)] at e
  simp only [coeff, Pi.sub_apply]
  linear_combination -e

/-- A family chosen by one coordinate between two families whose shorter coefficients have degree
below their length has shorter coefficients of degree at most their length. -/
theorem DegreeBelow.ite {d : ℕ} (j : Fin k)
    {x y : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X)}
    (hx : DegreeBelow l d 0 x) (hy : DegreeBelow l d 0 y) :
    DegreeBelow l d 1 fun z ε => if ε j then x z ε else y z ε := by
  intro w h0 hd
  have := ite_mem_evDegreeLE j (hx w h0 hd) (hy w h0 hd)
  refine evDegreeLE_congr (Eventually.of_forall fun z => ?_) this
  funext ε
  exact (apply_ite (wordCoeffL R w) _ _ _).symm

end CubeFunction

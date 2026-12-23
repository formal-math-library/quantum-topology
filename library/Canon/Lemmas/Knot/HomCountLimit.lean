/-
Sequences of Vassiliev invariants of knots of the 3-sphere from the partial sums of a power
series whose coefficients are Vassiliev invariants of knots of Euclidean space.
-/
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.VassilievSphere
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Vassiliev invariants from the partial sums of a power series

Let `S` attach to every knot of `ℝ³` a rational power series in `h` whose coefficients are
Vassiliev invariants, such as the expansion of the Jones polynomial or of the Kauffman
polynomial.  The square modulus of a partial sum of `S` at a complex number `h₀` is a real
polynomial in finitely many coefficients, hence a Vassiliev invariant, and it passes to the knots
of the 3-sphere.

## Main statements

* `Knot.Link.isVassilievOfOrderLE_const`, `Knot.Link.IsVassilievOfOrderLE.mono`, `.add`,
  `.const_mul`, `Knot.Link.isVassilievOfOrderLE_sum`: Vassiliev invariants with values in a ring
  are closed under the operations of a module, and the order may be raised.
* `Knot.exists_isVassilievOfOrderLE_normSq_partialSum`: the sequence
  `v n K = c |∑_{k ≤ n} S(L)_k h₀ ^ k|² + c` of Vassiliev invariants of knots `K` of the
  3-sphere, `L` a knot of `ℝ³` that represents `K`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- For `k ≥ 1` the signs of the sequences of `k` truth values add up to zero. -/
theorem sum_neg_one_pow_card_filter_false {k : ℕ} (hk : 0 < k) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card = 0 := by
  have h : ∀ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card =
      ∏ j, if ε j = false then (-1 : ℤ) else 1 := fun ε => by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp only [h]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b = false then (-1 : ℤ) else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (by simp)

/-- A constant function is a Vassiliev invariant of every order. -/
theorem isVassilievOfOrderLE_const {A : Type*} [AddCommGroup A] (d : ℕ) (a : A) :
    IsVassilievOfOrderLE d fun _ : Link I M n => a := by
  refine ⟨fun _ _ _ => rfl, fun k K T hk _ => ?_⟩
  rw [← Finset.sum_smul, sum_neg_one_pow_card_filter_false (lt_of_le_of_lt (Nat.zero_le d) hk),
    zero_smul]

/-- A Vassiliev invariant of order at most `d` is one of order at most `d'` for `d ≤ d'`. -/
theorem IsVassilievOfOrderLE.mono {A : Type*} [AddCommGroup A] {d d' : ℕ} {v : Link I M n → A}
    (h : IsVassilievOfOrderLE d v) (hd : d ≤ d') : IsVassilievOfOrderLE d' v :=
  ⟨h.1, fun k K T hk hT => h.2 k K T (lt_of_le_of_lt hd hk) hT⟩

/-- The sum of two Vassiliev invariants of order at most `d` is one. -/
theorem IsVassilievOfOrderLE.add {A : Type*} [AddCommGroup A] {d : ℕ} {v w : Link I M n → A}
    (hv : IsVassilievOfOrderLE d v) (hw : IsVassilievOfOrderLE d w) :
    IsVassilievOfOrderLE d fun L => v L + w L := by
  refine ⟨fun L L' h => by
    show v L + w L = v L' + w L'
    rw [hv.1 L L' h, hw.1 L L' h], fun k K T hk hT => ?_⟩
  simp only [smul_add, Finset.sum_add_distrib, hv.2 k K T hk hT, hw.2 k K T hk hT, add_zero]

/-- A constant multiple of a Vassiliev invariant of order at most `d` with values in a ring is
one. -/
theorem IsVassilievOfOrderLE.const_mul {R : Type*} [Ring R] {d : ℕ} {v : Link I M n → R}
    (hv : IsVassilievOfOrderLE d v) (c : R) : IsVassilievOfOrderLE d fun L => c * v L := by
  refine ⟨fun L L' h => by
    show c * v L = c * v L'
    rw [hv.1 L L' h], fun k K T hk hT => ?_⟩
  simp only [← mul_smul_comm, ← Finset.mul_sum, hv.2 k K T hk hT, mul_zero]

/-- A finite sum of Vassiliev invariants of order at most `d` is one. -/
theorem isVassilievOfOrderLE_sum {A : Type*} [AddCommGroup A] {ι : Type*} (s : Finset ι) {d : ℕ}
    {v : ι → Link I M n → A} (hv : ∀ i ∈ s, IsVassilievOfOrderLE d (v i)) :
    IsVassilievOfOrderLE d fun L => ∑ i ∈ s, v i L := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isVassilievOfOrderLE_const (I := I) (M := M) (n := n) d (0 : A)
  | insert i s hi ih =>
    have h := (hv i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h

end Link

open Metric

/-- **Vassiliev invariants of knots of the 3-sphere from a power series invariant of knots of
`ℝ³`.**  Let `S` attach to every knot of `ℝ³` a rational power series whose coefficients, read
as real numbers, are Vassiliev invariants.  For a complex number `h₀` and a real number `c` there
is a sequence `v n` of real Vassiliev invariants of knots of the 3-sphere with
`v n K = c |∑_{k ≤ n} S(L)_k h₀ ^ k|² + c` whenever `K` is isotopic to the image of the knot `L`
of `ℝ³`. -/
theorem exists_isVassilievOfOrderLE_normSq_partialSum
    (S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ)
    (hV : ∀ n : ℕ, ∃ m : ℕ, Link.IsVassilievOfOrderLE m
      fun K => algebraMap ℚ ℝ (PowerSeries.coeff n (S K)))
    (h₀ : ℂ) (c : ℝ) :
    ∃ v : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℝ,
      (∀ n, ∃ d, Link.IsVassilievOfOrderLE d (v n)) ∧
      ∀ (n : ℕ) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), K.IsotopicB L.toSphere →
        v n K = c * Complex.normSq (∑ k ∈ Finset.range (n + 1),
          ((PowerSeries.coeff k (S L) : ℚ) : ℂ) * h₀ ^ k) + c := by
  choose m hm using hV
  -- the coefficients as real functions, and the real and imaginary parts of the partial sums
  set a : ℕ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun k L => algebraMap ℚ ℝ (PowerSeries.coeff k (S L)) with ha
  set u : ℕ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun n L =>
    c * Complex.normSq (∑ k ∈ Finset.range (n + 1),
      ((PowerSeries.coeff k (S L) : ℚ) : ℂ) * h₀ ^ k) + c with hu
  have hre : ∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      (∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k (S L) : ℚ) : ℂ) * h₀ ^ k).re =
        ∑ k ∈ Finset.range (n + 1), (h₀ ^ k).re * a k L := by
    intro n L
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((PowerSeries.coeff k (S L) : ℚ) : ℂ) = ((a k L : ℝ) : ℂ) := by
      simp [ha]
    rw [this, Complex.re_ofReal_mul, mul_comm]
  have him : ∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      (∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k (S L) : ℚ) : ℂ) * h₀ ^ k).im =
        ∑ k ∈ Finset.range (n + 1), (h₀ ^ k).im * a k L := by
    intro n L
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((PowerSeries.coeff k (S L) : ℚ) : ℂ) = ((a k L : ℝ) : ℂ) := by
      simp [ha]
    rw [this, Complex.im_ofReal_mul, mul_comm]
  -- the functions `u n` are Vassiliev invariants of knots of `ℝ³`
  have huV : ∀ n, Link.IsVassilievOfOrderLE
      ((∑ k ∈ Finset.range (n + 1), m k) + ∑ k ∈ Finset.range (n + 1), m k) (u n) := by
    intro n
    set d := ∑ k ∈ Finset.range (n + 1), m k with hd
    have hlin : ∀ r : ℕ → ℝ, Link.IsVassilievOfOrderLE d
        fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
          ∑ k ∈ Finset.range (n + 1), r k * a k L :=
      fun r => Link.isVassilievOfOrderLE_sum _ fun k hk =>
        ((hm k).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk)).const_mul (r k)
    have hA := hlin fun k => (h₀ ^ k).re
    have hB := hlin fun k => (h₀ ^ k).im
    have hsq := ((hA.mul hA).add (hB.mul hB)).const_mul c
    have hfin := hsq.add (Link.isVassilievOfOrderLE_const (d + d) c)
    have heq : u n = fun L => c * ((∑ k ∈ Finset.range (n + 1), (h₀ ^ k).re * a k L) *
        (∑ k ∈ Finset.range (n + 1), (h₀ ^ k).re * a k L) +
        (∑ k ∈ Finset.range (n + 1), (h₀ ^ k).im * a k L) *
        (∑ k ∈ Finset.range (n + 1), (h₀ ^ k).im * a k L)) + c := by
      funext L
      rw [hu]
      beta_reduce
      rw [Complex.normSq_apply, hre, him]
    rw [heq]
    exact hfin
  -- a knot of `ℝ³` for every knot of the sphere
  choose rep hrep using fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 =>
    K.exists_isotopic_toSphere
  have hformula : ∀ (n : ℕ) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), K.IsotopicB L.toSphere →
      u n (rep K) = u n L := fun n K L hKL =>
    (huV n).1 _ _ (Link.isotopic_of_isotopic_toSphere_both (hrep K) hKL)
  refine ⟨fun n K => u n (rep K), fun n => ⟨(∑ k ∈ Finset.range (n + 1), m k) +
    ∑ k ∈ Finset.range (n + 1), m k, ?_⟩, fun n K L hKL => hformula n K L hKL⟩
  refine Link.isVassilievOfOrderLE_of_comp_toSphere (fun K K' hKK' => ?_) ?_
  · exact hformula n K (rep K') (hKK'.trans (hrep K'))
  · have heq : (fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => u n (rep L.toSphere)) = u n :=
      funext fun L => hformula n L.toSphere L (Link.IsotopicB.refl _)
    rw [heq]
    exact huV n

end Knot

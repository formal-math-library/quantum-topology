/-
The braiding of symmetric powers in monomials, uniformly in the number of colours.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The braiding of symmetric powers in monomials

A monomial is a finitely supported function `ℕ →₀ ℕ`, the occupation numbers of the colours
`0, 1, …`.  The generator `F_i` lowers a monomial from the colour `i` to `i + 1` with the
coefficient `[a_i]`, and acts on a pair by `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.  On `x^a ⊗ x^b` with `x^b`
highest, that is, with `b` supported at the colour `0`, the braiding is
`v ^ (a_0 b_0) • x^b ⊗ x^a`; every other monomial `x^b` is a multiple of `F_(j - 1) x^(b')` for
its last colour `j`, which gives a recursion for the braiding and one for its inverse.  The
number of colours does not occur in these formulas, so the braidings of the symmetric powers of
`sl_N` are, for all `N` at once, multiples of the ones defined here.

## Main definitions

* `Homfly.SymColour.qInt`, `lowerMono`, `raiseMono`, `lowerPair`;
* `Homfly.SymColour.symBraid`, `symBraidInv`: the braiding and its inverse;
* `Homfly.SymColour.symSite`, `symWord`: their action on the states of a braid word;
* `Homfly.SymColour.weightTrace`: the trace of a braid word on the states of given content;
* `Homfly.SymColour.pathWeight`: the statistic that the recursion decreases.
-/

noncomputable section

namespace Homfly.SymColour

variable {K : Type*} [Field K] (v : Kˣ)

/-- The quantum integer `(v ^ m - v ^ (-m)) / (v - v⁻¹)`. -/
def qInt (m : ℤ) : K :=
  (((v ^ m : Kˣ) : K) - ((v ^ (-m) : Kˣ) : K)) / ((v : K) - ((v⁻¹ : Kˣ) : K))

/-- The quantum integer of zero is zero. -/
@[simp]
theorem qInt_zero : qInt v 0 = 0 := by
  simp [qInt]

/-- Move one box of a monomial from the colour `i` to the colour `i + 1`. -/
def lowerMono (i : ℕ) (a : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  (a - Finsupp.single i 1) + Finsupp.single (i + 1) 1

/-- Move one box of a monomial from the colour `i + 1` to the colour `i`. -/
def raiseMono (i : ℕ) (a : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  (a - Finsupp.single (i + 1) 1) + Finsupp.single i 1

/-- The exponent of `v` by which `K_i` multiplies a monomial. -/
def rootDegree (i : ℕ) (a : ℕ →₀ ℕ) : ℤ :=
  (a i : ℤ) - a (i + 1)

/-- The generator `F_i` on the tensor square, for the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
def lowerPair (i : ℕ) :
    ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) →ₗ[K] ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :=
  Finsupp.linearCombination K fun p =>
    Finsupp.single (lowerMono i p.1, p.2)
        (qInt v (p.1 i) * ((v ^ (-rootDegree i p.2) : Kˣ) : K)) +
      Finsupp.single (p.1, lowerMono i p.2) (qInt v (p.2 i))

/-- The sum of the colours of the boxes of a monomial. -/
def pathWeight (a : ℕ →₀ ℕ) : ℕ :=
  Finsupp.weight id a

/-- The pairing used by `pathWeight` of a single colour. -/
theorem pathWeight_single (i n : ℕ) : pathWeight (Finsupp.single i n) = n * i := by
  simp [pathWeight, Finsupp.weight_single]

/-- A monomial that is not highest is the lowering of one of smaller `pathWeight`. -/
theorem pathWeight_raiseMono_lt {i : ℕ} {a : ℕ →₀ ℕ} (h : a (i + 1) ≠ 0) :
    pathWeight (raiseMono i a) < pathWeight a := by
  have e : a = (a - Finsupp.single (i + 1) 1) + Finsupp.single (i + 1) 1 := by
    ext k
    by_cases hk : k = i + 1
    · subst hk
      simp
      omega
    · simp [Finsupp.single_eq_of_ne hk]
  conv_rhs => rw [e]
  simp only [raiseMono, pathWeight, map_add, Finsupp.weight_single, smul_eq_mul, id_eq, one_mul]
  omega

/-- The colour from which the recursion raises: the predecessor of the last colour. -/
def lastStep (b : ℕ →₀ ℕ) : ℕ :=
  b.support.sup id - 1

/-- A monomial that is not highest has a box at the colour after `lastStep`. -/
theorem apply_lastStep_succ_ne_zero {b : ℕ →₀ ℕ} (h : ¬ b.support ⊆ {0}) :
    b (lastStep b + 1) ≠ 0 := by
  obtain ⟨k, hk, hk0⟩ := Finset.not_subset.1 h
  rw [Finset.mem_singleton] at hk0
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨k, hk⟩ (id : ℕ → ℕ)
  have hkj : k ≤ j := (Finset.le_sup (f := id) hk).trans_eq hsup
  rw [lastStep, hsup, id_eq, Nat.sub_add_cancel (by omega)]
  exact Finsupp.mem_support_iff.1 hj

/-- The braiding of symmetric powers on a pair of monomials. -/
def symBraid (a b : ℕ →₀ ℕ) : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K :=
  if b.support ⊆ {0} then
    Finsupp.single (b, a) ((v ^ ((a 0 : ℤ) * b 0) : Kˣ) : K)
  else
    let i := lastStep b
    let b' := raiseMono i b
    (qInt v (b' i))⁻¹ • (lowerPair v i (symBraid a b') -
      (((v ^ (-rootDegree i b') : Kˣ) : K) * qInt v (a i)) • symBraid (lowerMono i a) b')
  termination_by pathWeight b
  decreasing_by all_goals exact pathWeight_raiseMono_lt (apply_lastStep_succ_ne_zero ‹_›)

/-- The inverse of the braiding of symmetric powers on a pair of monomials. -/
def symBraidInv (b a : ℕ →₀ ℕ) : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K :=
  if b.support ⊆ {0} then
    Finsupp.single (a, b) ((v ^ (-((a 0 : ℤ) * b 0)) : Kˣ) : K)
  else
    let i := lastStep b
    let b' := raiseMono i b
    ((qInt v (b' i))⁻¹ * ((v ^ rootDegree i a : Kˣ) : K)) •
      (lowerPair v i (symBraidInv b' a) - qInt v (a i) • symBraidInv b' (lowerMono i a))
  termination_by pathWeight b
  decreasing_by all_goals exact pathWeight_raiseMono_lt (apply_lastStep_succ_ne_zero ‹_›)

variable {k : ℕ}

/-- The slot of the first strand of a letter. -/
def siteLeft (l : Fin (k - 1) × Bool) : Fin k :=
  ⟨l.1.val, lt_of_lt_of_le l.1.isLt (Nat.sub_le k 1)⟩

/-- The slot of the second strand of a letter. -/
def siteRight (l : Fin (k - 1) × Bool) : Fin k :=
  ⟨l.1.val.succ, Nat.add_lt_of_lt_sub l.1.isLt⟩

/-- A letter of a braid word on the states of its strands. -/
def symSite (l : Fin (k - 1) × Bool) :
    ((Fin k → ℕ →₀ ℕ) →₀ K) →ₗ[K] ((Fin k → ℕ →₀ ℕ) →₀ K) :=
  Finsupp.linearCombination K fun f =>
    Finsupp.mapDomain
      (fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) =>
        Function.update (Function.update f (siteLeft l) p.1) (siteRight l) p.2)
      (if l.2 then symBraid v (f (siteLeft l)) (f (siteRight l))
        else symBraidInv v (f (siteLeft l)) (f (siteRight l)))

/-- A braid word on the states of its strands, the first letter acting first. -/
def symWord : List (Fin (k - 1) × Bool) →
    ((Fin k → ℕ →₀ ℕ) →₀ K) →ₗ[K] ((Fin k → ℕ →₀ ℕ) →₀ K)
  | [] => LinearMap.id
  | l :: w => symWord w ∘ₗ symSite v l

/-- The states with `n` boxes on each strand and `μ c` boxes of each colour `c`. -/
def contentStates (k n : ℕ) (μ : ℕ →₀ ℕ) : Finset (Fin k → ℕ →₀ ℕ) :=
  {f ∈ Finset.piAntidiag Finset.univ μ | ∀ j, (f j).sum (fun _ x => x) = n}

/-- The trace of a braid word on the states of `n` boxes on each strand and content `μ`. -/
def weightTrace (n : ℕ) (w : List (Fin (k - 1) × Bool)) (μ : ℕ →₀ ℕ) : K :=
  ∑ f ∈ contentStates k n μ, symWord v w (Finsupp.single f 1) f

end Homfly.SymColour

import Canon.Lemmas.Subfactor.JonesTowerBasis

/-!
# Sums over a basis of one level of a Jones tower over the level below

Let `T 0 ⊆ T 1 ⊆ ⋯` with projections `e k` and trace `tr` satisfy the laws of the iterated basic
construction, and let `b`, `c` be finite families in `T (i + 1)` with
`∑ k, b k * e (i + 1) * c k = 1`, for instance a Pimsner–Popa basis `b` with its adjoint family.
For `x` commuting with `T i`, the sum `∑ k, b k * x * c k` commutes with `T (i + 1)` and is the same
for all such pairs of families.
-/

namespace Published.Subfactor

open _root_.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {b c : ι → B} {b' c' : κ → B}

/-- For two pairs of dual families `b`, `c` and `b'`, `c'` of `T (i + 1)` over `T i`, an element `x`
commuting with `T i` and an element `y` of `T (i + 1)`, the product of `y` with `∑ k, b k * x * c k`
is the product of `∑ j, b' j * x * c' j` with `y`. -/
theorem mul_sum_mul_mul_eq_sum_mul_mul_mul (h : IsAlgebraicJonesTower T e tr) (i : ℕ)
    (hb : ∀ k, b k ∈ T (i + 1)) (hc : ∀ k, c k ∈ T (i + 1)) (hb' : ∀ j, b' j ∈ T (i + 1))
    (hc' : ∀ j, c' j ∈ T (i + 1)) (h1 : ∑ k, b k * e (i + 1) * c k = 1)
    (h1' : ∑ j, b' j * e (i + 1) * c' j = 1) {x y : B}
    (hx : x ∈ StarSubalgebra.centralizer ℂ (T i : Set B)) (hy : y ∈ T (i + 1)) :
    y * ∑ k, b k * x * c k = (∑ j, b' j * x * c' j) * y := by
  have hcomm : ∀ a ∈ T i, a * x = x * a := fun a ha =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx a ha).1
  -- the coefficients of `y * b k` along `b' j`
  choose F hF hFe using fun (j : κ) (k : ι) =>
    h.e_mul_mul_e i (c' j * y * b k) (mul_mem (mul_mem (hc' j) hy) (hb k))
  have hleft : ∀ k, y * b k = ∑ j, b' j * F j k := by
    intro k
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e i (sub_mem (mul_mem hy (hb k))
      (sum_mem fun j _ => mul_mem (hb' j) (h.mono i (hF j k)))) ?_)
    rw [sub_mul, sub_eq_zero, Finset.sum_mul]
    calc y * b k * e (i + 1) = (∑ j, b' j * e (i + 1) * c' j) * (y * b k * e (i + 1)) := by
          rw [h1', one_mul]
      _ = ∑ j, b' j * F j k * e (i + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc (b' j) (F j k), ← (hFe j k).2]
          simp only [mul_assoc]
  have hright : ∀ j, ∑ k, F j k * c k = c' j * y := by
    intro j
    refine sub_eq_zero.1 (h.eq_zero_of_e_mul i (sub_mem
      (sum_mem fun k _ => mul_mem (h.mono i (hF j k)) (hc k)) (mul_mem (hc' j) hy)) ?_)
    rw [mul_sub, sub_eq_zero, Finset.mul_sum]
    calc ∑ k, e (i + 1) * (F j k * c k) = ∑ k, e (i + 1) * (c' j * y) * (b k * e (i + 1) * c k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, h.e_commute i (hF j k), ← (hFe j k).2]
          simp only [mul_assoc]
      _ = e (i + 1) * (c' j * y) := by rw [← Finset.mul_sum, h1, mul_one]
  calc y * ∑ k, b k * x * c k = ∑ k, ∑ j, b' j * x * (F j k * c k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← mul_assoc, hleft, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc (b' j), hcomm _ (hF j k)]
        simp only [mul_assoc]
    _ = (∑ j, b' j * x * c' j) * y := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, hright, mul_assoc, mul_assoc]
        simp only [mul_assoc]

/-- For dual families `b`, `c` of `T (i + 1)` over `T i` and `x` commuting with `T i`, the sum
`∑ k, b k * x * c k` commutes with `T (i + 1)`. -/
theorem sum_mul_mul_mem_centralizer (h : IsAlgebraicJonesTower T e tr) (i : ℕ)
    (hb : ∀ k, b k ∈ T (i + 1)) (hc : ∀ k, c k ∈ T (i + 1))
    (h1 : ∑ k, b k * e (i + 1) * c k = 1) {x : B}
    (hx : x ∈ StarSubalgebra.centralizer ℂ (T i : Set B)) :
    ∑ k, b k * x * c k ∈ StarSubalgebra.centralizer ℂ (T (i + 1) : Set B) :=
  (StarSubalgebra.mem_centralizer_iff ℂ).2 fun _ hy =>
    ⟨mul_sum_mul_mul_eq_sum_mul_mul_mul h i hb hc hb hc h1 h1 hx hy,
      mul_sum_mul_mul_eq_sum_mul_mul_mul h i hb hc hb hc h1 h1 hx (star_mem hy)⟩

/-- For `x` commuting with `T i`, the sum `∑ k, b k * x * c k` is the same for all pairs `b`, `c`
of dual families of `T (i + 1)` over `T i`. -/
theorem sum_mul_mul_eq_sum_mul_mul (h : IsAlgebraicJonesTower T e tr) (i : ℕ)
    (hb : ∀ k, b k ∈ T (i + 1)) (hc : ∀ k, c k ∈ T (i + 1)) (hb' : ∀ j, b' j ∈ T (i + 1))
    (hc' : ∀ j, c' j ∈ T (i + 1)) (h1 : ∑ k, b k * e (i + 1) * c k = 1)
    (h1' : ∑ j, b' j * e (i + 1) * c' j = 1) {x : B}
    (hx : x ∈ StarSubalgebra.centralizer ℂ (T i : Set B)) :
    ∑ k, b k * x * c k = ∑ j, b' j * x * c' j := by
  simpa using mul_sum_mul_mul_eq_sum_mul_mul_mul h i hb hc hb' hc' h1 h1' hx (one_mem _)

end Published.Subfactor

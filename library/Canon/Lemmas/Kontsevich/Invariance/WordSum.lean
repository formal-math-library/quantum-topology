/-
Sums over the words of a finite alphabet and over the ways to cut a word.
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Sums over words

The words of length `n` in a finite alphabet `X` are the functions `Fin n → X`; a function of
lists is summed over them through `List.ofFn`.

* `Kontsevich.Invariance.sum_ofFn_sum_take_drop`,
  `Kontsevich.Invariance.sum_ofFn_sum_take_take_drop`: a sum over the words of length `n` and
  over the ways to cut a word into two or three pieces is a sum over the pairs or triples of
  words whose lengths add up to `n`.
* `Kontsevich.Invariance.sum_ofFn_map`: a map of the letters that matches the letters with one
  property with the letters with another one matches the words of such letters.
* `Kontsevich.Invariance.sum_antidiagonal_antidiagonal_comm`: the two orders of a sum over the
  ways to write a number as a sum of three.
-/

open Finset

namespace Kontsevich

namespace Invariance

variable {X Y M : Type*} [Fintype X] [Fintype Y] [AddCommMonoid M]

/-- A sum over the words of length zero. -/
theorem sum_ofFn_zero (F : List X → M) : ∑ W : Fin 0 → X, F (List.ofFn W) = F [] := by
  rw [Fintype.sum_unique]
  rfl

/-- A sum over the words of length `n + 1`: the first letter and the rest. -/
theorem sum_ofFn_succ (n : ℕ) (F : List X → M) :
    ∑ W : Fin (n + 1) → X, F (List.ofFn W) = ∑ x, ∑ W : Fin n → X, F (x :: List.ofFn W) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ => X) _ _ fun p => ?_).symm
  show F (p.1 :: List.ofFn p.2) = F (List.ofFn (Fin.cons p.1 p.2))
  rw [List.ofFn_cons]

/-- A sum over the words of length `n` and over the ways to cut a word into a beginning and an
end, as a sum over the pairs of words whose lengths add up to `n`. -/
theorem sum_ofFn_sum_take_drop (n : ℕ) (f : List X → List X → M) :
    ∑ W : Fin n → X, ∑ k ∈ range (n + 1), f ((List.ofFn W).take k) ((List.ofFn W).drop k) =
      ∑ x ∈ antidiagonal n, ∑ U : Fin x.1 → X, ∑ V : Fin x.2 → X,
        f (List.ofFn U) (List.ofFn V) := by
  induction n generalizing f with
  | zero =>
    rw [sum_ofFn_zero (fun L => ∑ k ∈ range (0 + 1), f (L.take k) (L.drop k)),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_range_one,
      sum_ofFn_zero (fun L => ∑ V : Fin 0 → X, f L (List.ofFn V)),
      sum_ofFn_zero (fun L => f [] L)]
    rfl
  | succ n ih =>
    rw [sum_ofFn_succ n (fun L => ∑ k ∈ range (n + 1 + 1), f (L.take k) (L.drop k)),
      Finset.Nat.sum_antidiagonal_succ]
    have h1 : ∀ (x : X) (W : Fin n → X),
        ∑ k ∈ range (n + 1 + 1), f ((x :: List.ofFn W).take k) ((x :: List.ofFn W).drop k) =
          f [] (x :: List.ofFn W) +
            ∑ k ∈ range (n + 1), f (x :: (List.ofFn W).take k) ((List.ofFn W).drop k) := by
      intro x W
      rw [Finset.sum_range_succ']
      simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero]
      rw [add_comm]
    simp only [h1, Finset.sum_add_distrib]
    congr 1
    · rw [sum_ofFn_zero (fun L => ∑ V : Fin (n + 1) → X, f L (List.ofFn V)),
        sum_ofFn_succ n (fun L => f [] L)]
    · rw [Finset.sum_congr rfl fun x _ => ih (fun u v => f (x :: u) v), Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact (sum_ofFn_succ y.1 (fun L => ∑ V : Fin y.2 → X, f L (List.ofFn V))).symm

/-- A sum over the words whose letters satisfy a condition, of a function of the image of the
word under a map of the letters, when the map matches the letters that satisfy the condition
with the letters that satisfy another condition. -/
theorem sum_ofFn_map (φ : X → Y) (A : X → Prop) (B : Y → Prop) [DecidablePred A]
    [DecidablePred B]
    (h : ∀ G : Y → M, (∑ x, if A x then G (φ x) else 0) = ∑ y, if B y then G y else 0)
    (n : ℕ) (F : List Y → M) :
    (∑ W : Fin n → X, if ∀ q ∈ List.ofFn W, A q then F ((List.ofFn W).map φ) else 0) =
      ∑ W : Fin n → Y, if ∀ q ∈ List.ofFn W, B q then F (List.ofFn W) else 0 := by
  induction n generalizing F with
  | zero =>
    rw [sum_ofFn_zero (fun L => if ∀ q ∈ L, A q then F (L.map φ) else 0),
      sum_ofFn_zero (fun L => if ∀ q ∈ L, B q then F L else 0)]
    simp
  | succ n ih =>
    rw [sum_ofFn_succ n (fun L => if ∀ q ∈ L, A q then F (L.map φ) else 0),
      sum_ofFn_succ n (fun L => if ∀ q ∈ L, B q then F L else 0)]
    have h1 : ∀ x : X, (∑ W : Fin n → X,
        if ∀ q ∈ x :: List.ofFn W, A q then F ((x :: List.ofFn W).map φ) else 0) =
        if A x then ∑ W : Fin n → Y, if ∀ q ∈ List.ofFn W, B q then F (φ x :: List.ofFn W) else 0
        else 0 := by
      intro x
      by_cases hx : A x
      · rw [if_pos hx, ← ih (fun L => F (φ x :: L))]
        refine Finset.sum_congr rfl fun W _ => ?_
        simp only [List.forall_mem_cons, hx, true_and, List.map_cons]
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun W _ => ?_
        rw [if_neg]
        simp only [List.forall_mem_cons, hx, false_and, not_false_eq_true]
    rw [Finset.sum_congr rfl fun x _ => h1 x,
      h (fun y => ∑ W : Fin n → Y, if ∀ q ∈ List.ofFn W, B q then F (y :: List.ofFn W) else 0)]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : B y
    · rw [if_pos hy]
      refine Finset.sum_congr rfl fun W _ => ?_
      simp only [List.forall_mem_cons, hy, true_and]
    · rw [if_neg hy]
      refine (Finset.sum_eq_zero fun W _ => ?_).symm
      rw [if_neg]
      simp only [List.forall_mem_cons, hy, false_and, not_false_eq_true]

/-- A sum over the words of length `n` and over the ways to cut a word into three pieces, as a
sum over the triples of words whose lengths add up to `n`. -/
theorem sum_ofFn_sum_take_take_drop (n : ℕ) (T : List X → List X → List X → M) :
    ∑ W : Fin n → X, ∑ k ∈ range (n + 1), ∑ k' ∈ range (n - k + 1),
        T ((List.ofFn W).take k) (((List.ofFn W).drop k).take k')
          (((List.ofFn W).drop k).drop k') =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2, ∑ U : Fin x.1 → X, ∑ Z : Fin y.1 → X,
        ∑ V : Fin y.2 → X, T (List.ofFn U) (List.ofFn Z) (List.ofFn V) := by
  have h1 : ∀ W : Fin n → X, ∑ k ∈ range (n + 1), ∑ k' ∈ range (n - k + 1),
      T ((List.ofFn W).take k) (((List.ofFn W).drop k).take k')
        (((List.ofFn W).drop k).drop k') =
      ∑ k ∈ range (n + 1), ∑ k' ∈ range (((List.ofFn W).drop k).length + 1),
        T ((List.ofFn W).take k) (((List.ofFn W).drop k).take k')
          (((List.ofFn W).drop k).drop k') := by
    intro W
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.length_drop, List.length_ofFn]
  have h2 := sum_ofFn_sum_take_drop (M := M) n
    (fun (u r : List X) => ∑ k' ∈ range (r.length + 1), T u (r.take k') (r.drop k'))
  refine ((Finset.sum_congr rfl fun W _ => h1 W).trans h2).trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [List.length_ofFn]
  exact sum_ofFn_sum_take_drop x.2 fun z v => T (List.ofFn U) z v

/-- Nested sums over the ways to write a number as a sum of three, in two orders. -/
theorem sum_antidiagonal_antidiagonal_comm (m : ℕ)
    (Φ : ℕ → ℕ → ℕ → M) :
    ∑ x ∈ antidiagonal m, ∑ y ∈ antidiagonal x.2, Φ x.1 y.1 y.2 =
      ∑ x ∈ antidiagonal m, ∑ y ∈ antidiagonal x.2, Φ y.1 x.1 y.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun a => ⟨(a.2.1, a.1.1 + a.2.2), (a.1.1, a.2.2)⟩)
    (fun a => ⟨(a.2.1, a.1.1 + a.2.2), (a.1.1, a.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, n⟩, ⟨j, k⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    show (⟨(j, i + k), (i, k)⟩ : (_ : ℕ × ℕ) × ℕ × ℕ) ∈ _
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, and_true]
    omega
  · rintro ⟨⟨i, n⟩, ⟨j, k⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    show (⟨(j, i + k), (i, k)⟩ : (_ : ℕ × ℕ) × ℕ × ℕ) ∈ _
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, and_true]
    omega
  · rintro ⟨⟨i, n⟩, ⟨j, k⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, true_and, heq_eq_eq, and_true]
    omega
  · rintro ⟨⟨i, n⟩, ⟨j, k⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, true_and, heq_eq_eq, and_true]
    omega
  · rintro ⟨⟨i, n⟩, ⟨j, k⟩⟩ _
    rfl

end Invariance

end Kontsevich

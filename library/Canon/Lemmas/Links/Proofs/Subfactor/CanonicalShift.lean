import Canon.Lemmas.Subfactor.TowerShiftBy
import Canon.Published.Subfactor.CanonicalShift

/-!
# The two canonical shifts of a Jones tower

Let `T 0 ⊆ T 1 ⊆ ⋯` be the Jones tower of factors `N ⊆ M` of type II₁ with Jones projections
`e 1, e 2, …`. The canonical shift `Subfactor.Tower.shift` is a function on the ambient algebra,
which is `0` off the relative commutants `(T 0)' ∩ T k`. The shift
`Published.Subfactor.canonicalShift` is an isomorphism of `(T i)' ∩ T j` onto
`(T (i + 2))' ∩ T (j + 2)` for each pair `i ≤ j`. They agree on all these relative commutants, and
so do their iterates.

## Main results

* `Published.Links.Subfactor.shift_eq_canonicalShift`: the two shifts agree.
* `Published.Links.Subfactor.shiftBy_eq_canonicalShiftIterate`: their iterates agree.
* `Published.Links.Subfactor.shift_eq_zero`: off the relative commutants the first shift is `0`.
-/

namespace Published.Links.Subfactor

open _root_.Subfactor _root_.Subfactor.Tower Published.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The product `e i * e (i + 1) * ⋯ * e (i + n - 1)`, as the product of a list. -/
theorem prod_map_Ico (e : ℕ → B) (i n : ℕ) : ((List.Ico i (i + n)).map e).prod = up e i n := by
  induction n generalizing i with
  | zero => simp [up]
  | succ n ih =>
    rw [List.Ico.eq_cons (by omega), List.map_cons, List.prod_cons, up_succ, ← ih,
      show i + (n + 1) = i + 1 + n by omega]

/-- The shift `Subfactor.Tower.shift` of an element of `(T i)' ∩ T j`, for `i ≤ j`, is its canonical
shift in the sense of `Published.Subfactor.IsCanonicalShift`. -/
theorem isCanonicalShift_shift (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hij : i ≤ j) {x : B}
    (hx : x ∈ relativeCommutant (T i) (T j)) : IsCanonicalShift T e i j x (shift T e tr x) := by
  refine ⟨hx, shift_mem_of_mem h hij hx, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [show i + n + 2 = i + 1 + (n + 1) by omega, prod_map_Ico]
  clear hij
  induction i generalizing T e x with
  | zero =>
    rw [zero_add] at hx ⊢
    exact (shift_mul_up h hx).symm
  | succ i ih =>
    have hx' : x ∈ relativeCommutant (T (i + 1)) (T (i + n + 1)) := by
      rwa [show i + n + 1 = i + 1 + n by omega]
    rw [shift_eq_shift_succ h (mem_relativeCommutant_of_le (h.mono_le (by omega)) le_rfl hx'),
      ← up_succE e (by omega)]
    exact ih (isAlgebraicJonesTower_succ h) hx'

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The isomorphism `Published.Subfactor.canonicalShift` sends every element to its canonical
shift. -/
theorem isCanonicalShift_canonicalShift (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j)
    (x : relativeCommutant (T i) (T j)) : IsCanonicalShift T e i j x (canonicalShift h hij x) :=
  Classical.choose_spec (show ∃ φ : relativeCommutant (T i) (T j) ≃⋆ₐ[ℂ]
      relativeCommutant (T (i + 2)) (T (j + 2)),
      ∀ x : relativeCommutant (T i) (T j), IsCanonicalShift T e i j x (φ x) from
    let ⟨φ, hφ⟩ := CanonicalShift.exists_starAlgEquiv_shift h.isAlgebraic hij
    ⟨φ, fun x => ⟨x.2, (φ x).2, hφ x⟩⟩) x

/-- An element of `(T i)' ∩ T j`, for `i ≤ j`, has only one canonical shift. -/
theorem isCanonicalShift_unique (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hij : i ≤ j)
    {x y y' : B} (hy : IsCanonicalShift T e i j x y) (hy' : IsCanonicalShift T e i j x y') :
    y = y' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hle : T (i + 1) ≤ T (i + 2) := h.mono (i + 1)
  exact CanonicalShift.eq_of_mul_word_eq h i n
    (fun s hs => (CanonicalShift.mem_relativeCommutant.1 hy.2.1).2 s (hle hs))
    (fun s hs => (CanonicalShift.mem_relativeCommutant.1 hy'.2.1).2 s (hle hs))
    (hy.2.2.symm.trans hy'.2.2)

/-- **The canonical shift.** On each relative commutant `(T i)' ∩ T j` of a Jones tower, with
`i ≤ j`, the function `Subfactor.Tower.shift` is the isomorphism
`Published.Subfactor.canonicalShift`. -/
theorem shift_eq_canonicalShift (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j)
    (x : relativeCommutant (T i) (T j)) : shift T e tr (x : B) = canonicalShift h hij x :=
  isCanonicalShift_unique h.isAlgebraic hij (isCanonicalShift_shift h.isAlgebraic hij x.2)
    (isCanonicalShift_canonicalShift h hij x)

/-- **The iterated canonical shift.** On each relative commutant `(T i)' ∩ T j` of a Jones tower,
with `i ≤ j`, the shift `Subfactor.Tower.shiftBy` by `k` strings is the iterate
`Published.Subfactor.canonicalShiftIterate` of order `k / 2`. -/
theorem shiftBy_eq_canonicalShiftIterate (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j)
    (k : ℕ) (x : relativeCommutant (T i) (T j)) :
    shiftBy T e tr k (x : B) = canonicalShiftIterate h hij (k / 2) x := by
  unfold shiftBy
  induction k / 2 with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact shift_eq_canonicalShift h _ _

/-- Off the relative commutants `(T 0)' ∩ T k` the shift `Subfactor.Tower.shift` is zero. -/
theorem shift_eq_zero {x : B} (hx : ∀ k, x ∉ relativeCommutant (T 0) (T k)) :
    shift T e tr x = 0 :=
  dif_neg fun ⟨k, _, h⟩ => hx k h.1

end Published.Links.Subfactor

import Canon.Subfactor.RelativeCommutant
import Canon.Lemmas.Subfactor.JonesTower
import Mathlib.Data.List.Intervals

/-!
# Existence and uniqueness of the canonical shift of a Jones tower

Let `T 0 ⊆ T 1 ⊆ ⋯` be a Jones tower with Jones projections `e 1, e 2, …`, and let
`w = e (i + 1) * e (i + 2) * ⋯ * e (j + 1)` for `i ≤ j`. For every `x` in the relative commutant
`(T i)' ∩ T j` there is exactly one `y` in `(T (i + 2))' ∩ T (j + 2)` with `w * x = y * w`, and
`x ↦ y` is an isomorphism of star-algebras.

## Main results

* `Published.Subfactor.CanonicalShift.exists_sum_mul_e_mul_eq_one`: a decomposition of the unit.
* `Published.Subfactor.CanonicalShift.eq_of_mul_word_eq`: uniqueness of the shift.
* `Published.Subfactor.CanonicalShift.exists_starAlgEquiv_shift`: existence of the shift.
-/

namespace Published.Subfactor.CanonicalShift

open _root_.Subfactor

/-! ### The word `e (i + 1) * ⋯ * e (j + 1)` -/

section Word

variable {B : Type*} [Monoid B]

/-- The word with one more factor. -/
theorem word_succ (e : ℕ → B) (i m : ℕ) :
    ((List.Ico (i + 1) (i + (m + 1) + 2)).map e).prod =
      ((List.Ico (i + 1) (i + m + 2)).map e).prod * e (i + m + 2) := by
  rw [show i + (m + 1) + 2 = (i + m + 2) + 1 from rfl, List.Ico.succ_top (by omega),
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- The word with one factor. -/
theorem word_zero (e : ℕ → B) (i : ℕ) :
    ((List.Ico (i + 1) (i + 0 + 2)).map e).prod = e (i + 1) := by
  rw [show i + 0 + 2 = (i + 1) + 1 from rfl, List.Ico.succ_singleton, List.map_singleton,
    List.prod_singleton]

/-- The adjoint of a product of self-adjoint elements is the product in the opposite order. -/
theorem star_prod_eq_reverse_prod [StarMul B] (l : List B) (hl : ∀ x ∈ l, star x = x) :
    star l.prod = l.reverse.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, star_mul, ih fun x hx => hl x (List.mem_cons_of_mem _ hx),
      hl a List.mem_cons_self, List.reverse_cons, List.prod_append, List.prod_singleton]

end Word

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- An element lies in the relative commutant `S' ∩ R` exactly when it lies in `R` and commutes
with every element of `S`. -/
theorem mem_relativeCommutant {S R : StarSubalgebra ℂ B} {x : B} :
    x ∈ relativeCommutant S R ↔ x ∈ R ∧ ∀ s ∈ S, s * x = x * s := by
  rw [relativeCommutant, StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun h s hs => (h s hs).1, fun h s hs => ⟨h s hs, ?_⟩⟩
  exact h (star s) (star_mem hs)

variable (h : IsAlgebraicJonesTower T e tr)

include h

/-- The word starts with `e (i + 1)`. -/
theorem e_mul_word (i m : ℕ) :
    e (i + 1) * ((List.Ico (i + 1) (i + m + 2)).map e).prod =
      ((List.Ico (i + 1) (i + m + 2)).map e).prod := by
  induction m with
  | zero => rw [word_zero, h.e_mul_self]
  | succ m ih => rw [word_succ, ← mul_assoc, ih]

/-- The word ends with `e (i + m + 1)`. -/
theorem word_mul_e (i m : ℕ) :
    ((List.Ico (i + 1) (i + m + 2)).map e).prod * e (i + m + 1) =
      ((List.Ico (i + 1) (i + m + 2)).map e).prod := by
  cases m with
  | zero => rw [word_zero]; exact h.e_mul_self i
  | succ m => rw [word_succ, mul_assoc]; exact congrArg _ (h.e_mul_self (i + m + 1))

/-- `w * star w = τ ^ m • e (i + 1)` for the word `w = e (i + 1) * ⋯ * e (i + m + 1)`. -/
theorem word_mul_star_word (i m : ℕ) :
    ((List.Ico (i + 1) (i + m + 2)).map e).prod * star ((List.Ico (i + 1) (i + m + 2)).map e).prod =
      tr (e 1) ^ m • e (i + 1) := by
  induction m with
  | zero => rw [word_zero, h.star_e, h.e_mul_self, pow_zero, one_smul]
  | succ m ih =>
    set w := ((List.Ico (i + 1) (i + m + 2)).map e).prod with hw
    have h1 : w * e (i + m + 1) = w := word_mul_e h i m
    have h2 : e (i + m + 1) * star w = star w := by
      rw [← h.star_e (i + m), ← star_mul, h1]
    have h3 : e (i + m + 1) * e (i + m + 2) * e (i + m + 1) = tr (e 1) • e (i + m + 1) :=
      h.e_mul_e_succ_mul_e (i + m)
    have h4 : star (e (i + m + 2)) = e (i + m + 2) := h.star_e (i + m + 1)
    have h5 : e (i + m + 2) * e (i + m + 2) = e (i + m + 2) := h.e_mul_self (i + m + 1)
    rw [word_succ, ← hw, star_mul, h4]
    calc w * e (i + m + 2) * (e (i + m + 2) * star w)
        = w * (e (i + m + 2) * e (i + m + 2)) * star w := by simp only [mul_assoc]
      _ = w * e (i + m + 1) * e (i + m + 2) * (e (i + m + 1) * star w) := by rw [h1, h2, h5]
      _ = w * (e (i + m + 1) * e (i + m + 2) * e (i + m + 1)) * star w := by simp only [mul_assoc]
      _ = tr (e 1) ^ (m + 1) • e (i + 1) := by
        rw [h3, mul_smul_comm, smul_mul_assoc, h1, ih, smul_smul, pow_succ']

/-- `star w * w = τ ^ m • e (i + m + 1)` for the word `w = e (i + 1) * ⋯ * e (i + m + 1)`. -/
theorem star_word_mul_word (i m : ℕ) :
    star ((List.Ico (i + 1) (i + m + 2)).map e).prod * ((List.Ico (i + 1) (i + m + 2)).map e).prod =
      tr (e 1) ^ m • e (i + m + 1) := by
  induction m with
  | zero => rw [word_zero, h.star_e, h.e_mul_self, pow_zero, one_smul, add_zero]
  | succ m ih =>
    set w := ((List.Ico (i + 1) (i + m + 2)).map e).prod with hw
    have h3 : e (i + m + 2) * e (i + m + 1) * e (i + m + 2) = tr (e 1) • e (i + m + 2) :=
      h.e_succ_mul_e_mul_e_succ (i + m)
    have h4 : star (e (i + m + 2)) = e (i + m + 2) := h.star_e (i + m + 1)
    rw [word_succ, ← hw, star_mul, h4]
    calc e (i + m + 2) * star w * (w * e (i + m + 2))
        = e (i + m + 2) * (star w * w) * e (i + m + 2) := by simp only [mul_assoc]
      _ = tr (e 1) ^ (m + 1) • e (i + (m + 1) + 1) := by
        rw [ih, mul_smul_comm, smul_mul_assoc, h3, smul_smul, ← pow_succ]; rfl

/-- The word lies in `T (i + m + 2)`. -/
theorem word_mem (i m : ℕ) : ((List.Ico (i + 1) (i + m + 2)).map e).prod ∈ T (i + m + 2) := by
  induction m with
  | zero => rw [word_zero]; exact h.e_mem i
  | succ m ih =>
    rw [word_succ]
    exact mul_mem (h.mono _ ih) (h.e_mem (i + m + 1))

/-- The word commutes with `T i`. -/
theorem commute_word (i m : ℕ) {s : B} (hs : s ∈ T i) :
    s * ((List.Ico (i + 1) (i + m + 2)).map e).prod =
      ((List.Ico (i + 1) (i + m + 2)).map e).prod * s := by
  induction m with
  | zero => rw [word_zero]; exact (h.e_commute i hs).symm
  | succ m ih =>
    have h1 : e (i + m + 2) * s = s * e (i + m + 2) :=
      h.e_commute_of_le (k := i + m + 1) (by omega) hs
    rw [word_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, h1]

/-- The adjoint of the word is `e (j + 1) * e j * ⋯ * e (i + 1)`. -/
theorem star_word (i j : ℕ) : star ((List.Ico (i + 1) (j + 2)).map e).prod =
    ((List.Ico (i + 1) (j + 2)).map e).reverse.prod := by
  refine star_prod_eq_reverse_prod _ fun z hz => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hz
  rw [List.Ico.mem] at hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact h.star_e n

/-! ### Extension of elements of a corner -/

/-- The unit is a finite sum of products `a * e (i + 1) * b` with `a` and `b` in `T (i + 1)`. -/
theorem exists_sum_mul_e_mul_eq_one (i : ℕ) :
    ∃ (n : ℕ) (a b : Fin n → B), (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧
      ∑ k, a k * e (i + 1) * b k = 1 := by
  have h1 : (1 : B) ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (i + 1), ∃ y ∈ T (i + 1), z = x * e (i + 1) * y} := by
    rw [h.span_eq i]
    exact one_mem (T (i + 2))
  obtain ⟨n, c, g, hg⟩ := (Submodule.mem_span_set' (R := ℂ)).1 h1
  choose a ha b hb hab using fun k => (g k).2
  refine ⟨n, fun k => c k • a k, b, fun k => (T (i + 1)).smul_mem (ha k) _, hb, ?_⟩
  rw [← hg]
  exact Finset.sum_congr rfl fun k _ => by rw [hab k, smul_mul_assoc, smul_mul_assoc]

/-- Two elements that commute with `T (i + 1)` and have the same product with `e (i + 1)` are
equal. -/
theorem eq_of_mul_e_eq {i : ℕ} {y y' : B} (hy : ∀ s ∈ T (i + 1), s * y = y * s)
    (hy' : ∀ s ∈ T (i + 1), s * y' = y' * s) (hyy' : y * e (i + 1) = y' * e (i + 1)) : y = y' := by
  obtain ⟨n, a, b, ha, -, hab⟩ := exists_sum_mul_e_mul_eq_one h i
  have key : ∀ v : B, (∀ s ∈ T (i + 1), s * v = v * s) →
      ∑ k, a k * (v * e (i + 1)) * b k = v := fun v hv => by
    calc ∑ k, a k * (v * e (i + 1)) * b k = v * ∑ k, a k * e (i + 1) * b k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [← mul_assoc (a k), hv _ (ha k)]
            simp only [mul_assoc]
      _ = v := by rw [hab, mul_one]
  rw [← key y hy, hyy', key y' hy']

/-- An element `z` of `T l` that commutes with `T i` and satisfies `e (i + 1) * z = z` and
`z * e (i + 1) = z` is `y * e (i + 1)` for an element `y` of `(T (i + 2))' ∩ T l`. -/
theorem exists_mul_e_eq {i l : ℕ} (hl : i + 2 ≤ l) {z : B} (hz : z ∈ T l)
    (hzT : ∀ s ∈ T i, s * z = z * s) (hez : e (i + 1) * z = z) (hze : z * e (i + 1) = z) :
    ∃ y ∈ relativeCommutant (T (i + 2)) (T l), y * e (i + 1) = z := by
  obtain ⟨n, a, b, ha, hb, hab⟩ := exists_sum_mul_e_mul_eq_one h i
  -- the element `z` and the projection can be exchanged around `T (i + 1)`
  have key : ∀ c ∈ T (i + 1), z * c * e (i + 1) = e (i + 1) * c * z := fun c hc => by
    obtain ⟨d, hd, -, hcd⟩ := h.e_mul_mul_e i c hc
    calc z * c * e (i + 1) = z * (e (i + 1) * c * e (i + 1)) := by
          conv_lhs => rw [← hze]
          simp only [mul_assoc]
      _ = d * (z * e (i + 1)) := by rw [hcd, ← mul_assoc, ← hzT d hd, mul_assoc]
      _ = d * (e (i + 1) * z) := by rw [hze, hez]
      _ = e (i + 1) * c * (e (i + 1) * z) := by rw [← mul_assoc, ← hcd, mul_assoc]
      _ = e (i + 1) * c * z := by rw [hez]
  set y : B := ∑ k, a k * z * b k with hy
  have hye : y * e (i + 1) = z := by
    calc y * e (i + 1) = ∑ k, a k * (z * b k * e (i + 1)) := by
          rw [hy, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]
      _ = (∑ k, a k * e (i + 1) * b k) * z := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [key _ (hb k)]; simp only [mul_assoc]
      _ = z := by rw [hab, one_mul]
  have hey : e (i + 1) * y = z := by
    calc e (i + 1) * y = ∑ k, (e (i + 1) * a k * z) * b k := by
          rw [hy, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]
      _ = z * ∑ k, a k * e (i + 1) * b k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [← key _ (ha k)]; simp only [mul_assoc]
      _ = z := by rw [hab, mul_one]
  have hyc : ∀ c ∈ T (i + 1), c * y = y * c := fun c hc => by
    calc c * y = (∑ k, a k * e (i + 1) * b k) * c * y := by rw [hab, one_mul]
      _ = ∑ k, ∑ l, a k * (e (i + 1) * (b k * c * a l) * z) * b l := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hy, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
      _ = ∑ k, ∑ l, a k * (z * (b k * c * a l) * e (i + 1)) * b l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
            rw [key _ (mul_mem (mul_mem (hb k) hc) (ha l))]
      _ = y * c * ∑ k, a k * e (i + 1) * b k := by
          rw [hy, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
      _ = y * c := by rw [hab, mul_one]
  refine ⟨y, mem_relativeCommutant.2 ⟨?_, fun s hs => ?_⟩, hye⟩
  · exact sum_mem fun k _ => mul_mem (mul_mem (h.mono_le (by omega) (ha k)) hz)
      (h.mono_le (by omega) (hb k))
  · have hs' : s ∈ Submodule.span ℂ
        {z : B | ∃ x ∈ T (i + 1), ∃ y ∈ T (i + 1), z = x * e (i + 1) * y} := by
      rw [h.span_eq i]
      exact hs
    clear hs
    induction hs' using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨c, hc, d, hd, rfl⟩ := hs
      calc c * e (i + 1) * d * y = c * (e (i + 1) * y) * d := by
            rw [mul_assoc _ d, hyc d hd]
            simp only [mul_assoc]
        _ = c * y * e (i + 1) * d := by rw [hey, ← hye]; simp only [mul_assoc]
        _ = y * (c * e (i + 1) * d) := by rw [hyc c hc]; simp only [mul_assoc]
    | zero => rw [zero_mul, mul_zero]
    | add s t _ _ hs ht => rw [add_mul, mul_add, hs, ht]
    | smul r s _ hs => rw [smul_mul_assoc, mul_smul_comm, hs]

/-! ### The shift -/

/-- The word `e (i + 1) * ⋯ * e (i + m + 1)` can be cancelled on the right of elements that commute
with `T (i + 1)`. -/
theorem eq_of_mul_word_eq (i m : ℕ) {y y' : B} (hy : ∀ s ∈ T (i + 1), s * y = y * s)
    (hy' : ∀ s ∈ T (i + 1), s * y' = y' * s)
    (hyy' : y * ((List.Ico (i + 1) (i + m + 2)).map e).prod =
      y' * ((List.Ico (i + 1) (i + m + 2)).map e).prod) : y = y' := by
  refine eq_of_mul_e_eq h hy hy' ?_
  have h1 := congrArg (fun v => v * star ((List.Ico (i + 1) (i + m + 2)).map e).prod) hyy'
  simp only [mul_assoc, word_mul_star_word h, mul_smul_comm] at h1
  exact smul_right_injective B (pow_ne_zero m h.tau_ne_zero) h1

/-- For every `x` in `(T i)' ∩ T (i + m)` there is an element `y` of
`(T (i + 2))' ∩ T (i + m + 2)` with `w * x = y * w`, where `w = e (i + 1) * ⋯ * e (i + m + 1)`. -/
theorem exists_shift (i m : ℕ) {x : B} (hx : x ∈ relativeCommutant (T i) (T (i + m))) :
    ∃ y ∈ relativeCommutant (T (i + 2)) (T (i + m + 2)),
      ((List.Ico (i + 1) (i + m + 2)).map e).prod * x =
        y * ((List.Ico (i + 1) (i + m + 2)).map e).prod := by
  set w := ((List.Ico (i + 1) (i + m + 2)).map e).prod with hw
  obtain ⟨hxT, hxc⟩ := mem_relativeCommutant.1 hx
  have hτ : tr (e 1) ^ m ≠ 0 := pow_ne_zero m h.tau_ne_zero
  have hew : e (i + 1) * w = w := e_mul_word h i m
  have hwe : star w * e (i + 1) = star w := by rw [← h.star_e i, ← star_mul, hew]
  have hxe : e (i + m + 1) * x = x * e (i + m + 1) := h.e_commute (i + m) hxT
  have hwT := word_mem h i m
  obtain ⟨y, hy, hye⟩ := exists_mul_e_eq h (i := i) (l := i + m + 2) (by omega)
    (z := (tr (e 1) ^ m)⁻¹ • (w * x * star w))
    ((T _).smul_mem (mul_mem (mul_mem hwT (h.mono_le (by omega) hxT)) (star_mem hwT)) _)
    (fun s hs => by
      have h1 : s * w = w * s := commute_word h i m hs
      have h2 : s * star w = star w * s := by
        have := commute_word h i m (star_mem hs)
        rw [← hw] at this
        simpa using congrArg star this.symm
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      calc s * (w * x * star w) = s * w * x * star w := by simp only [mul_assoc]
        _ = w * (s * x) * star w := by rw [h1]; simp only [mul_assoc]
        _ = w * x * (s * star w) := by rw [hxc s hs]; simp only [mul_assoc]
        _ = w * x * star w * s := by rw [h2]; simp only [mul_assoc])
    (by rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hew])
    (by rw [smul_mul_assoc, mul_assoc, hwe])
  refine ⟨y, hy, ?_⟩
  calc w * x = w * e (i + m + 1) * x := by rw [word_mul_e h i m]
    _ = (tr (e 1) ^ m)⁻¹ • (w * x * (tr (e 1) ^ m • e (i + m + 1))) := by
      rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hτ, one_smul, mul_assoc, hxe, mul_assoc]
    _ = (tr (e 1) ^ m)⁻¹ • (w * x * star w) * w := by
      rw [← star_word_mul_word h i m, ← hw, smul_mul_assoc, mul_assoc (w * x)]
    _ = y * w := by rw [← hye, mul_assoc, hew]

/-- Every `v` in `T (j + 2)` satisfies `e (j + 1) * v * e (j + 1) = x * e (j + 1)` for an element
`x` of `T j`. -/
theorem exists_e_mul_mul_e_eq (j : ℕ) {v : B} (hv : v ∈ T (j + 2)) :
    ∃ x ∈ T j, e (j + 1) * v * e (j + 1) = x * e (j + 1) := by
  have hv' : v ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (j + 1), ∃ y ∈ T (j + 1), z = x * e (j + 1) * y} := by
    rw [h.span_eq j]
    exact hv
  clear hv
  induction hv' using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c, hc, d, hd, rfl⟩ := hv
    obtain ⟨c', hc', -, hce⟩ := h.e_mul_mul_e j c hc
    obtain ⟨d', hd', -, hde⟩ := h.e_mul_mul_e j d hd
    refine ⟨c' * d', mul_mem hc' hd', ?_⟩
    calc e (j + 1) * (c * e (j + 1) * d) * e (j + 1)
        = e (j + 1) * c * e (j + 1) * d * e (j + 1) := by simp only [mul_assoc]
      _ = c' * (e (j + 1) * d * e (j + 1)) := by rw [hce]; simp only [mul_assoc]
      _ = c' * d' * e (j + 1) := by rw [hde, mul_assoc]
  | zero => exact ⟨0, zero_mem _, by rw [mul_zero, zero_mul]⟩
  | add s t _ _ hs ht =>
    obtain ⟨x, hx, hxe⟩ := hs
    obtain ⟨x', hx', hxe'⟩ := ht
    exact ⟨x + x', add_mem hx hx', by rw [mul_add, add_mul, hxe, hxe', add_mul]⟩
  | smul r s _ hs =>
    obtain ⟨x, hx, hxe⟩ := hs
    exact ⟨r • x, (T j).smul_mem hx r, by rw [mul_smul_comm, smul_mul_assoc, hxe, smul_mul_assoc]⟩

/-- For every `y` in `(T (i + 2))' ∩ T (i + m + 2)` there is an element `x` of
`(T i)' ∩ T (i + m)` with `w * x = y * w`, where `w = e (i + 1) * ⋯ * e (i + m + 1)`. -/
theorem exists_shift_eq (i m : ℕ) {y : B}
    (hy : y ∈ relativeCommutant (T (i + 2)) (T (i + m + 2))) :
    ∃ x ∈ relativeCommutant (T i) (T (i + m)),
      ((List.Ico (i + 1) (i + m + 2)).map e).prod * x =
        y * ((List.Ico (i + 1) (i + m + 2)).map e).prod := by
  set w := ((List.Ico (i + 1) (i + m + 2)).map e).prod with hw
  obtain ⟨hyT, hyc⟩ := mem_relativeCommutant.1 hy
  have hτ : tr (e 1) ^ m ≠ 0 := pow_ne_zero m h.tau_ne_zero
  have hwe : w * e (i + m + 1) = w := word_mul_e h i m
  have hew : e (i + m + 1) * star w = star w := by rw [← h.star_e (i + m), ← star_mul, hwe]
  have hwT := word_mem h i m
  have hv : star w * y * w ∈ T (i + m + 2) := mul_mem (mul_mem (star_mem hwT) hyT) hwT
  obtain ⟨x, hx, hxe⟩ := exists_e_mul_mul_e_eq h (i + m) hv
  have hxv : x * e (i + m + 1) = star w * y * w := by
    rw [← hxe, ← mul_assoc, ← mul_assoc, hew, mul_assoc _ w, hwe]
  have hvc : ∀ s ∈ T i, s * (star w * y * w) = star w * y * w * s := fun s hs => by
    have h1 : s * w = w * s := commute_word h i m hs
    have h2 : s * star w = star w * s := by
      have := commute_word h i m (star_mem hs)
      rw [← hw] at this
      simpa using congrArg star this.symm
    calc s * (star w * y * w) = s * star w * y * w := by simp only [mul_assoc]
      _ = star w * (s * y) * w := by rw [h2]; simp only [mul_assoc]
      _ = star w * y * (s * w) := by rw [hyc s (h.mono_le (by omega) hs)]; simp only [mul_assoc]
      _ = star w * y * w * s := by rw [h1]; simp only [mul_assoc]
  have hxc : ∀ s ∈ T i, s * x = x * s := fun s hs => by
    have hsT : s ∈ T (i + m) := h.mono_le (by omega) hs
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e (i + m)
      (h.mono _ (sub_mem (mul_mem hsT hx) (mul_mem hx hsT))) ?_)
    rw [sub_mul, mul_assoc, hxv, hvc s hs, mul_assoc x, ← h.e_commute (i + m) hsT, ← mul_assoc,
      hxv, sub_self]
  refine ⟨(tr (e 1) ^ m)⁻¹ • x, mem_relativeCommutant.2
    ⟨(T _).smul_mem hx _, fun s hs => by rw [mul_smul_comm, smul_mul_assoc, hxc s hs]⟩, ?_⟩
  calc w * ((tr (e 1) ^ m)⁻¹ • x) = (tr (e 1) ^ m)⁻¹ • (w * (e (i + m + 1) * x)) := by
        rw [mul_smul_comm, ← mul_assoc, hwe]
    _ = (tr (e 1) ^ m)⁻¹ • (w * star w * y * w) := by
        rw [h.e_commute (i + m) hx, hxv]
        simp only [mul_assoc]
    _ = e (i + 1) * y * w := by
        rw [word_mul_star_word h i m, smul_mul_assoc, smul_mul_assoc, smul_smul,
          inv_mul_cancel₀ hτ, one_smul]
    _ = y * w := by rw [hyc _ (h.e_mem i), mul_assoc, e_mul_word h i m]

/-- For `i ≤ j` there is an isomorphism `φ` of the star-algebra `(T i)' ∩ T j` onto
`(T (i + 2))' ∩ T (j + 2)` with `w * x = φ x * w` for all `x`, where
`w = e (i + 1) * ⋯ * e (j + 1)`. -/
theorem exists_starAlgEquiv_shift {i j : ℕ} (hij : i ≤ j) :
    ∃ φ : relativeCommutant (T i) (T j) ≃⋆ₐ[ℂ] relativeCommutant (T (i + 2)) (T (j + 2)),
      ∀ x : relativeCommutant (T i) (T j), ((List.Ico (i + 1) (j + 2)).map e).prod * (x : B) =
        (φ x : B) * ((List.Ico (i + 1) (j + 2)).map e).prod := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  set w := ((List.Ico (i + 1) (i + m + 2)).map e).prod with hw
  choose f hf hfw using fun x : relativeCommutant (T i) (T (i + m)) => exists_shift h i m x.2
  have hcomm : ∀ y ∈ relativeCommutant (T (i + 2)) (T (i + m + 2)), ∀ s ∈ T (i + 1),
      s * y = y * s := fun y hy s hs => (mem_relativeCommutant.1 hy).2 s (h.mono _ hs)
  -- elements with the same product with the word are equal
  have huniq : ∀ x : relativeCommutant (T i) (T (i + m)),
      ∀ y ∈ relativeCommutant (T (i + 2)) (T (i + m + 2)), w * x = y * w → f x = y :=
    fun x y hy hxy => eq_of_mul_word_eq h i m (hcomm _ (hf x)) (hcomm y hy)
      (by rw [← hw, ← hxy, ← hfw x])
  have hstar : ∀ x : relativeCommutant (T i) (T (i + m)), w * star (x : B) = star (f x) * w := by
    intro x
    have hτ : tr (e 1) ^ m ≠ 0 := pow_ne_zero m h.tau_ne_zero
    have hxT := (mem_relativeCommutant.1 x.2).1
    have hyc := (mem_relativeCommutant.1 (hf x)).2
    have h1 : star (x : B) * star w = star w * star (f x) := by
      rw [← star_mul, ← star_mul]; exact congrArg star (hfw x)
    have h2 : w * star (x : B) * star w * w = w * star w * star (f x) * w := by
      rw [mul_assoc w, h1]; simp only [mul_assoc]
    have h3 : w * star (x : B) * star w * w = tr (e 1) ^ m • (w * star (x : B)) := by
      rw [mul_assoc _ (star w), star_word_mul_word h i m, mul_smul_comm, mul_assoc,
        ← h.e_commute (i + m) (star_mem hxT), ← mul_assoc, word_mul_e h i m]
    have h4 : w * star w * star (f x) * w = tr (e 1) ^ m • (star (f x) * w) := by
      rw [word_mul_star_word h i m, smul_mul_assoc, smul_mul_assoc]
      congr 1
      have h5 : e (i + 1) * star (f x) = star (f x) * e (i + 1) := by
        have := congrArg star (hyc _ (h.e_mem i))
        rw [star_mul, star_mul, h.star_e] at this
        exact this.symm
      rw [h5, mul_assoc, e_mul_word h i m]
    exact smul_right_injective B hτ (h3.symm.trans (h2.trans h4))
  let φ : relativeCommutant (T i) (T (i + m)) →⋆ₐ[ℂ]
      relativeCommutant (T (i + 2)) (T (i + m + 2)) :=
    { toFun := fun x => ⟨f x, hf x⟩
      map_one' := Subtype.ext (huniq 1 1 (one_mem _) (by simp))
      map_mul' := fun x y => Subtype.ext (huniq _ _ (mul_mem (hf x) (hf y)) (by
        change w * ((x : B) * y) = f x * f y * w
        rw [← mul_assoc, hfw x, mul_assoc, hfw y, mul_assoc]))
      map_zero' := Subtype.ext (huniq 0 0 (zero_mem _) (by simp))
      map_add' := fun x y => Subtype.ext (huniq _ _ (add_mem (hf x) (hf y)) (by
        change w * ((x : B) + y) = (f x + f y) * w
        rw [mul_add, hfw x, hfw y, add_mul]))
      commutes' := fun r => Subtype.ext (huniq _ _ (algebraMap_mem _ r) (by
        change w * algebraMap ℂ B r = algebraMap ℂ B r * w
        exact (Algebra.commutes r w).symm))
      map_star' := fun x => Subtype.ext (huniq _ _ (star_mem (hf x)) (hstar x)) }
  refine ⟨StarAlgEquiv.ofBijective φ ⟨?_, ?_⟩, fun x => hfw x⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : f x = 0 := congrArg Subtype.val hx
    have h2 : w * (x : B) = 0 := by rw [hfw x, h1, zero_mul]
    have h3 : e (i + m + 1) * (x : B) = 0 := by
      have h4 : tr (e 1) ^ m • (e (i + m + 1) * (x : B)) = 0 := by
        rw [← smul_mul_assoc, ← star_word_mul_word h i m, mul_assoc, ← hw, h2, mul_zero]
      exact (smul_eq_zero_iff_right (pow_ne_zero m h.tau_ne_zero)).1 h4
    have hxT := (mem_relativeCommutant.1 x.2).1
    rw [h.e_commute (i + m) hxT] at h3
    exact Subtype.ext (h.eq_zero_of_mul_e (i + m) (h.mono _ hxT) h3)
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := exists_shift_eq h i m hy
    exact ⟨⟨x, hx⟩, Subtype.ext (huniq ⟨x, hx⟩ y hy hxy)⟩

end Published.Subfactor.CanonicalShift

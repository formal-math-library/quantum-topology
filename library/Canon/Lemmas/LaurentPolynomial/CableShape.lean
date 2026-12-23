/-
The shape of the Laurent polynomial of a cable.
-/
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The shape of the Laurent polynomial of a cable

Let `P` be the symmetric Laurent polynomial with value one at `1` that is associated to
`D(T^q) (T^(pq) - 1) (T - 1) / ((T^p - 1) (T^q - 1))`, as the Alexander polynomial of a cable is
in terms of that of its companion.  Write `S_f(n)` for the sum of the coefficients of `f` up to
the exponent `n`, and `2 g = (p - 1) (q - 1)`.  Then `S_P (q j - g) = S_D j`.

A symmetric polynomial with value one at `1` has coefficients `0`, `± 1` of alternating sign with
top coefficient `1` exactly when all these partial sums are `0` or `1`; so `D` has this shape when
`P` has it.  For `D = 1` the top exponent of `P` is `g`.

## Main results

* `LaurentPolynomial.cable_identity`
* `LaurentPolynomial.shape_of_cable`
* `LaurentPolynomial.isGreatest_of_cable_one`
-/

noncomputable section

namespace LaurentPolynomial

open scoped LaurentPolynomial
open Finset

/-- The sum of the coefficients up to the exponent `n`. -/
def prefixSum (n : ℤ) : ℤ[T;T⁻¹] →+ ℤ where
  toFun f := f.coeff.sum fun a c => if a ≤ n then c else 0
  map_zero' := by simp
  map_add' f h := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) fun a c c' => by split_ifs <;> simp

/-- The partial sum of a monomial. -/
theorem prefixSum_single (n a c : ℤ) :
    prefixSum n (AddMonoidAlgebra.single a c) = if a ≤ n then c else 0 := by
  change (AddMonoidAlgebra.single a c).coeff.sum (fun a c => if a ≤ n then c else 0) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

/-- Consecutive partial sums differ by a coefficient. -/
theorem prefixSum_sub_prefixSum (f : ℤ[T;T⁻¹]) (n : ℤ) :
    prefixSum n f - prefixSum (n - 1) f = f.coeff n := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← hf, ← hh]
    abel
  | single a c =>
    rw [prefixSum_single, prefixSum_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> omega

/-- Multiplication by `T ^ k` shifts the partial sums. -/
theorem prefixSum_T_mul (f : ℤ[T;T⁻¹]) (n k : ℤ) :
    prefixSum n (T k * f) = prefixSum (n - k) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh => rw [mul_add, map_add, map_add, hf, hh]
  | single a c =>
    rw [T, AddMonoidAlgebra.single_mul_single, one_mul, prefixSum_single, prefixSum_single]
    split_ifs <;> omega

/-- The partial sums vanish below the support. -/
theorem prefixSum_eq_zero {f : ℤ[T;T⁻¹]} {n : ℤ} (h : ∀ a, f.coeff a ≠ 0 → n < a) :
    prefixSum n f = 0 := by
  refine Finset.sum_eq_zero fun a ha => ?_
  exact if_neg (not_le.2 (h a (Finsupp.mem_support_iff.1 ha)))

/-- The support of a Laurent polynomial is bounded on both sides. -/
theorem exists_support_bound (f : ℤ[T;T⁻¹]) : ∃ N : ℕ, ∀ a, f.coeff a ≠ 0 → a.natAbs ≤ N :=
  ⟨f.coeff.support.sup Int.natAbs, fun _ ha =>
    Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 ha)⟩

/-- The partial sums do not change across zero coefficients. -/
theorem prefixSum_add_natCast {f : ℤ[T;T⁻¹]} {a : ℤ} (m : ℕ)
    (h : ∀ x, a < x → x ≤ a + m → f.coeff x = 0) : prefixSum (a + m) f = prefixSum a f := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := prefixSum_sub_prefixSum f (a + ((m + 1 : ℕ) : ℤ))
    rw [h _ (by omega) le_rfl, sub_eq_zero,
      show a + ((m + 1 : ℕ) : ℤ) - 1 = a + m by omega] at h1
    rw [h1, ih fun x h0 h2 => h x h0 (by omega)]

/-! ### The shape and the partial sums -/

/-- For a symmetric polynomial with coefficients `0`, `± 1` of alternating sign and top
coefficient `1` all partial sums are `0` or `1`. -/
theorem prefixSum_mem_of_shape {f : ℤ[T;T⁻¹]} (hsymm : invert f = f)
    (hmem : ∀ i, f.coeff i ∈ ({-1, 0, 1} : Set ℤ))
    (halt : ∀ a b : ℤ, a < b → f.coeff a ≠ 0 → f.coeff b ≠ 0 →
      (∀ x : ℤ, a < x → x < b → f.coeff x = 0) → f.coeff a * f.coeff b < 0)
    (htop : ∃ d : ℤ, IsGreatest {i : ℤ | f.coeff i ≠ 0} d ∧ f.coeff d = 1) (n : ℤ) :
    prefixSum n f = 0 ∨ prefixSum n f = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hc : ∀ i, f.coeff (-i) = f.coeff i := fun i => by rw [← invert_apply f i, hsymm]
  obtain ⟨d, ⟨-, hmax⟩, hd1⟩ := htop
  have hlow : ∀ x, f.coeff x ≠ 0 → -d ≤ x := fun x hx => by
    have := hmax (show -x ∈ {i : ℤ | f.coeff i ≠ 0} by simpa [hc] using hx)
    omega
  suffices h : ∀ m : ℕ, ((∀ x ≤ -d - 1 + m, f.coeff x = 0) ∧ prefixSum (-d - 1 + m) f = 0) ∨
      ∃ a ≤ -d - 1 + (m : ℤ), f.coeff a ≠ 0 ∧
        (∀ x, a < x → x ≤ -d - 1 + m → f.coeff x = 0) ∧
          (f.coeff a = 1 ∧ prefixSum (-d - 1 + m) f = 1 ∨
            f.coeff a = -1 ∧ prefixSum (-d - 1 + m) f = 0) by
    rcases le_or_gt (-d - 1) n with hn | hn
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -d - 1 + m := ⟨(n - (-d - 1)).toNat, by omega⟩
      subst hm
      rcases h m with ⟨-, h⟩ | ⟨a, -, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩
      exacts [Or.inl h, Or.inr h, Or.inl h]
    · exact Or.inl (prefixSum_eq_zero fun a ha => by have := hlow a ha; omega)
  intro m
  induction m with
  | zero =>
    refine Or.inl ⟨fun x hx => ?_, prefixSum_eq_zero fun a ha => by have := hlow a ha; omega⟩
    by_contra h
    have := hlow x h
    omega
  | succ m ih =>
    set v : ℤ := -d - 1 + m with hv
    have hv' : -d - 1 + ((m + 1 : ℕ) : ℤ) = v + 1 := by omega
    rw [hv']
    have hstep := prefixSum_sub_prefixSum f (v + 1)
    rw [add_sub_cancel_right] at hstep
    by_cases hcv : f.coeff (v + 1) = 0
    · rcases ih with ⟨hz, hs⟩ | ⟨a, ha, hca, hz, hs⟩
      · refine Or.inl ⟨fun x hx => ?_, by omega⟩
        rcases hx.lt_or_eq with hx | rfl
        exacts [hz x (by omega), hcv]
      · refine Or.inr ⟨a, by omega, hca, fun x h0 hx => ?_, by omega⟩
        rcases hx.lt_or_eq with hx | rfl
        exacts [hz x h0 (by omega), hcv]
    · refine Or.inr ⟨v + 1, le_rfl, hcv, fun x h0 hx => absurd hx h0.not_ge, ?_⟩
      rcases ih with ⟨hz, hs⟩ | ⟨a, ha, hca, hz, hs⟩
      · have hd : v + 1 = -d := by
          have h1 := hlow _ hcv
          by_contra hne
          have h2 := hz (-d) (by omega)
          rw [hc, hd1] at h2
          omega
        have h1 : f.coeff (v + 1) = 1 := by rw [hd, hc, hd1]
        omega
      · have h := halt a (v + 1) (by omega) hca hcv fun x h0 hx => hz x h0 (by omega)
        rcases hmem (v + 1) with hb | hb | hb <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | omega | (rw [h1, hb] at h; norm_num at h)

/-- A symmetric polynomial whose partial sums are all `0` or `1`, not all zero, has coefficients
`0`, `± 1` of alternating sign and top coefficient `1`. -/
theorem shape_of_prefixSum_mem {f : ℤ[T;T⁻¹]} (hsymm : invert f = f) (hne : f ≠ 0)
    (h : ∀ n, prefixSum n f = 0 ∨ prefixSum n f = 1) :
    (∀ i, f.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ a b : ℤ, a < b → f.coeff a ≠ 0 → f.coeff b ≠ 0 →
        (∀ x : ℤ, a < x → x < b → f.coeff x = 0) → f.coeff a * f.coeff b < 0) ∧
      ∃ d : ℤ, IsGreatest {i : ℤ | f.coeff i ≠ 0} d ∧ f.coeff d = 1 := by
  have hstep := prefixSum_sub_prefixSum f
  refine ⟨fun i => ?_, fun a b hab ha hb hz => ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have := hstep i
    rcases h i with h1 | h1 <;> rcases h (i - 1) with h2 | h2 <;> omega
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, b - 1 = a + m := ⟨(b - 1 - a).toNat, by omega⟩
    have h0 : prefixSum (b - 1) f = prefixSum a f := by
      rw [hm]
      exact prefixSum_add_natCast m fun x h1 h2 => hz x h1 (by omega)
    have hA := hstep a
    have hB := hstep b
    rcases h a with h1 | h1 <;> rcases h (a - 1) with h2 | h2 <;> rcases h b with h3 | h3 <;>
      first
        | omega
        | (rw [← hA, ← hB, h0, h1, h2, h3]; norm_num)
  · have hne' : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact fun h0 => hne (LaurentPolynomial.ext fun a => by simp [h0])
    set d := f.coeff.support.max' hne'
    have hd : f.coeff d ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ _)
    have hle : ∀ x, f.coeff x ≠ 0 → x ≤ d := fun x hx =>
      Finset.le_max' _ x (Finsupp.mem_support_iff.2 hx)
    refine ⟨d, ⟨hd, hle⟩, ?_⟩
    have hc : ∀ i, f.coeff (-i) = f.coeff i := fun i => by rw [← invert_apply f i, hsymm]
    have h0 : prefixSum (-d - 1) f = 0 := prefixSum_eq_zero fun a ha => by
      have := hle (-a) (by rwa [hc])
      omega
    have h1 := hstep (-d)
    rw [h0, sub_zero, hc] at h1
    rcases h (-d) with h2 | h2 <;> omega

/-! ### The polynomial of a cable -/

/-- `(1 + T^p + ⋯ + T^((n-1)p)) (T^p - 1) = T^(np) - 1`. -/
theorem geom_T_mul (p : ℤ) (n : ℕ) :
    (∑ i ∈ range n, (T ((i : ℤ) * p) : ℤ[T;T⁻¹])) * (T p - 1) = T ((n : ℤ) * p) - 1 := by
  simpa [T_pow] using geom_sum_mul (T p : ℤ[T;T⁻¹]) n

/-- Inverting `1 + T + ⋯ + T^(n-1)` shifts it. -/
theorem invert_geom (n : ℕ) :
    invert (∑ i ∈ range n, (T (i : ℤ) : ℤ[T;T⁻¹])) =
      T (1 - n) * ∑ i ∈ range n, T (i : ℤ) := by
  rw [map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [invert_T, ← T_add]
  congr 1
  omega

/-- Substituting `T ^ q` commutes with inverting `T`. -/
theorem invert_mapDomain_mul_left (q : ℤ) (f : ℤ[T;T⁻¹]) :
    invert (AddMonoidAlgebra.mapDomain (fun j => q * j) f) =
      AddMonoidAlgebra.mapDomain (fun j => q * j) (invert f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh => simp only [AddMonoidAlgebra.mapDomain_add, map_add, hf, hh]
  | single a c =>
    rw [single_eq_C_mul_T, map_mul, invert_C, invert_T, ← single_eq_C_mul_T,
      ← single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
      single_eq_C_mul_T, map_mul, invert_C, invert_T, ← single_eq_C_mul_T, mul_neg]

/-- Substituting `T ^ q` does not change the value at one. -/
theorem eval₂_one_mapDomain_mul_left (q : ℤ) (f : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id ℤ) 1 (AddMonoidAlgebra.mapDomain (fun j => q * j) f) =
      eval₂ (RingHom.id ℤ) 1 f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh => simp only [AddMonoidAlgebra.mapDomain_add, map_add, hf, hh]
  | single a c =>
    rw [AddMonoidAlgebra.mapDomain_single, single_eq_C_mul_T, single_eq_C_mul_T, eval₂_C_mul_T,
      eval₂_C_mul_T]
    simp

/-- The value of `1 + T^p + ⋯ + T^((n-1)p)` at one is `n`. -/
theorem eval₂_one_geom (p : ℤ) (n : ℕ) :
    eval₂ (RingHom.id ℤ) 1 (∑ i ∈ range n, (T ((i : ℤ) * p) : ℤ[T;T⁻¹])) = n := by
  rw [map_sum]
  simp [eval₂_T]

/-- **The identity of a cable.**  A symmetric `P` with value one at `1` that is associated to
`D(T^q) (T^(pq) - 1) (T - 1) / ((T^p - 1) (T^q - 1))`, for `D` symmetric with value one at `1`,
satisfies `P (1 - T^q) = (1 - T) T^(-g) D(T^q) (1 + T^p + ⋯ + T^((q-1)p))`. -/
theorem cable_identity {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {g : ℤ}
    (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) {D P : ℤ[T;T⁻¹]}
    (hD : invert D = D) (hD1 : eval₂ (RingHom.id ℤ) 1 D = 1)
    (hP : invert P = P) (hP1 : eval₂ (RingHom.id ℤ) 1 P = 1)
    (h : Associated (P * ((T (p : ℤ) - 1) * (T (q : ℤ) - 1)))
      (AddMonoidAlgebra.mapDomain (fun j => (q : ℤ) * j) D *
        ((T ((p : ℤ) * q) - 1) * (T 1 - 1)))) :
    P * (1 - T (q : ℤ)) = (1 - T 1) * (T (-g) * (AddMonoidAlgebra.mapDomain
      (fun j => (q : ℤ) * j) D * ∑ i ∈ range q, T ((i : ℤ) * p))) := by
  set Dq := AddMonoidAlgebra.mapDomain (fun j => (q : ℤ) * j) D with hDq
  set G : ℕ → ℤ[T;T⁻¹] := fun n => ∑ i ∈ range n, T (i : ℤ)
  set H : ℤ[T;T⁻¹] := ∑ i ∈ range q, T ((i : ℤ) * p)
  have hT : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h0 => by
    have := T_injective (R := ℤ) ((sub_eq_zero.1 h0).trans T_zero.symm)
    omega
  have hG : ∀ n : ℕ, G n * (T 1 - 1) = T (n : ℤ) - 1 := fun n => by
    simpa using geom_T_mul 1 n
  have hGeval : ∀ n : ℕ, eval₂ (RingHom.id ℤ) 1 (G n) = n := fun n => by
    simp [G, eval₂_T]
  have hGinv : ∀ n : ℕ, invert (G n) = T (1 - n) * G n := invert_geom
  have hDqinv : invert Dq = Dq := by rw [hDq, invert_mapDomain_mul_left, hD]
  have hDq1 : eval₂ (RingHom.id ℤ) 1 Dq = 1 := by
    rw [hDq, eval₂_one_mapDomain_mul_left, hD1]
  have hpq : G (p * q) = H * G p := by
    apply mul_right_cancel₀ hT
    rw [mul_assoc H, hG, hG, geom_T_mul (p : ℤ) q]
    congr 2
    push_cast
    ring
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hq0 : (q : ℤ) ≠ 0 := by omega
  -- cancel `(T - 1) ^ 2`
  rw [← hG, ← hG, ← Nat.cast_mul, ← hG,
    show P * (G p * (T 1 - 1) * (G q * (T 1 - 1))) =
      P * (G p * G q) * ((T 1 - 1) * (T 1 - 1)) by ring,
    show Dq * (G (p * q) * (T 1 - 1) * (T 1 - 1)) =
      Dq * G (p * q) * ((T 1 - 1) * (T 1 - 1)) by ring] at h
  obtain ⟨u, hu⟩ := h.of_mul_right (Associated.refl _) (mul_ne_zero hT hT)
  obtain ⟨k, hk⟩ := int_isUnit_iff.1 u.isUnit
  -- the sign is `+ 1`
  have hpos : (u : ℤ[T;T⁻¹]) = T k := hk.resolve_right fun hneg => by
    have h1 := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hu
    simp only [hneg, map_mul, map_neg, eval₂_T, one_zpow, Units.val_one, hP1, hDq1, hGeval] at h1
    push_cast at h1
    have : (p : ℤ) * q ≠ 0 := mul_ne_zero hp0 hq0
    omega
  rw [hpos] at hu
  -- the shift is `g`
  have hne : Dq * G (p * q) ≠ 0 := fun h0 => by
    have h1 := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h0
    simp only [map_mul, hDq1, hGeval, map_zero, one_mul] at h1
    push_cast at h1
    exact mul_ne_zero hp0 hq0 h1
  have hinv := congrArg invert hu
  simp only [map_mul, invert_T, hP, hDqinv, hGinv] at hinv
  have hk2 : k = g := by
    have h2 : (T (1 - (p : ℤ) + (1 - q) + -k) : ℤ[T;T⁻¹]) * (P * (G p * G q) * T k) =
        T (1 - ((p * q : ℕ) : ℤ) + k) * (Dq * G (p * q)) := by
      rw [T_add, T_add, T_add]
      linear_combination (T k : ℤ[T;T⁻¹]) * hinv
    rw [hu] at h2
    have := T_injective (R := ℤ) (mul_right_cancel₀ hne h2)
    push_cast at this
    linarith
  rw [hk2, hpq] at hu
  have hGp : G p ≠ 0 := fun h0 => by
    have h1 := hGeval p
    rw [h0, map_zero] at h1
    exact hp0 h1.symm
  have hu' : P * G q = T (-g) * (Dq * H) := by
    apply mul_right_cancel₀ hGp
    have hTg : (T g * T (-g) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
    linear_combination (T (-g) : ℤ[T;T⁻¹]) * hu - P * G q * G p * hTg
  linear_combination (1 - T 1 : ℤ[T;T⁻¹]) * hu' + P * hG q

/-- The coefficient of `T ^ (q j - g)` in `T^(-g) D(T^q) (1 + T^p + ⋯ + T^((q-1)p))` is that of
`T ^ j` in `D`. -/
theorem coeff_cable_rhs {p q : ℕ} (hpq : p.Coprime q) (hq : 1 ≤ q) (g j : ℤ) (D : ℤ[T;T⁻¹]) :
    (T (-g) * (AddMonoidAlgebra.mapDomain (fun j => (q : ℤ) * j) D *
      ∑ i ∈ range q, T ((i : ℤ) * p))).coeff ((q : ℤ) * j - g) = D.coeff j := by
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh =>
    simp only [AddMonoidAlgebra.mapDomain_add, add_mul, mul_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hh]
  | single a c =>
    simp only [AddMonoidAlgebra.mapDomain_single, T, Finset.mul_sum,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, one_mul, mul_one]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hq)]
    · refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · exact mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) (by
          simp only [Nat.cast_zero, zero_mul, add_zero] at h
          linarith)
      · subst h
        push_cast
        ring
    · intro i hi h0
      refine if_neg fun h => h0 ?_
      have hdvd : (q : ℤ) ∣ (i : ℤ) * p := ⟨j - a, by linarith⟩
      have h1 : q ∣ i := hpq.symm.dvd_of_dvd_mul_right (by exact_mod_cast hdvd)
      exact Nat.eq_zero_of_dvd_of_lt h1 (Finset.mem_range.1 hi)

/-- The partial sum of the polynomial of a cable at `q j - g` is that of `D` at `j`. -/
theorem prefixSum_cable {p q : ℕ} (hpq : p.Coprime q) (hq : 1 ≤ q) {g : ℤ} {D P : ℤ[T;T⁻¹]}
    (h : P * (1 - T (q : ℤ)) = (1 - T 1) * (T (-g) * (AddMonoidAlgebra.mapDomain
      (fun j => (q : ℤ) * j) D * ∑ i ∈ range q, T ((i : ℤ) * p)))) (j : ℤ) :
    prefixSum ((q : ℤ) * j - g) P = prefixSum j D := by
  set X := T (-g) * (AddMonoidAlgebra.mapDomain (fun j => (q : ℤ) * j) D *
    ∑ i ∈ range q, T ((i : ℤ) * p)) with hX
  have hstep : ∀ j : ℤ, prefixSum ((q : ℤ) * j - g) P - prefixSum j D =
      prefixSum ((q : ℤ) * (j - 1) - g) P - prefixSum (j - 1) D := fun j => by
    have h1 := congrArg (prefixSum ((q : ℤ) * j - g)) h
    rw [mul_sub, mul_one, sub_mul, one_mul, map_sub, map_sub, mul_comm P, prefixSum_T_mul P,
      prefixSum_T_mul X, prefixSum_sub_prefixSum, hX, coeff_cable_rhs hpq hq,
      ← prefixSum_sub_prefixSum D j,
      show (q : ℤ) * j - g - q = q * (j - 1) - g by ring] at h1
    linarith
  have hdown : ∀ m : ℕ, prefixSum ((q : ℤ) * j - g) P - prefixSum j D =
      prefixSum ((q : ℤ) * (j - m) - g) P - prefixSum (j - m) D := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, hstep]
      push_cast
      ring_nf
  obtain ⟨N, hN⟩ := exists_support_bound P
  obtain ⟨M, hM⟩ := exists_support_bound D
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j - m < -(N : ℤ) - M - g.natAbs :=
    ⟨(j + N + M + g.natAbs).toNat + 1, by omega⟩
  have h1 := hdown m
  rw [prefixSum_eq_zero (f := P) (n := (q : ℤ) * (j - m) - g) fun a ha => ?_,
    prefixSum_eq_zero (f := D) (n := j - m) fun a ha => ?_] at h1
  · linarith
  · have := hM a ha
    omega
  · have := hN a ha
    have h2 : (q : ℤ) * (j - m) ≤ j - m := by
      have : (1 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith
    omega

/-- **The companion inherits the shape.**  If the polynomial `P` of a cable has coefficients `0`,
`± 1` of alternating sign with top coefficient `1`, then so has that of the companion `D`. -/
theorem shape_of_cable {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p.Coprime q) {g : ℤ}
    (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) {D P : ℤ[T;T⁻¹]}
    (hD : invert D = D) (hD1 : eval₂ (RingHom.id ℤ) 1 D = 1)
    (hP : invert P = P) (hP1 : eval₂ (RingHom.id ℤ) 1 P = 1)
    (h : Associated (P * ((T (p : ℤ) - 1) * (T (q : ℤ) - 1)))
      (AddMonoidAlgebra.mapDomain (fun j => (q : ℤ) * j) D *
        ((T ((p : ℤ) * q) - 1) * (T 1 - 1))))
    (hmem : ∀ i, P.coeff i ∈ ({-1, 0, 1} : Set ℤ))
    (halt : ∀ a b : ℤ, a < b → P.coeff a ≠ 0 → P.coeff b ≠ 0 →
      (∀ x : ℤ, a < x → x < b → P.coeff x = 0) → P.coeff a * P.coeff b < 0)
    (htop : ∃ d : ℤ, IsGreatest {i : ℤ | P.coeff i ≠ 0} d ∧ P.coeff d = 1) :
    (∀ i, D.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ a b : ℤ, a < b → D.coeff a ≠ 0 → D.coeff b ≠ 0 →
        (∀ x : ℤ, a < x → x < b → D.coeff x = 0) → D.coeff a * D.coeff b < 0) ∧
      ∃ d : ℤ, IsGreatest {i : ℤ | D.coeff i ≠ 0} d ∧ D.coeff d = 1 := by
  refine shape_of_prefixSum_mem hD (fun h0 => by simp [h0] at hD1) fun j => ?_
  rw [← prefixSum_cable hpq hq (cable_identity hp hq hg hD hD1 hP hP1 h) j]
  exact prefixSum_mem_of_shape hP hmem halt htop _

/-- Multiplication by `T ^ k` shifts the coefficients. -/
theorem coeff_T_mul_eq (f : ℤ[T;T⁻¹]) (n k : ℤ) : (T k * f).coeff n = f.coeff (n - k) := by
  rw [← prefixSum_sub_prefixSum (T k * f), prefixSum_T_mul, prefixSum_T_mul,
    ← prefixSum_sub_prefixSum f, show n - 1 - k = n - k - 1 by ring]

/-- **The top exponent over a companion with polynomial one** is `g = (p - 1) (q - 1) / 2`, with
coefficient one. -/
theorem isGreatest_of_cable_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {g : ℤ}
    (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) {P : ℤ[T;T⁻¹]}
    (hP : invert P = P) (hP1 : eval₂ (RingHom.id ℤ) 1 P = 1)
    (h : Associated (P * ((T (p : ℤ) - 1) * (T (q : ℤ) - 1)))
      ((T ((p : ℤ) * q) - 1) * (T 1 - 1))) :
    IsGreatest {i : ℤ | P.coeff i ≠ 0} g ∧ P.coeff g = 1 := by
  have hone : AddMonoidAlgebra.mapDomain (fun j => (q : ℤ) * j) (1 : ℤ[T;T⁻¹]) = 1 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single, mul_zero]
  have hid := cable_identity hp hq hg (D := 1) (map_one _) (map_one _) hP hP1
    (by rwa [hone, one_mul])
  rw [hone, one_mul] at hid
  set X : ℤ[T;T⁻¹] := T (-g) * ∑ i ∈ range q, T ((i : ℤ) * p) with hX
  have hXsum : ∀ n, X.coeff n =
      ∑ i ∈ range q, if (i : ℤ) * p - g = n then (1 : ℤ) else 0 := fun n => by
    rw [hX, coeff_T_mul_eq, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [T_apply]
    exact if_congr (by omega) rfl rfl
  have hX0 : ∀ n, ((q : ℤ) - 1) * p - g < n → X.coeff n = 0 := fun n hn => by
    rw [hXsum]
    refine Finset.sum_eq_zero fun i hi => if_neg ?_
    rw [Finset.mem_range] at hi
    have : (i : ℤ) * p ≤ ((q : ℤ) - 1) * p :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  have hX1 : X.coeff (((q : ℤ) - 1) * p - g) = 1 := by
    rw [hXsum, Finset.sum_eq_single_of_mem (q - 1) (Finset.mem_range.2 (by omega))]
    · refine if_pos ?_
      rw [Nat.cast_sub hq, Nat.cast_one]
    · intro i hi hne
      refine if_neg fun e => hne ?_
      have h2 : (i : ℤ) = (q : ℤ) - 1 :=
        mul_right_cancel₀ (show (p : ℤ) ≠ 0 by omega) (by linarith)
      omega
  -- compare coefficients at large exponents
  have hcoeff : ∀ n, P.coeff n - P.coeff (n - q) = X.coeff n - X.coeff (n - 1) := fun n => by
    have h1 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff n) hid
    simpa only [mul_sub, mul_one, sub_mul, one_mul, mul_comm P, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, coeff_T_mul_eq] using h1
  have hlt : ((q : ℤ) - 1) * p - g + 1 - q = g := by linarith
  obtain ⟨N, hN⟩ := exists_support_bound P
  have hbig : ∀ n, g < n → P.coeff n = 0 := by
    intro n hn
    have hstep : ∀ m : ℕ, P.coeff n = P.coeff (n + q * m) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have hge : (0 : ℤ) ≤ q * m := by positivity
        have hh := hcoeff (n + q * ((m + 1 : ℕ) : ℤ))
        rw [hX0 _ (by push_cast; linarith), hX0 _ (by push_cast; linarith),
          show n + (q : ℤ) * ((m + 1 : ℕ) : ℤ) - q = n + q * m by push_cast; ring] at hh
        linarith
    by_contra hne
    rw [hstep (n.natAbs + N + 1)] at hne
    have h1 := hN _ hne
    have h2 : ((n.natAbs + N + 1 : ℕ) : ℤ) ≤ q * ((n.natAbs + N + 1 : ℕ) : ℤ) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)
    omega
  have hg1 : P.coeff g = 1 := by
    have h1 := hcoeff (((q : ℤ) - 1) * p - g + 1)
    rw [hlt, hX0 _ (lt_add_one _), add_sub_cancel_right, hX1, hbig _ (by omega)] at h1
    linarith
  refine ⟨⟨by simp [hg1], fun n hn => ?_⟩, hg1⟩
  by_contra h0
  exact hn (hbig n (not_le.1 h0))

end LaurentPolynomial

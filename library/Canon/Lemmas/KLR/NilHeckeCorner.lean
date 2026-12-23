/-
The corner of the nilHecke ring `R(n i)` at the idempotent `e_{i,n}`.
-/
import Canon.Lemmas.KLR.NilHeckeFactorial
import Canon.Lemmas.KLR.Spanning

/-!
# The corner `e R e` of `R(n i)` at the idempotent `e = e_{i,n}`

Let all strands of `ν` have one colour, so that `R = R(ν)` is a nilHecke ring, and let
`e = x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` be its idempotent (`KLRAlgebra.nilIdem` for `ν = n i`).

* `KLRAlgebra.exists_sum_mul_nilIdem_mul_eq_one`: the two-sided ideal `R e R` is all of `R`,
  in the form `1 = ∑ j, a j * e * b j`.  (The identity is the sum of the `n!` idempotents
  `u j * τ_{w_0} * v j` of `KLRAlgebra.IsNilHecke.exists_dual_bases`, and
  `τ_{w_0} = τ_{w_0} * e`.)
* `KLRAlgebra.longCross_mul_of_mem_grading`: when the dots have positive degree, `τ_{w_0}` kills
  the elements of negative degree from the left, and `τ_{w_0} y` is a scalar multiple of
  `τ_{w_0}` for `y` of degree `0`.  (By the spanning set
  `KLRAlgebra.span_crossWords_mul_dotWord`, `y` is a combination of products `w p` of a word `w`
  in the crossings and a monomial `p` in the dots of the same degree; `τ_{w_0} w = 0` unless
  `w = 1`, and there is no monomial of negative degree.)
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

section OneColour

variable {ν : Multiset I} (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y)

include h

/-- If all strands have the same colour, `τ_{w_0} τ_a = 0` for every natural number `a`. -/
theorem longCross_mul_tau (a : ℕ) : longCross Q ν * tau Q ν a = 0 := by
  by_cases ha : a < Multiset.card ν - 1
  · rw [tau_of_lt Q ha]
    exact longCross_mul_crossSum Q h _
  · rw [tau_of_not_lt Q ha, mul_zero]

/-- If all strands have the same colour, a product of crossings of the spanning set is `1` or
is killed by `τ_{w_0}` from the left. -/
theorem eq_one_or_longCross_mul_eq_zero (n : ℕ) {w : KLRAlgebra Q ν}
    (hw : w ∈ crossWords Q ν n) : w = 1 ∨ longCross Q ν * w = 0 := by
  induction n generalizing w with
  | zero =>
    left
    simpa [crossWords] using hw
  | succ n ih =>
    obtain ⟨⟨r, w'⟩, ⟨-, hw'⟩, rfl⟩ := hw
    rcases r with _ | r
    · simp only [chain_zero, one_mul]
      exact ih hw'
    · right
      simp only [chain_succ]
      rw [← mul_assoc, ← mul_assoc, longCross_mul_tau Q h, zero_mul, zero_mul]

/-- If all strands have the same colour, the identity of `R(ν)` lies in the two-sided ideal of
the idempotent `e = x_1^{n-1} ⋯ x_{n-1} τ_{w_0}`: it is a finite sum of products `a e b`. -/
theorem exists_sum_mul_stairDots_mul_longCross_mul_eq_one :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → KLRAlgebra Q ν),
      ∑ j, a j * (stairDots Q ν * longCross Q ν) * b j = 1 := by
  obtain ⟨ι, hι, -, u, v, -, -, hs, -⟩ :=
    (isNilHecke Q h).exists_dual_bases (fun _ => ⊤) 0 trivial (fun _ _ _ _ _ _ => trivial)
      (fun _ _ => trivial) (n := Multiset.card ν) le_rfl
  refine ⟨ι, hι, fun j => u j * longCross Q ν, v, ?_⟩
  rw [← hs, ← longCross_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc (u j), ← mul_assoc (longCross Q ν),
    longCross_mul_stairDots_mul_longCross Q h]

variable (c : I → I → ℤ) [Fact (IsHomogeneous c Q)]

/-- If all strands have the same colour and the dots have positive degree, then for `y`
homogeneous of degree `N`: `τ_{w_0} y = 0` when `N < 0`, and `τ_{w_0} y` is a scalar multiple
of `τ_{w_0}` when `N = 0`. -/
theorem longCross_mul_of_mem_grading (hpos : ∀ x ∈ ν, 0 < c x x) {N : ℤ}
    {y : KLRAlgebra Q ν} (hy : y ∈ grading c Q ν N) :
    (N < 0 → longCross Q ν * y = 0) ∧
      (N = 0 → ∃ a : k, longCross Q ν * y = a • longCross Q ν) := by
  classical
  have hom : ∀ (w : crossWords Q ν (Multiset.card ν)) (i : Seq ν),
      ∃ d : ℤ, w.1 * idem Q i ∈ grading c Q ν d := fun w i => by
    obtain ⟨d, -, h1, -⟩ := isCrossHom_of_mem_crossWords Q c _ w.2 i
    exact ⟨d, h1⟩
  choose dw hdw using hom
  let δ : List (Fin (Multiset.card ν)) → Seq ν → ℤ :=
    fun l i => (l.map fun a => c (i a) (i a)).sum
  let b : crossWords Q ν (Multiset.card ν) × List (Fin (Multiset.card ν)) × Seq ν →
      KLRAlgebra Q ν := fun t => t.1.1 * ((t.2.1.map (dotSum Q)).prod * idem Q t.2.2)
  let d : crossWords Q ν (Multiset.card ν) × List (Fin (Multiset.card ν)) × Seq ν → ℤ :=
    fun t => if t.1.1 = 1 then δ t.2.1 t.2.2 else dw t.1 t.2.2 + δ t.2.1 t.2.2
  have hb : ∀ t, b t ∈ grading c Q ν (d t) := by
    rintro ⟨w, l, i⟩
    by_cases hw : w.1 = 1
    · change w.1 * ((l.map (dotSum Q)).prod * idem Q i) ∈
        grading c Q ν (if w.1 = 1 then δ l i else dw w i + δ l i)
      rw [if_pos hw, hw, one_mul]
      exact dotWord_mul_idem_mem_grading Q c l i
    · have h2 : (l.map (dotSum Q)).prod * idem Q i =
          idem Q i * ((l.map (dotSum Q)).prod * idem Q i) := by
        rw [← mul_assoc, idem_mul_dotWord_comm, mul_assoc, idem_mul_idem]
      change w.1 * ((l.map (dotSum Q)).prod * idem Q i) ∈
        grading c Q ν (if w.1 = 1 then δ l i else dw w i + δ l i)
      rw [if_neg hw, h2, ← mul_assoc]
      exact mul_mem_grading c Q ν (hdw w i) (dotWord_mul_idem_mem_grading Q c l i)
  have hspan : Submodule.span k (Set.range b) = ⊤ := by
    refine eq_top_iff.2 ((span_crossWords_mul_dotWord Q (ν := ν)).ge.trans
      (Submodule.span_mono ?_))
    rintro _ ⟨w, hw, l, i, rfl⟩
    exact ⟨(⟨w, hw⟩, l, i), rfl⟩
  have hδ : ∀ l i, (l.length : ℤ) ≤ δ l i := by
    intro l i
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      have h1 := hpos (i a) (i.mem a)
      change ((l.length + 1 : ℕ) : ℤ) ≤ ((a :: l).map fun a => c (i a) (i a)).sum
      rw [List.map_cons, List.sum_cons]
      have ih' : (l.length : ℤ) ≤ (l.map fun a => c (i a) (i a)).sum := ih
      push_cast
      omega
  rw [grading_eq_span_of_span_eq_top Q c b d hb hspan N] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨w, l, i⟩, ht, rfl⟩ := hz
    have ht' : (if w.1 = 1 then δ l i else dw w i + δ l i) = N := ht
    change (N < 0 → longCross Q ν * (w.1 * ((l.map (dotSum Q)).prod * idem Q i)) = 0) ∧
      (N = 0 → ∃ a : k, longCross Q ν * (w.1 * ((l.map (dotSum Q)).prod * idem Q i)) =
        a • longCross Q ν)
    by_cases hw : w.1 = 1
    · rw [if_pos hw] at ht'
      have h3 := hδ l i
      refine ⟨fun hN => by omega, fun hN => ⟨1, ?_⟩⟩
      have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
      rw [hw, hl, List.map_nil, List.prod_nil, one_mul, one_mul, idem_eq_one_of_forall_eq Q h,
        mul_one, one_smul]
    · have h0 : longCross Q ν * w.1 = 0 :=
        (eq_one_or_longCross_mul_eq_zero Q h _ w.2).resolve_left hw
      rw [← mul_assoc, h0, zero_mul]
      exact ⟨fun _ => rfl, fun _ => ⟨0, (zero_smul _ _).symm⟩⟩
  | zero =>
    rw [mul_zero]
    exact ⟨fun _ => rfl, fun _ => ⟨0, (zero_smul _ _).symm⟩⟩
  | add z z' _ _ hz hz' =>
    rw [mul_add]
    refine ⟨fun hN => by rw [hz.1 hN, hz'.1 hN, add_zero], fun hN => ?_⟩
    obtain ⟨a, ha⟩ := hz.2 hN
    obtain ⟨a', ha'⟩ := hz'.2 hN
    exact ⟨a + a', by rw [ha, ha', add_smul]⟩
  | smul r z _ hz =>
    rw [mul_smul_comm]
    refine ⟨fun hN => by rw [hz.1 hN, smul_zero], fun hN => ?_⟩
    obtain ⟨a, ha⟩ := hz.2 hN
    exact ⟨r * a, by rw [ha, mul_smul]⟩

end OneColour

/-- The identity of `R(n i)` lies in the two-sided ideal of the idempotent `e_{i,n}`: it is a
finite sum of products `a e_{i,n} b`. -/
theorem exists_sum_mul_nilIdem_mul_eq_one (i : I) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → KLRAlgebra Q (n • ({i} : Multiset I))),
      ∑ j, a j * nilIdem Q i n * b j = 1 :=
  exists_sum_mul_stairDots_mul_longCross_mul_eq_one Q (forall_eq_nsmul_singleton i n)

end KLRAlgebra

import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.NilHeckeClass
import Canon.Lemmas.KLR.NilIdempotent

/-!
# The flip of the idempotent `e_{i,m}` and the self-dual projective of a divided power

For elements `T a` that satisfy the relations of the nilHecke ring, the product `T_{w₀}` along
the reduced word `(s_1) (s_2 s_1) ⋯ (s_{m-1} ⋯ s_1)` of the longest permutation is killed by
every `T a` from the left as well as from the right
(`KLRAlgebra.IsNilHecke.cross_mul_nilLong`). In `R(ν)` with all strands of one colour this
gives `ψ(τ_{w₀}) = τ_{w₀}` (`KLRAlgebra.psi_longCross`), so that
`ψ(x^δ τ_{w₀}) = τ_{w₀} x^δ` for `x^δ = x_1^{n-1} ⋯ x_{n-1}`, and right multiplication by `x^δ`
and by `τ_{w₀}` are inverse isomorphisms between `R(ν) x^δ τ_{w₀} {m}` and
`R(ν) τ_{w₀} x^δ {m - deg x^δ}` (`KLRAlgebra.K0.ofMatrix_stairDots_mul_longCross`).
-/

universe u v

open Finset

namespace KLRAlgebra

section PartLongestWord

variable {A : Type*} [Semiring A] {X T : ℕ → A} {n : ℕ}

namespace IsNilHecke

variable (h : IsNilHecke X T n)

include h

/-- `(T (j - 1) ⋯ T 0) (T (i - 1) ⋯ T 0) = 0` for `1 ≤ i ≤ j`: the word is not reduced. -/
theorem nilCyc_mul_nilCyc {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < n) :
    nilCyc T j * nilCyc T i = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases i with _ | i
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [nilCyc_succ T 0, nilCyc_zero, mul_one]
      exact h.nilCyc_succ_mul_cross_zero (by omega)
    · rw [nilCyc_succ T (i + 1), ← mul_assoc, h.nilCyc_mul_cross (a := i) (by omega) hj,
        mul_assoc, ih (by omega) (by omega), mul_zero]

/-- `T b` commutes with the product along the longest word of `m ≤ b` strands. -/
theorem cross_mul_nilLong_comm {m b : ℕ} (hm : m ≤ b) (hb : b + 1 < n) :
    T b * nilLong T m = nilLong T m * T b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nilLong_succ, ← mul_assoc, ih (by omega), mul_assoc, h.cross_mul_nilCyc (by omega) hb,
      mul_assoc]

/-- `T a * T_{w₀} = 0`: the word of `w₀` is the longest. -/
theorem cross_mul_nilLong {m a : ℕ} (ha : a + 1 < m) (hm : m ≤ n) : T a * nilLong T m = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge (a + 1) m with h1 | h1
    · rw [nilLong_succ, ← mul_assoc, ih h1 (by omega), zero_mul]
    · obtain rfl : m = a + 1 := by omega
      have h2 : T a * nilLong T (a + 1 + 1) =
          nilLong T a * (nilCyc T (a + 1) * nilCyc T (a + 1)) := by
        rw [nilLong_succ, nilLong_succ, ← mul_assoc, ← mul_assoc,
          h.cross_mul_nilLong_comm le_rfl (by omega), nilCyc_succ T a]
        simp only [mul_assoc]
      rw [h2, h.nilCyc_mul_nilCyc (by omega) le_rfl (by omega), mul_zero]

end IsNilHecke

end PartLongestWord

section PartFlip

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- `ψ` commutes with powers. -/
theorem psi_pow (x : KLRAlgebra Q ν) (m : ℕ) : psi Q ν (x ^ m) = psi Q ν x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, psi_one]
  | succ m ih => rw [pow_succ, psi_mul, ih, ← pow_succ']

/-- `ψ` fixes a product of commuting elements that it fixes. -/
theorem psi_list_prod_of_commute (l : List (KLRAlgebra Q ν)) (hl : ∀ x ∈ l, psi Q ν x = x)
    (hc : ∀ x ∈ l, ∀ y ∈ l, Commute x y) : psi Q ν l.prod = l.prod := by
  induction l with
  | nil => rw [List.prod_nil, psi_one]
  | cons x l ih =>
    rw [List.prod_cons, psi_mul, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (fun y hy z hz => hc y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)),
      hl x List.mem_cons_self]
    exact (Commute.list_prod_right _ _ fun y hy =>
      hc x List.mem_cons_self y (List.mem_cons_of_mem _ hy)).eq.symm

/-- `ψ` fixes the product of dots `x_1^{n-1} ⋯ x_{n-1}`. -/
theorem psi_stairDots : psi Q ν (stairDots Q ν) = stairDots Q ν := by
  refine psi_list_prod_of_commute Q _ (fun x hx => ?_) fun x hx y hy => ?_
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    rw [psi_pow, psi_dotSum]
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hy
    exact Commute.pow_pow (dotSum_comm Q a b) _ _

variable (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y)

include h

/-- If all strands have the same colour, `τ_a τ_{w_0} = 0`. -/
theorem crossSum_mul_longCross (a : Fin (Multiset.card ν - 1)) :
    crossSum Q a * longCross Q ν = 0 := by
  rw [longCross_eq, ← crossAt_val]
  exact (isNilHecke Q h).cross_mul_nilLong (by have := a.2; omega) le_rfl

/-- If all strands have the same colour and `M τ_a = 0` for all `a`, then
`M x_1^{n-1} ⋯ x_{n-1} τ_{w_0} = M`. -/
theorem mul_stairDots_mul_longCross (M : KLRAlgebra Q ν) (hM : ∀ a, M * crossSum Q a = 0) :
    M * stairDots Q ν * longCross Q ν = M := by
  rw [stairDots_eq, longCross_eq]
  exact (isNilHecke Q h).mul_nilStair_mul_nilLong le_rfl M fun a ha => by
    rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1)]
    exact hM _

/-- If all strands have the same colour, `τ_{w_0} x_1^{n-1} ⋯ x_{n-1} τ_{w_0} = τ_{w_0}`. -/
theorem longCross_mul_stairDots_mul_longCross :
    longCross Q ν * stairDots Q ν * longCross Q ν = longCross Q ν :=
  mul_stairDots_mul_longCross Q h _ (longCross_mul_crossSum Q h)

/-- If all strands have the same colour, the flip `ψ` fixes `τ_{w_0}`: the reversed word of the
longest permutation gives the same element. -/
theorem psi_longCross : psi Q ν (longCross Q ν) = longCross Q ν := by
  have h1 : ∀ a, psi Q ν (longCross Q ν) * crossSum Q a = 0 := fun a => by
    rw [← psi_crossSum Q a, ← psi_mul, crossSum_mul_longCross Q h, map_zero]
  have h2 := mul_stairDots_mul_longCross Q h _ h1
  have h3 := congrArg (psi Q ν) h2
  rw [psi_mul, psi_mul, psi_psi, psi_stairDots, ← mul_assoc, h2] at h3
  exact h3

/-- If all strands have the same colour, `ψ(x_1^{n-1} ⋯ x_{n-1} τ_{w_0})` is
`τ_{w_0} x_1^{n-1} ⋯ x_{n-1}`. -/
theorem psi_stairDots_mul_longCross :
    psi Q ν (stairDots Q ν * longCross Q ν) = longCross Q ν * stairDots Q ν := by
  rw [psi_mul, psi_longCross Q h, psi_stairDots]

/-- If all strands have the same colour, `τ_{w_0} x_1^{n-1} ⋯ x_{n-1}` is an idempotent. -/
theorem longCross_mul_stairDots_mul_self :
    longCross Q ν * stairDots Q ν * (longCross Q ν * stairDots Q ν) =
      longCross Q ν * stairDots Q ν := by
  rw [← mul_assoc, longCross_mul_stairDots_mul_longCross Q h]

end PartFlip

section PartClass

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν μ : Multiset I}

/-- The identification of `R(ν)` with `R(μ)` for `ν = μ` preserves the product of dots. -/
theorem congr_stairDots (h : ν = μ) : congr Q h (stairDots Q ν) = stairDots Q μ := by
  subst h
  rfl

/-- The identification of `R(ν)` with `R(μ)` for `ν = μ` preserves `τ_{w_0}`. -/
theorem congr_longCross (h : ν = μ) : congr Q h (longCross Q ν) = longCross Q μ := by
  subst h
  rfl

variable (c : I → I → ℤ) {i : I} (h : ∀ x ∈ ν, x = i)

include h

/-- If all strands have the colour `i`, the product of dots `x_1^{n-1} ⋯ x_{n-1}` has degree
`(0 + 1 + ⋯ + (n - 1)) (i · i)`. -/
theorem stairDots_mem_grading :
    stairDots Q ν ∈ grading c Q ν ((∑ j ∈ range (Multiset.card ν), (j : ℤ)) * c i i) := by
  have hX : ∀ a, dotAt Q ν a ∈ grading c Q ν (c i i) := fun a => by
    unfold dotAt
    split_ifs with ha
    · exact dotSum_mem_grading_of_forall_eq Q c h _
    · exact Submodule.zero_mem _
  rw [stairDots_eq]
  exact nilStair_mem_grading Q c hX (Multiset.card ν)

/-- If all strands have the colour `i`, `τ_{w_0}` has degree `-(0 + 1 + ⋯ + (n - 1)) (i · i)`. -/
theorem longCross_mem_grading :
    longCross Q ν ∈ grading c Q ν (-((∑ j ∈ range (Multiset.card ν), (j : ℤ)) * c i i)) := by
  have hT : ∀ a, crossAt Q ν a ∈ grading c Q ν (-c i i) := fun a => by
    unfold crossAt
    split_ifs with ha
    · exact crossSum_mem_grading_of_forall_eq Q c h _
    · exact Submodule.zero_mem _
  rw [longCross_eq, ← mul_neg]
  exact nilLong_mem_grading Q c hT (Multiset.card ν)

/-- If all strands have the colour `i`, the element `τ_{w_0} x_1^{n-1} ⋯ x_{n-1}` of `R(ν)` has
degree `0`. -/
theorem longCross_mul_stairDots_mem_grading :
    longCross Q ν * stairDots Q ν ∈ grading c Q ν 0 := by
  have := mul_mem_grading c Q ν (longCross_mem_grading Q c h) (stairDots_mem_grading Q c h)
  rwa [neg_add_cancel] at this

namespace K0

open KTheory.GradedK0 IdemModule

variable [Fact (IsHomogeneous c Q)]

/-- If all strands of `ν` have the colour `i`, right multiplication by `x_1^{n-1} ⋯ x_{n-1}` and
by `τ_{w_0}` are inverse isomorphisms between `R(ν) x_1^{n-1} ⋯ x_{n-1} τ_{w_0} {m}` and
`R(ν) τ_{w_0} x_1^{n-1} ⋯ x_{n-1} {m - (0 + 1 + ⋯ + (n - 1)) (i · i)}`. -/
theorem ofMatrix_stairDots_mul_longCross (m : ℤ) :
    (ofMatrix (fun _ : Unit => m)
        (Matrix.of fun _ _ : Unit => stairDots Q ν * longCross Q ν)
        (single_mul_single (stairDots_mul_longCross_mul_self Q
          (fun x hx y hy => (h x hx).trans (h y hy).symm)))
        (IsHomog.single (stairDots_mul_longCross_mem_grading Q c h) m) : K₀ c Q ν) =
      ofMatrix (fun _ : Unit => m - (∑ j ∈ range (Multiset.card ν), (j : ℤ)) * c i i)
        (Matrix.of fun _ _ : Unit => longCross Q ν * stairDots Q ν)
        (single_mul_single (longCross_mul_stairDots_mul_self Q
          (fun x hx y hy => (h x hx).trans (h y hy).symm)))
        (IsHomog.single (longCross_mul_stairDots_mem_grading Q c h)
          (m - (∑ j ∈ range (Multiset.card ν), (j : ℤ)) * c i i)) := by
  refine ofIdem_eq_of_equivalent
    (P := ⟨fun _ : Unit => m, Matrix.of fun _ _ : Unit => stairDots Q ν * longCross Q ν,
      single_mul_single (stairDots_mul_longCross_mul_self Q
        (fun x hx y hy => (h x hx).trans (h y hy).symm)),
      IsHomog.single (stairDots_mul_longCross_mem_grading Q c h) m⟩)
    (P' := ⟨fun _ : Unit => m - (∑ j ∈ range (Multiset.card ν), (j : ℤ)) * c i i,
      Matrix.of fun _ _ : Unit => longCross Q ν * stairDots Q ν,
      single_mul_single (longCross_mul_stairDots_mul_self Q
        (fun x hx y hy => (h x hx).trans (h y hy).symm)),
      IsHomog.single (longCross_mul_stairDots_mem_grading Q c h) _⟩)
    ⟨Matrix.of fun _ _ => stairDots Q ν, Matrix.of fun _ _ => longCross Q ν,
      fun _ _ => ?_, fun _ _ => ?_, ?_, ?_⟩
  · have h3 := stairDots_mem_grading Q c h
    change _ ∈ grading c Q ν (m - (m - (∑ j ∈ range (Multiset.card ν), (j : ℤ)) * c i i))
    rwa [sub_sub_cancel]
  · have h3 := longCross_mem_grading Q c h
    change _ ∈ grading c Q ν (m - (∑ j ∈ range (Multiset.card ν), (j : ℤ)) * c i i - m)
    rwa [sub_sub_cancel_left]
  · exact Matrix.ext fun _ _ => by simp [Matrix.mul_apply]
  · exact Matrix.ext fun _ _ => by simp [Matrix.mul_apply]

end K0

end PartClass

end KLRAlgebra

import Canon.Lemmas.KLR.DivClassSpanStep

/-!
# The classes of the divided power sequences span the Grothendieck ring

Khovanov and Lauda, Proposition 3.20 and its proof: for the Khovanov–Lauda–Rouquier algebras
`R(ν)` of a symmetric form with `i · i = 2`, as the form of a graph, over a field, the classes
`[P_i]` of the divided power sequences `i` span `K₀(R) = ⨁_ν K₀(R(ν))` over `ℤ[q, q⁻¹]`.

The proof is an induction on the number of strands of `ν`. The classes of the projective covers
`P b` of the graded simple modules `L b` form a basis of `K₀(R(ν))`. For a colour `j`, a
descending induction on `m` shows that `[P b]` is in the span for every `b` such that some
sequence of `L b` ends in `j^m`: if `n ≥ m` is the largest such number, the class induced from
the projective cover of the tail of `L b` is in the span and equals a power of `T` times `[P b]`
plus a combination of classes `[P b₁]` with a sequence of `L b₁` ending in `j^(n+1)`
(`KLRAlgebra.K0.exists_mem_span_repr_eq`).

* `KLRAlgebra.K0.of_mem_span_divClass`: every element of a summand `K₀(R(ν))` is in the span.
* `KLRAlgebra.K0.span_divClass`: the span is everything.
* `KLRAlgebra.K0.span_divClass_graph`: the same for the algebras of a graph.
-/

universe u v

open scoped TensorProduct DirectSum
open CategoryTheory LaurentPolynomial

namespace KLRAlgebra

section

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [DecidableEq I] [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- **The summand of every `ν` is in the span of the classes of the divided power sequences.** -/
theorem K0.of_mem_span_divClass (ν : Multiset I) (x : K₀ c Q ν) :
    DirectSum.of (K₀ c Q) ν x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
  classical
  suffices H : ∀ (N : ℕ) (ν : Multiset I), Multiset.card ν = N → ∀ x : K₀ c Q ν,
      DirectSum.of (K₀ c Q) ν x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) from
    H _ ν rfl x
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ν hνN x
  by_cases hν : ν = 0
  · subst hν
    exact K0.of_zero_mem_span_divClass c Q x
  have hpos : ∀ i, 0 < c i i := fun i => by rw [hd.out i]; norm_num
  obtain ⟨m₀, hbdd, hfin⟩ :=
    exists_grading_eq_bot_and_finite (c := c) (Q := Q) (ν := ν) (fun i _ => hpos i)
  obtain ⟨B, P, L, hP, β, -, hL, -, -, huniq, hβ, hrepr⟩ :=
    GradedModuleCatB.exists_basis_projective_covers ⟨m₀, hbdd⟩ hfin (isSplit c Q hc.out hpos ν)
  suffices h : ∀ b, DirectSum.of (K₀ c Q) ν (β b) ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) by
    have htop : (⊤ : Submodule ℤ[T;T⁻¹] (K₀ c Q ν)) ≤
        (Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q))).comap
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν) := by
      rw [← β.span_eq]
      exact Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact h b)
    exact htop (Submodule.mem_top (x := x))
  -- downward induction on the number of final strands of colour `j`
  have key : ∀ (j : I) (d m : ℕ), 0 < m → Multiset.card ν + 1 ≤ m + d → ∀ b,
      (∃ x : L b, tailIdem Q ν j m • x ≠ 0) → DirectSum.of (K₀ c Q) ν (β b) ∈
        Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
    intro j d
    induction d with
    | zero =>
      rintro m hm hle b ⟨x, hx⟩
      exact absurd (by rw [tailIdem_eq_zero_of_card_lt Q (by omega), zero_smul]) hx
    | succ d ihd =>
      intro m hm hle b hb
      by_cases hb' : ∃ x : L b, tailIdem Q ν j (m + 1) • x ≠ 0
      · exact ihd (m + 1) (by omega) (by omega) b hb'
      push Not at hb'
      obtain ⟨x₀, hx₀⟩ := hb
      have hne0 : tailIdem Q ν j m ≠ 0 := fun h => hx₀ (by rw [h, zero_smul])
      obtain ⟨ν', rfl⟩ := exists_eq_add_of_tailIdem_ne_zero Q hne0
      have hcard : Multiset.card ν' < N := by
        rw [← hνN, Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton]
        omega
      obtain ⟨X, a, hX, hXb, hXo⟩ := K0.exists_mem_span_repr_eq c Q ν' j m
        (ih _ hcard ν' rfl) L β hL huniq hrepr b
        ⟨x₀, by rwa [← tailIdem_add_nsmul]⟩ hb'
      have hmem : b ∈ (β.repr X).support := by
        rw [Finsupp.mem_support_iff, hXb]
        exact (isUnit_T a).ne_zero
      have hsum : X = (T a : ℤ[T;T⁻¹]) • β b + ∑ b₁ ∈ (β.repr X).support.erase b,
          β.repr X b₁ • β b₁ := by
        conv_lhs => rw [← β.linearCombination_repr X, Finsupp.linearCombination_apply,
          Finsupp.sum, ← Finset.add_sum_erase _ _ hmem, hXb]
      have hTb : DirectSum.of (K₀ c Q) _ ((T a : ℤ[T;T⁻¹]) • β b) ∈
          Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
        have h1 : (T a : ℤ[T;T⁻¹]) • β b =
            X - ∑ b₁ ∈ (β.repr X).support.erase b, β.repr X b₁ • β b₁ :=
          eq_sub_of_add_eq hsum.symm
        rw [h1, map_sub, map_sum]
        refine sub_mem hX (sum_mem fun b₁ hb₁ => ?_)
        rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], map_smul, DirectSum.lof_eq_of]
        exact Submodule.smul_mem _ _ (ihd (m + 1) (by omega) (by omega) b₁
          (hXo b₁ (Finset.ne_of_mem_erase hb₁)
            (Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase hb₁))))
      have h2 : β b = (T (-a) : ℤ[T;T⁻¹]) • ((T a : ℤ[T;T⁻¹]) • β b) := by
        rw [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
      rw [h2, ← DirectSum.lof_eq_of ℤ[T;T⁻¹], map_smul, DirectSum.lof_eq_of]
      exact Submodule.smul_mem _ _ hTb
  intro b
  obtain ⟨j, n, hn, hne, -⟩ := exists_tail c Q hν (L b) (hL b).1
  exact key j (Multiset.card ν + 1) n hn (by omega) b hne

/-- **Khovanov–Lauda, Proposition 3.20.** The classes of the divided power sequences span
`K₀(R)` over `ℤ[q, q⁻¹]`. -/
theorem K0.span_divClass :
    Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) = ⊤ :=
  eq_top_iff.2 fun x _ => DirectSum.induction_on x (zero_mem _)
    (fun ν y => K0.of_mem_span_divClass c Q ν y) fun _ _ hx hy => add_mem hx hy

end

/-- **Khovanov–Lauda, Proposition 3.20**, for the algebras of a graph: the classes of the divided
power sequences span `K₀(R)` over `ℤ[q, q⁻¹]`. -/
theorem K0.span_divClass_graph {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v)
    [Field k] :
    Submodule.span (LaurentPolynomial ℤ)
      (Set.range (K0.divClass (graphForm G) (graphDatum (k := k) G))) = ⊤ :=
  K0.span_divClass (graphForm G) (graphDatum (k := k) G)

end KLRAlgebra

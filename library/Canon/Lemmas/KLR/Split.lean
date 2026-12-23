import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.TailIdem
import Canon.Lemmas.KLR.TailSimple

/-!
# The graded simple modules of `R(ν)` have only scalar endomorphisms

For a field `k`, a symmetric form `c` on the colours with `c i i > 0` and a matrix `Q` that is
homogeneous for `c`, every degree-preserving endomorphism of a graded simple module over the
Khovanov–Lauda–Rouquier algebra `R(ν)` is the multiplication by a scalar of `k`: the graded
simple modules are absolutely irreducible (Khovanov–Lauda, Corollary 3.19, is the case of the
datum of a graph, where `c i i = 2`).

The proof is by induction on the number of strands. A graded simple module `L` over `R(ν)`,
`ν ≠ 0`, has a colour `j` and a largest `n ≥ 1` such that a sequence ending in `j^n` occurs in
`L`; then `ν = ν' + n j`, the tail of `L` is a graded simple module over `R(ν')`, and an
endomorphism of `L` is determined by its restriction to the tail.

## Main statements

* `KLRAlgebra.isSplit_zero`: the case `ν = 0`, where `R(0) = k`.
* `KLRAlgebra.isSplit`: the graded simple modules of `R(ν)` have only scalar endomorphisms.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The graded simple modules of `R(0) = k` have only scalar endomorphisms: such a module is
spanned by one homogeneous element. -/
theorem isSplit_zero : GradedModuleCatB.IsSplit k (grading c Q (0 : Multiset I)) := by
  intro L hL f
  obtain ⟨n, x, hx, hx0⟩ := hL.exists_mem_deg_ne_zero
  have htop := hL.span_singleton_eq_top hx hx0
  have hmem : ∀ y : L, ∃ a : k, y = algebraMap k (KLRAlgebra Q (0 : Multiset I)) a • x := by
    intro y
    have hy : y ∈ Submodule.span (KLRAlgebra Q (0 : Multiset I)) {x} := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨a, rfl⟩ := (algebraMap_zero_bijective Q).2 r
    exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hmem (f.1 x)
  refine ⟨a, fun y => ?_⟩
  obtain ⟨b, rfl⟩ := hmem y
  rw [map_smul, ha, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]

/-- Every graded simple module of `R(ν)` has only scalar endomorphisms. -/
theorem isSplit (hc : ∀ i j, c i j = c j i) (hpos : ∀ i, 0 < c i i) (ν : Multiset I) :
    GradedModuleCatB.IsSplit k (grading c Q ν) := by
  induction h : Multiset.card ν using Nat.strong_induction_on generalizing ν with
  | _ m ih =>
    subst h
    intro L hL g
    by_cases hν : ν = 0
    · subst hν
      exact isSplit_zero c Q L hL g
    obtain ⟨j, n, hn, hne, hmax⟩ := exists_tail c Q hν L hL.1
    have hidem : tailIdem Q ν j n ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := hne
      exact hx (by rw [h0, zero_smul])
    obtain ⟨ν', rfl⟩ := exists_eq_add_of_tailIdem_ne_zero Q hidem
    rw [tailIdem_add_nsmul] at hne
    refine exists_smul_of_isSplit_tail c Q hc hpos ν' j n L hL hne hmax
      (ih (Multiset.card ν') ?_ ν' rfl) g
    rw [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton]
    omega

end KLRAlgebra

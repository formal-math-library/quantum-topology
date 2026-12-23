/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Products of functions of one variable each

For a finite family of sets `X j` and functions `g j` on them with values in a commutative ring
`A`, the function `σ ↦ ∏ j, g j (σ j)` on the product of the sets is the outer product of the
`g j`.  It is linear in each `g j`, so that outer products of combinations are combinations of
outer products.

## Main results

* `Submodule.pi_prod_mem_span`: if every `g j` is in the span of the functions `v j a` for `a`
  in a finite set `s j`, then the outer product of the `g j` is in the span of the outer products
  of the `v j (a j)` for the families `a` with `a j` in `s j`.
* `Submodule.span_range_pi_prod_eq_top`: over a field, if the functions `v j a` span the functions
  on the finite set `X j`, for every `j`, then their outer products span the functions on the
  product.
* `LinearIndependent.pi_prod`: over a field, if for every `j` the functions `v j a` are linearly
  independent and as many as the elements of the finite set `X j`, then their outer products are
  linearly independent.
-/

open Finset

variable {J : Type*} [Fintype J] {X ι : J → Type*}

/-- If every function `g j` is a combination, with coefficients in `R`, of the functions `v j a`
with `a` in the finite set `s j`, then the outer product `σ ↦ ∏ j, g j (σ j)` is a combination of
the outer products `σ ↦ ∏ j, v j (a j) (σ j)` for the families `a` with `a j` in `s j`. -/
theorem Submodule.pi_prod_mem_span {R A : Type*} [CommSemiring R] [CommSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (v : ∀ j, ι j → X j → A)
    (s : ∀ j, Finset (ι j)) (g : ∀ j, X j → A)
    (hg : ∀ j, g j ∈ Submodule.span R (v j '' ↑(s j))) :
    (fun σ : ∀ j, X j => ∏ j, g j (σ j)) ∈
      Submodule.span R ((fun (a : ∀ j, ι j) (σ : ∀ j, X j) => ∏ j, v j (a j) (σ j)) ''
        {a | ∀ j, a j ∈ s j}) := by
  classical
  have h : ∀ j, ∃ c : ι j → R, g j = ∑ a ∈ s j, c a • v j a := by
    intro j
    obtain ⟨l, hl, hlg⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 (hg j)
    refine ⟨l, ?_⟩
    rw [← hlg, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset ((Finsupp.mem_supported R l).1 hl)
      fun a _ ha => by rw [Finsupp.notMem_support_iff.1 ha, zero_smul]
  choose c hc using h
  have key : (fun σ : ∀ j, X j => ∏ j, g j (σ j)) =
      ∑ a ∈ Fintype.piFinset s, (∏ j, c j (a j)) • fun σ : ∀ j, X j => ∏ j, v j (a j) (σ j) := by
    funext σ
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [Finset.sum_congr rfl fun a _ =>
      (Finset.prod_smul univ (fun j => c j (a j)) fun j => v j (a j) (σ j)).symm,
      ← Finset.prod_univ_sum s fun j a => c j a • v j a (σ j)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hc j, Finset.sum_apply]
    rfl
  rw [key]
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨a, fun j => Fintype.mem_piFinset.1 ha j, rfl⟩

/-- If for every `j` the functions `v j a` span the functions on the finite set `X j`, then their
outer products `σ ↦ ∏ j, v j (a j) (σ j)` span the functions on the product of the sets. -/
theorem Submodule.span_range_pi_prod_eq_top {K : Type*} [CommSemiring K] [∀ j, Fintype (X j)]
    [∀ j, Fintype (ι j)] (v : ∀ j, ι j → X j → K)
    (hv : ∀ j, Submodule.span K (Set.range (v j)) = ⊤) :
    Submodule.span K
      (Set.range fun (a : ∀ j, ι j) (σ : ∀ j, X j) => ∏ j, v j (a j) (σ j)) = ⊤ := by
  classical
  refine eq_top_iff.2 fun f _ => ?_
  rw [pi_eq_sum_univ f]
  refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ ?_
  have h := Submodule.pi_prod_mem_span (R := K) v (fun _ => univ)
    (fun j x => if τ j = x then (1 : K) else 0) fun j => by
      rw [Finset.coe_univ, Set.image_univ, hv j]
      exact Submodule.mem_top
  have e : (fun σ : ∀ j, X j => if τ = σ then (1 : K) else 0) =
      fun σ : ∀ j, X j => ∏ j, if τ j = σ j then (1 : K) else 0 := by
    funext σ
    by_cases h : τ = σ
    · rw [if_pos h, Fintype.prod_boole, if_pos fun j => congrFun h j]
    · rw [if_neg h, Fintype.prod_boole, if_neg fun h' => h (funext h')]
  rw [e]
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, -, rfl⟩
  exact ⟨a, rfl⟩

/-- Over a field, if for every `j` the functions `v j a` on the finite set `X j` are linearly
independent and as many as the elements of `X j`, then their outer products
`σ ↦ ∏ j, v j (a j) (σ j)` are linearly independent functions on the product of the sets. -/
theorem LinearIndependent.pi_prod {K : Type*} [Field K] [∀ j, Fintype (X j)]
    [∀ j, Fintype (ι j)] (v : ∀ j, ι j → X j → K) (hv : ∀ j, LinearIndependent K (v j))
    (hcard : ∀ j, Fintype.card (ι j) = Fintype.card (X j)) :
    LinearIndependent K fun (a : ∀ j, ι j) (σ : ∀ j, X j) => ∏ j, v j (a j) (σ j) := by
  classical
  have hspan : ∀ j, Submodule.span K (Set.range (v j)) = ⊤ := fun j =>
    (hv j).span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card, hcard j])
  refine linearIndependent_of_top_le_span_of_card_eq_finrank
    (Submodule.span_range_pi_prod_eq_top v hspan).ge ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi, Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => hcard j

import Canon.Lemmas.Homology.PageHomology
import Canon.Lemmas.Homology.PageComputation
import Canon.Lemmas.Algebra.FinrankAdditive
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Euler characteristic of the pages of a spectral sequence

For a filtered complex of finite-dimensional vector spaces whose filtrations have finite length,
every page of the spectral sequence is finite-dimensional, and all pages have the same Euler
characteristic: passing from a page to its homology removes from two neighbouring terms the rank
of the differential between them.

The complex is given as one vector space `V` with an endomorphism `d` of square zero, and the
filtration of its term of cohomological degree `i` as the family `F i` of subspaces of `V`.

## Main results

* `FilteredComplex.finrank_page_succ_add`: the dimension of a term of a page is the dimension of
  the term of the next page plus the ranks of the differentials that leave and reach it.
* `FilteredComplex.finite_directSum_page`: the terms of cohomological degree `i` of a page form a
  finite-dimensional space, zero outside a finite set of degrees.
* `FilteredComplex.finrank_directSum_page_succ_le`: the terms of degree `i` of a page form a
  space of at most the dimension of that of the page before.
* `FilteredComplex.finsum_negOnePow_finrank_directSum_page_succ`: two consecutive pages have the
  same Euler characteristic.
-/

namespace FilteredComplex

open Module

variable {K : Type*} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- A term `E_r^p` is finite-dimensional when the step `p` of the filtration of the middle space
is. -/
theorem finite_page (dIn dOut : V →ₗ[K] V) (G₀ G₁ G₂ : ℤ → Submodule K V) (r p : ℤ)
    [Module.Finite K (G₁ p)] : Module.Finite K (page dIn dOut G₀ G₁ G₂ r p) := by
  have : Module.Finite K ↥(cycles dOut G₁ G₂ r p) :=
    Submodule.finiteDimensional_of_le fun z hz => (mem_cycles.mp hz).1
  exact Module.Finite.quotient K _

/-- A term `E_r^p` vanishes for `p` outside `[p₀, p₁)` when the filtration of the middle space is
constant below `p₀` and zero from `p₁` on. -/
theorem subsingleton_page_of_notMem_Ico (dIn dOut : V →ₗ[K] V) (G₀ G₁ G₂ : ℤ → Submodule K V)
    {p₀ p₁ : ℤ} (h₀ : ∀ p, p ≤ p₀ → G₁ p = G₁ p₀) (h₁ : ∀ p, p₁ ≤ p → G₁ p = ⊥) (r : ℤ) {p : ℤ}
    (hp : p ∉ Finset.Ico p₀ p₁) : Subsingleton (page dIn dOut G₀ G₁ G₂ r p) := by
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hp
  rcases hp with hp | hp
  · exact subsingleton_page_of_eq_succ _ _ _ _ _ r p
      (by rw [h₀ p hp.le, h₀ (p + 1) (by omega)])
  · exact subsingleton_page_of_eq_bot _ _ _ _ _ r p (h₁ p hp)

/-- The differential `d_r` of a page, followed by the differential `d_r`, is zero. -/
theorem pageDifferential_pageDifferential (d₀ d₁ d₂ d₃ : V →ₗ[K] V)
    (F₀ F₁ F₂ F₃ F₄ : ℤ → Submodule K V) (h₀₁ : d₁ ∘ₗ d₀ = 0) (h₁₂ : d₂ ∘ₗ d₁ = 0)
    (h₂₃ : d₃ ∘ₗ d₂ = 0) (r p : ℤ) (x : page d₀ d₁ F₀ F₁ F₂ r p) :
    pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r)
      (pageDifferential d₀ d₁ d₂ F₀ F₁ F₂ F₃ h₀₁ h₁₂ r p x) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [pageDifferential_mk, pageDifferential_mk, page_mk_eq_zero, coe_cyclesMap, coe_cyclesMap,
    show d₂ (d₁ (z : V)) = 0 from LinearMap.congr_fun h₁₂ z]
  exact zero_mem _

/-- **The dimension of a term and of the term of the next page.**  For five consecutive terms of
a filtered complex, the middle one with finite-dimensional filtration steps: the dimension of
`E_r^(p + r)` is the dimension of `E_(r+1)^(p + r)` plus the rank of the differential `d_r` that
leaves `E_r^(p + r)` plus the rank of the differential `d_r` that reaches it from `E_r^p`. -/
theorem finrank_page_succ_add (d₀ d₁ d₂ d₃ : V →ₗ[K] V) (F₀ F₁ F₂ F₃ F₄ : ℤ → Submodule K V)
    (h₀₁ : d₁ ∘ₗ d₀ = 0) (h₁₂ : d₂ ∘ₗ d₁ = 0) (h₂₃ : d₃ ∘ₗ d₂ = 0)
    (hF₁ : ∀ p, F₁ (p + 1) ≤ F₁ p) (hF₂ : ∀ p, F₂ (p + 1) ≤ F₂ p) (hF₃ : ∀ p, F₃ (p + 1) ≤ F₃ p)
    (r p : ℤ) [Module.Finite K (F₂ (p + r))] :
    finrank K (page d₁ d₂ F₁ F₂ F₃ (r + 1) (p + r)) +
        finrank K (LinearMap.range (pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r))) +
        finrank K (LinearMap.range (pageDifferential d₀ d₁ d₂ F₀ F₁ F₂ F₃ h₀₁ h₁₂ r p)) =
      finrank K (page d₁ d₂ F₁ F₂ F₃ r (p + r)) := by
  obtain ⟨e⟩ := nonempty_homology_pageDifferential_equiv d₀ d₁ d₂ d₃ F₀ F₁ F₂ F₃ F₄ h₀₁ h₁₂ h₂₃
    hF₁ hF₂ hF₃ r p
  have hfin : Module.Finite K (page d₁ d₂ F₁ F₂ F₃ r (p + r)) := finite_page _ _ _ _ _ _ _
  have hle : LinearMap.range (pageDifferential d₀ d₁ d₂ F₀ F₁ F₂ F₃ h₀₁ h₁₂ r p) ≤
      LinearMap.ker (pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r)) := by
    rintro _ ⟨x, rfl⟩
    exact pageDifferential_pageDifferential d₀ d₁ d₂ d₃ F₀ F₁ F₂ F₃ F₄ h₀₁ h₁₂ h₂₃ r p x
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (pageDifferential d₀ d₁ d₂ F₀ F₁ F₂ F₃ h₀₁ h₁₂ r p)).submoduleOf
      (LinearMap.ker (pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r))))
  have h2 := (Submodule.submoduleOfEquivOfLe hle).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker
    (pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r))
  have h4 := e.finrank_eq
  omega

/-- The terms of cohomological degree `i` of a page of the spectral sequence of a filtered complex
of finite-dimensional spaces, whose filtrations are constant below `p₀` and zero from `p₁` on,
form a finite-dimensional space; it is zero when the term of degree `i` of the complex is. -/
theorem finite_directSum_page (d : V →ₗ[K] V) (F : ℤ → ℤ → Submodule K V)
    (hfin : ∀ i p, Module.Finite K (F i p)) (p₀ p₁ : ℤ)
    (hp₀ : ∀ i p, p ≤ p₀ → F i p = F i p₀) (hp₁ : ∀ i p, p₁ ≤ p → F i p = ⊥)
    (s : Finset ℤ) (hs : ∀ i, i ∉ s → ∀ p, F i p = ⊥) (r i : ℤ) :
    Module.Finite K (DirectSum ℤ fun p => page d d (F (i - 1)) (F i) (F (i + 1)) r p) ∧
      (i ∉ s → Subsingleton (DirectSum ℤ fun p => page d d (F (i - 1)) (F i) (F (i + 1)) r p)) := by
  classical
  refine ⟨?_, fun hi => DirectSum.subsingleton_of_forall _ fun p =>
    subsingleton_page_of_eq_bot _ _ _ _ _ r p (hs i hi p)⟩
  have hsub : ∀ p, p ∉ Finset.Ico p₀ p₁ →
      Subsingleton (page d d (F (i - 1)) (F i) (F (i + 1)) r p) := fun p hp =>
    subsingleton_page_of_notMem_Ico d d _ _ _ (hp₀ i) (hp₁ i) r hp
  have hM : ∀ p, Module.Finite K (page d d (F (i - 1)) (F i) (F (i + 1)) r p) := fun p =>
    haveI := hfin i p
    finite_page d d _ _ _ r p
  let φ : (DirectSum ℤ fun p => page d d (F (i - 1)) (F i) (F (i + 1)) r p) →ₗ[K]
      ∀ p : Finset.Ico p₀ p₁, page d d (F (i - 1)) (F i) (F (i + 1)) r p.1 :=
    LinearMap.pi fun p => DirectSum.component K ℤ _ p.1
  refine Module.Finite.of_injective φ fun x y hxy => DFinsupp.ext fun j => ?_
  by_cases hj : j ∈ Finset.Ico p₀ p₁
  · exact congrFun hxy ⟨j, hj⟩
  · exact (hsub j hj).elim _ _

/-- The dimension of the space of the terms of cohomological degree `i` of a page is the sum of
the dimensions of the terms. -/
theorem finrank_directSum_page (d : V →ₗ[K] V) (F : ℤ → ℤ → Submodule K V)
    (hfin : ∀ i p, Module.Finite K (F i p)) (p₀ p₁ : ℤ)
    (hp₀ : ∀ i p, p ≤ p₀ → F i p = F i p₀) (hp₁ : ∀ i p, p₁ ≤ p → F i p = ⊥) (r i : ℤ) :
    finrank K (DirectSum ℤ fun p => page d d (F (i - 1)) (F i) (F (i + 1)) r p) =
      ∑ᶠ p, finrank K (page d d (F (i - 1)) (F i) (F (i + 1)) r p) := by
  have hsub : ∀ p, p ∉ Finset.Ico p₀ p₁ →
      Subsingleton (page d d (F (i - 1)) (F i) (F (i + 1)) r p) := fun p hp =>
    subsingleton_page_of_notMem_Ico d d _ _ _ (hp₀ i) (hp₁ i) r hp
  have hM : ∀ p, Module.Finite K (page d d (F (i - 1)) (F i) (F (i + 1)) r p) := fun p =>
    haveI := hfin i p
    finite_page d d _ _ _ r p
  rw [Module.finrank_directSum_of_subsingleton _ (Finset.Ico p₀ p₁) hsub]
  refine (finsum_eq_sum_of_support_subset _ fun p hp => ?_).symm
  by_contra h
  exact hp (haveI := hsub p h; Module.finrank_zero_of_subsingleton)

/-- The space of the terms of cohomological degree `i` of the page `r + 1` has at most the
dimension of that of the page `r`: a term of a page is a subquotient of the term of the page
before. -/
theorem finrank_directSum_page_succ_le (d : V →ₗ[K] V) (hd : d ∘ₗ d = 0)
    (F : ℤ → ℤ → Submodule K V) (hF : ∀ i p, F i (p + 1) ≤ F i p)
    (hfin : ∀ i p, Module.Finite K (F i p)) (p₀ p₁ : ℤ)
    (hp₀ : ∀ i p, p ≤ p₀ → F i p = F i p₀) (hp₁ : ∀ i p, p₁ ≤ p → F i p = ⊥) (r i : ℤ) :
    finrank K (DirectSum ℤ fun p => page d d (F (i - 1)) (F i) (F (i + 1)) (r + 1) p) ≤
      finrank K (DirectSum ℤ fun p => page d d (F (i - 1)) (F i) (F (i + 1)) r p) := by
  have hsub : ∀ ρ p, p ∉ Finset.Ico p₀ p₁ →
      Subsingleton (page d d (F (i - 1)) (F i) (F (i + 1)) ρ p) := fun ρ p hp =>
    subsingleton_page_of_notMem_Ico d d _ _ _ (hp₀ i) (hp₁ i) ρ hp
  have hM : ∀ ρ p, Module.Finite K (page d d (F (i - 1)) (F i) (F (i + 1)) ρ p) := fun ρ p =>
    haveI := hfin i p
    finite_page d d _ _ _ ρ p
  rw [Module.finrank_directSum_of_subsingleton _ (Finset.Ico p₀ p₁) (hsub (r + 1)),
    Module.finrank_directSum_of_subsingleton _ (Finset.Ico p₀ p₁) (hsub r)]
  refine Finset.sum_le_sum fun p _ => ?_
  have key : ∀ q, q = p - r → finrank K (page d d (F (i - 1)) (F i) (F (i + 1)) (r + 1) p) ≤
      finrank K (page d d (F (i - 1)) (F i) (F (i + 1)) r p) := by
    intro q hq
    obtain rfl : p = q + r := by rw [hq, sub_add_cancel]
    have := hfin i (q + r)
    have h := finrank_page_succ_add d d d d (F (i - 2)) (F (i - 1)) (F i) (F (i + 1))
      (F (i + 2)) hd hd hd (hF (i - 1)) (hF i) (hF (i + 1)) r q
    rw [← h]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact key _ rfl

/-- **Consecutive pages have the same Euler characteristic.**  For a filtered complex of
finite-dimensional spaces, given as a space `V` with an endomorphism `d` of square zero and, for
every cohomological degree `i`, a decreasing family `F i` of subspaces that is constant below
`p₀` and zero from `p₁` on, zero altogether for `i` outside a finite set: the alternating sum
over `i` of the dimensions of the spaces of the terms of degree `i` is the same for the page
`r + 1` as for the page `r`, for every integer `r`. -/
theorem finsum_negOnePow_finrank_directSum_page_succ (d : V →ₗ[K] V) (hd : d ∘ₗ d = 0)
    (F : ℤ → ℤ → Submodule K V) (hF : ∀ i p, F i (p + 1) ≤ F i p)
    (hfin : ∀ i p, Module.Finite K (F i p)) (p₀ p₁ : ℤ)
    (hp₀ : ∀ i p, p ≤ p₀ → F i p = F i p₀) (hp₁ : ∀ i p, p₁ ≤ p → F i p = ⊥)
    (s : Finset ℤ) (hs : ∀ i, i ∉ s → ∀ p, F i p = ⊥) (r : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank K (DirectSum ℤ fun p =>
        page d d (F (i - 1)) (F i) (F (i + 1)) (r + 1) p) : ℤ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank K (DirectSum ℤ fun p =>
        page d d (F (i - 1)) (F i) (F (i + 1)) r p) : ℤ) := by
  -- `a ρ i p`: the dimension of the term of bidegree `(i, p)` of the page `ρ`;
  -- `c i p`: the rank of the differential `d_r` that leaves the term of bidegree `(i, p)`
  set a : ℤ → ℤ → ℤ → ℕ := fun ρ i p =>
    finrank K (page d d (F (i - 1)) (F i) (F (i + 1)) ρ p) with ha
  set c : ℤ → ℤ → ℕ := fun i p => finrank K (LinearMap.range
    (pageDifferential d d d (F (i - 1)) (F i) (F (i + 1)) (F (i + 2)) hd hd r p)) with hc
  have hrange : ∀ i p, Subsingleton (page d d (F (i - 1)) (F i) (F (i + 1)) r p) → c i p = 0 := by
    intro i p h
    have : Subsingleton ↥(LinearMap.range
        (pageDifferential d d d (F (i - 1)) (F i) (F (i + 1)) (F (i + 2)) hd hd r p)) :=
      ⟨fun u v => Subtype.ext (by
        obtain ⟨x, hx⟩ := u.2
        obtain ⟨y, hy⟩ := v.2
        rw [← hx, ← hy, Subsingleton.elim x y])⟩
    exact Module.finrank_zero_of_subsingleton
  have ha0 : ∀ ρ i p, p ∉ Finset.Ico p₀ p₁ → a ρ i p = 0 := fun ρ i p hp =>
    haveI := subsingleton_page_of_notMem_Ico d d (F (i - 1)) (F i) (F (i + 1)) (hp₀ i) (hp₁ i)
      ρ hp
    Module.finrank_zero_of_subsingleton
  have hc0 : ∀ i p, p ∉ Finset.Ico p₀ p₁ → c i p = 0 := fun i p hp =>
    hrange i p (subsingleton_page_of_notMem_Ico d d _ _ _ (hp₀ i) (hp₁ i) r hp)
  have has : ∀ ρ i, i ∉ s → ∀ p, a ρ i p = 0 := fun ρ i hi p =>
    haveI := subsingleton_page_of_eq_bot d d (F (i - 1)) (F i) (F (i + 1)) ρ p (hs i hi p)
    Module.finrank_zero_of_subsingleton
  have hcs : ∀ i, i ∉ s → ∀ p, c i p = 0 := fun i hi p =>
    hrange i p (subsingleton_page_of_eq_bot d d _ _ _ r p (hs i hi p))
  -- one term: rank and nullity of the differentials leaving and reaching it
  have key : ∀ i p, a (r + 1) i (p + r) + c i (p + r) + c (i - 1) p = a r i (p + r) := by
    intro i p
    have := hfin i (p + r)
    have h := finrank_page_succ_add d d d d (F (i - 2)) (F (i - 1)) (F i) (F (i + 1)) (F (i + 2))
      hd hd hd (hF (i - 1)) (hF i) (hF (i + 1)) r p
    have aux : ∀ j₀ j₂ j₃ : ℤ, j₀ = i - 2 → j₂ = i → j₃ = i + 1 →
        finrank K (LinearMap.range
          (pageDifferential d d d (F j₀) (F (i - 1)) (F j₂) (F j₃) hd hd r p)) =
        finrank K (LinearMap.range
          (pageDifferential d d d (F (i - 2)) (F (i - 1)) (F i) (F (i + 1)) hd hd r p)) := by
      rintro _ _ _ rfl rfl rfl
      rfl
    have e : c (i - 1) p = finrank K (LinearMap.range
        (pageDifferential d d d (F (i - 2)) (F (i - 1)) (F i) (F (i + 1)) hd hd r p)) :=
      aux _ _ _ (by ring) (by ring) (by ring)
    rw [e]
    exact h
  -- finite supports
  have hfs : ∀ f : ℤ → ℕ, (∀ p, p ∉ Finset.Ico p₀ p₁ → f p = 0) → (Function.support f).Finite :=
    fun f hf => (Finset.Ico p₀ p₁).finite_toSet.subset fun p hp => by
      by_contra h
      exact hp (hf p h)
  have hshift : ∀ f : ℤ → ℕ, (Function.support f).Finite →
      (Function.support fun p => f (p + r)).Finite := fun f hf =>
    hf.preimage (add_left_injective r).injOn
  -- the sum over the filtration degree
  have hsum : ∀ i, (∑ᶠ p, a (r + 1) i p) + (∑ᶠ p, c i p) + (∑ᶠ p, c (i - 1) p) =
      ∑ᶠ p, a r i p := by
    intro i
    calc (∑ᶠ p, a (r + 1) i p) + (∑ᶠ p, c i p) + (∑ᶠ p, c (i - 1) p)
        = (∑ᶠ p, a (r + 1) i (p + r)) + (∑ᶠ p, c i (p + r)) + (∑ᶠ p, c (i - 1) p) := by
          rw [show (∑ᶠ p, a (r + 1) i p) = ∑ᶠ p, a (r + 1) i (p + r) from
              (finsum_comp_equiv (Equiv.addRight r)).symm,
            show (∑ᶠ p, c i p) = ∑ᶠ p, c i (p + r) from
              (finsum_comp_equiv (Equiv.addRight r)).symm]
      _ = ∑ᶠ p, (a (r + 1) i (p + r) + c i (p + r) + c (i - 1) p) := by
          rw [finsum_add_distrib
              ((hshift _ (hfs _ (ha0 (r + 1) i))).union (hshift _ (hfs _ (hc0 i))) |>.subset
                (Function.support_add _ _))
              (hfs _ (hc0 (i - 1))),
            finsum_add_distrib (hshift _ (hfs _ (ha0 (r + 1) i))) (hshift _ (hfs _ (hc0 i)))]
      _ = ∑ᶠ p, a r i (p + r) := finsum_congr fun p => key i p
      _ = ∑ᶠ p, a r i p := finsum_comp_equiv (Equiv.addRight r) (f := fun p => a r i p)
  -- the alternating sum over the cohomological degree
  have hdir : ∀ ρ i, (finrank K (DirectSum ℤ fun p =>
      page d d (F (i - 1)) (F i) (F (i + 1)) ρ p) : ℤ) = ((∑ᶠ p, a ρ i p : ℕ) : ℤ) := fun ρ i =>
    congrArg _ (finrank_directSum_page d F hfin p₀ p₁ hp₀ hp₁ ρ i)
  have hfi : ∀ (g : ℤ → ℤ) (t : Finset ℤ), (∀ i, i ∉ t → g i = 0) →
      (Function.support g).Finite := fun g t h => t.finite_toSet.subset fun i hi => by
    by_contra hn
    exact hi (h i hn)
  have h1 : (Function.support fun i : ℤ =>
      (i.negOnePow : ℤ) * ((∑ᶠ p, a (r + 1) i p : ℕ) : ℤ)).Finite :=
    hfi _ s fun i hi => by
      rw [finsum_eq_zero_of_forall_eq_zero (has (r + 1) i hi), Nat.cast_zero, mul_zero]
  have h2 : (Function.support fun i : ℤ =>
      (i.negOnePow : ℤ) * ((∑ᶠ p, c i p : ℕ) : ℤ)).Finite :=
    hfi _ s fun i hi => by
      rw [finsum_eq_zero_of_forall_eq_zero (hcs i hi), Nat.cast_zero, mul_zero]
  have h3 : (Function.support fun i : ℤ =>
      (i.negOnePow : ℤ) * ((∑ᶠ p, c (i - 1) p : ℕ) : ℤ)).Finite := by
    classical
    refine hfi _ (s.image (· + 1)) fun i hi => ?_
    have hi' : i - 1 ∉ s := fun h => hi (Finset.mem_image.mpr ⟨i - 1, h, by ring⟩)
    rw [finsum_eq_zero_of_forall_eq_zero (hcs (i - 1) hi'), Nat.cast_zero, mul_zero]
  have hcancel : (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * ((∑ᶠ p, c i p : ℕ) : ℤ)) +
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * ((∑ᶠ p, c (i - 1) p : ℕ) : ℤ) = 0 := by
    have e : (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * ((∑ᶠ p, c (i - 1) p : ℕ) : ℤ)) =
        ∑ᶠ i : ℤ, -((i.negOnePow : ℤ) * ((∑ᶠ p, c i p : ℕ) : ℤ)) := by
      rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ))
        (f := fun i : ℤ => (i.negOnePow : ℤ) * ((∑ᶠ p, c (i - 1) p : ℕ) : ℤ))]
      refine finsum_congr fun i => ?_
      change (((i + 1).negOnePow : ℤˣ) : ℤ) * ((∑ᶠ p, c (i + 1 - 1) p : ℕ) : ℤ) = _
      rw [Int.negOnePow_succ, Units.val_neg, add_sub_cancel_right, neg_mul]
    rw [e, finsum_neg_distrib, add_neg_cancel]
  simp only [hdir]
  symm
  calc ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * ((∑ᶠ p, a r i p : ℕ) : ℤ)
      = ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) * ((∑ᶠ p, a (r + 1) i p : ℕ) : ℤ) +
          ((i.negOnePow : ℤ) * ((∑ᶠ p, c i p : ℕ) : ℤ) +
            (i.negOnePow : ℤ) * ((∑ᶠ p, c (i - 1) p : ℕ) : ℤ))) :=
        finsum_congr fun i => by
          rw [← hsum i]
          push_cast
          ring
    _ = (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * ((∑ᶠ p, a (r + 1) i p : ℕ) : ℤ)) +
          ((∑ᶠ i : ℤ, (i.negOnePow : ℤ) * ((∑ᶠ p, c i p : ℕ) : ℤ)) +
            ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * ((∑ᶠ p, c (i - 1) p : ℕ) : ℤ)) := by
        rw [finsum_add_distrib h1 ((h2.union h3).subset (Function.support_add _ _)),
          finsum_add_distrib h2 h3]
    _ = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * ((∑ᶠ p, a (r + 1) i p : ℕ) : ℤ) := by
        rw [hcancel, add_zero]

end FilteredComplex

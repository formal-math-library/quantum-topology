import Canon.Lemmas.Lie.Sl2VermaSubmodule
import Canon.Lemmas.Lie.Sl2Weyl
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The irreducible quotients of the Verma modules of `sl₂`

Let `V` be a module of the enveloping algebra of `sl₂` over a field `K` of characteristic zero and
`v` a vector with `e v = 0` and `h v = μ v` such that the polynomials in `f` applied to `v` give
each vector of `V` exactly once, as in the Verma module of highest weight `μ`. The quotient of `V`
by the sum of its proper submodules is irreducible; its dimension is `n + 1` when `μ = n` is a
natural number, and it is not finite dimensional otherwise. The eigenvalues of `h` on a quotient
of `V` are among the `μ - 2k`.

## Main results

* `LieAlgebra.Sl2Chevalley.isSimpleModule_quotient_sSup_ne_top`: the quotient is irreducible.
* `LieAlgebra.Sl2Chevalley.finrank_quotient_sSup_ne_top`,
  `LieAlgebra.Sl2Chevalley.not_finite_quotient_sSup_ne_top`: its dimension.
* `LieAlgebra.Sl2Chevalley.mk_eq_zero_of_ι_h_smul`,
  `LieAlgebra.Sl2Chevalley.eq_zero_of_ι_h_smul_quotient`: the eigenvalues of `h` on a quotient.
* `LieAlgebra.Sl2Chevalley.eq_zero_of_ι_f_smul`,
  `LieAlgebra.Sl2Chevalley.eq_zero_of_ι_f_smul_quotient`: `f` is injective on `V`, and on the
  quotient when `μ` is not a natural number.
* `LieAlgebra.Sl2Chevalley.highestWeight_mk_one`, `LieAlgebra.Sl2Chevalley.simple_quotient_mk_one`:
  the class of `1` in the quotient of the enveloping algebra by the left ideal of a Verma module
  is such a vector `v`, and its class in the irreducible quotient is a highest weight vector.
* `LieAlgebra.Sl2Chevalley.ι_smul_eq_zero_of_mem_rootSpace`,
  `LieAlgebra.Sl2Chevalley.ι_cartan_smul`: a vector killed by `e` on which `h` acts by a scalar
  is killed by the positive root vectors, and the Cartan subalgebra acts on it by a linear form.
-/

noncomputable section

namespace LieAlgebra

namespace Sl2Chevalley

open SpecialLinear UniversalEnvelopingAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

section Abstract

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V] {μ : K} {v : V}

/-- The quotient by the sum of the proper submodules is irreducible, when the polynomials in `f`
applied to `v` give each vector exactly once. -/
theorem isSimpleModule_quotient_sSup_ne_top (he : ι K (e K) • v = 0)
    (hh : ι K (h K) • v = μ • v)
    (hbij : Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • v) :
    IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
      (V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}) := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨fun htop => notMem_sSup_ne_top he hh hbij ?_, fun P hP => ?_⟩
  · rw [htop]
    exact Submodule.mem_top
  by_contra hPtop
  exact lt_irrefl _ (lt_of_lt_of_le hP (le_sSup hPtop))

/-- The class of `v` in the quotient by the sum of the proper submodules is not zero. -/
theorem mk_ne_zero_of_bijective (he : ι K (e K) • v = 0) (hh : ι K (h K) • v = μ • v)
    (hbij : Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • v) :
    (Submodule.Quotient.mk v :
      V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}) ≠ 0 :=
  fun h0 => notMem_sSup_ne_top he hh hbij ((Submodule.Quotient.mk_eq_zero _).1 h0)

/-- When `μ = n` is a natural number, the quotient by the sum of the proper submodules has
dimension `n + 1`. -/
theorem finrank_quotient_sSup_ne_top {n : ℕ} (he : ι K (e K) • v = 0)
    (hh : ι K (h K) • v = (n : K) • v)
    (hbij : Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • v) :
    Module.finrank K
      (V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}) =
        n + 1 := by
  rw [sSup_ne_top_eq_span he hh hbij, finrank_quotient_span he hh hbij]

/-- The quotient by the sum of the proper submodules is irreducible, and the class of `v` in it is
a nonzero vector killed by `e` on which `h` acts by `μ`. -/
theorem simple_highestWeight_quotient (he : ι K (e K) • v = 0) (hh : ι K (h K) • v = μ • v)
    (hbij : Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • v) :
    IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
        (V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}) ∧
      (Submodule.Quotient.mk v :
        V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}) ≠ 0 ∧
      ι K (e K) • (Submodule.Quotient.mk v :
        V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}) = 0 ∧
      ι K (h K) • (Submodule.Quotient.mk v :
        V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}) =
        algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) μ •
          Submodule.Quotient.mk v := by
  refine ⟨isSimpleModule_quotient_sSup_ne_top he hh hbij, mk_ne_zero_of_bijective he hh hbij,
    ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_smul, he, Submodule.Quotient.mk_zero]
  · rw [← Submodule.Quotient.mk_smul, hh, algebraMap_smul, Submodule.Quotient.mk_smul]

omit [CharZero K] in
/-- The module `V` is not finite dimensional, when the polynomials in `f` applied to `v` give
each vector at most once. -/
theorem not_finite_of_injective
    (hinj : Function.Injective fun p : K[X] => aeval (ι K (f K)) p • v) :
    ¬ Module.Finite K V := fun hfin => by
  let φ : K[X] →ₗ[K] V :=
    ((LinearMap.toSpanSingleton (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V
      v).restrictScalars K).comp (aeval (ι K (f K))).toLinearMap
  have hφ : Function.Injective φ := hinj
  exact Polynomial.not_finite (Module.Finite.of_injective φ hφ)

omit [CharZero K] [Module K V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V] in
/-- The vector `v` is not zero, when the polynomials in `f` applied to `v` give each vector at
most once. -/
theorem ne_zero_of_injective
    (hinj : Function.Injective fun p : K[X] => aeval (ι K (f K)) p • v) : v ≠ 0 := fun h0 => by
  have h1 : (1 : K[X]) = 0 := hinj (by
    change aeval (ι K (f K)) 1 • v = aeval (ι K (f K)) 0 • v
    rw [h0, smul_zero, smul_zero])
  exact one_ne_zero h1

/-- When `μ` is not a natural number, the quotient by the sum of the proper submodules is not
finite dimensional. -/
theorem not_finite_quotient_sSup_ne_top (he : ι K (e K) • v = 0) (hh : ι K (h K) • v = μ • v)
    (hbij : Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • v) (hμ : ∀ j : ℕ, μ ≠ j) :
    ¬ Module.Finite K
      (V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}) := by
  have hrad := sSup_ne_top_eq_bot he hh hbij hμ
  intro hfin
  refine not_finite_of_injective hbij.1 ?_
  have hinj : Function.Injective
      ((sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V |
        N ≠ ⊤}).mkQ.restrictScalars K) := by
    refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    have h1 : m ∈ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤} :=
      (Submodule.Quotient.mk_eq_zero _).1 hm
    rwa [hrad, Submodule.mem_bot] at h1
  exact Module.Finite.of_injective _ hinj

/-- The eigenvalues of `h` on a quotient of `V` are among the `μ - 2k`: a vector of the quotient
on which `h` acts by a scalar that is none of them is zero. -/
theorem mk_eq_zero_of_ι_h_smul (he : ι K (e K) • v = 0) (hh : ι K (h K) • v = μ • v)
    (hsurj : Function.Surjective fun p : K[X] => aeval (ι K (f K)) p • v)
    (N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V) {c : K}
    (hc : ∀ k : ℕ, c ≠ μ - 2 * k) {m : V} (hm : ι K (h K) • m - c • m ∈ N) : m ∈ N := by
  obtain ⟨p, rfl⟩ := hsurj m
  change ι K (h K) • aeval (ι K (f K)) p • v - c • aeval (ι K (f K)) p • v ∈ N at hm
  change aeval (ι K (f K)) p • v ∈ N
  have hsum : ι K (h K) • aeval (ι K (f K)) p • v - c • aeval (ι K (f K)) p • v =
      ∑ k ∈ Finset.range (p.natDegree + 1), ((μ - 2 * k - c) * p.coeff k) • ι K (f K) ^ k • v := by
    rw [aeval_eq_sum_range, Finset.sum_smul, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_assoc, smul_comm (ι K (h K)) (p.coeff k), ι_h_smul_pow_smul he hh k]
    generalize ι K (f K) ^ k • v = w
    module
  rw [hsum] at hm
  have hterms := smul_pow_smul_mem_of_sum_mem he hh N p.natDegree
    (fun k => (μ - 2 * k - c) * p.coeff k) hm
  rw [aeval_eq_sum_range, Finset.sum_smul]
  refine sum_mem fun k hk => ?_
  have h1 := hterms k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hne : μ - 2 * (k : K) - c ≠ 0 := sub_ne_zero.2 fun h => hc k h.symm
  have h2 := N.smul_of_tower_mem (μ - 2 * (k : K) - c)⁻¹ h1
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] at h2
  rwa [smul_assoc]

/-- A vector of a quotient of `V` on which `h` acts by a scalar that is none of the `μ - 2k` is
zero. -/
theorem eq_zero_of_ι_h_smul_quotient (he : ι K (e K) • v = 0) (hh : ι K (h K) • v = μ • v)
    (hsurj : Function.Surjective fun p : K[X] => aeval (ι K (f K)) p • v)
    (N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V) {c : K}
    (hc : ∀ k : ℕ, c ≠ μ - 2 * k) {m : V ⧸ N}
    (hm : ι K (h K) • m = algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) c • m) :
    m = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [algebraMap_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq] at hm
  exact (Submodule.Quotient.mk_eq_zero _).2 (mk_eq_zero_of_ι_h_smul he hh hsurj N hc hm)

omit [CharZero K] [Module K V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V] in
/-- The element `f` acts injectively on `V`, when the polynomials in `f` applied to `v` give each
vector exactly once. -/
theorem eq_zero_of_ι_f_smul
    (hbij : Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • v) {m : V}
    (hm : ι K (f K) • m = 0) : m = 0 := by
  obtain ⟨p, rfl⟩ := hbij.2 m
  change ι K (f K) • aeval (ι K (f K)) p • v = 0 at hm
  have h1 : X * p = 0 := hbij.1 (by
    change aeval (ι K (f K)) (X * p) • v = aeval (ι K (f K)) 0 • v
    rw [map_mul, aeval_X, mul_smul, hm, map_zero, zero_smul])
  have hp : p = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h X_ne_zero
    · exact h
  change aeval (ι K (f K)) p • v = 0
  rw [hp, map_zero, zero_smul]

/-- When `μ` is not a natural number, the element `f` acts injectively on the quotient by the sum
of the proper submodules, which is zero. -/
theorem eq_zero_of_ι_f_smul_quotient (he : ι K (e K) • v = 0) (hh : ι K (h K) • v = μ • v)
    (hbij : Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • v) (hμ : ∀ j : ℕ, μ ≠ j)
    {m : V ⧸ sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V | N ≠ ⊤}}
    (hm : ι K (f K) • m = 0) : m = 0 := by
  have hrad := sSup_ne_top_eq_bot he hh hbij hμ
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hrad, Submodule.mem_bot] at hm
  rw [eq_zero_of_ι_f_smul hbij hm, Submodule.Quotient.mk_zero]

end Abstract

section Concrete

open LieModule LieAlgebra.IsKilling

variable (K : Type*) [Field K] [CharZero K]

/-- In the quotient of the enveloping algebra of `sl₂` by the left ideal generated by the vectors
of the positive root spaces and by the elements `x - χ(x)` for `x` in the Cartan subalgebra, when
`e` is a positive root vector: the class of `1` is killed by `e`, the element `h` acts on it by
`χ(h)`, and the polynomials in `f` applied to it give each element exactly once. -/
theorem highestWeight_mk_one (b : (rootSystem (cartan K)).Base)
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (χ : Module.Dual K (cartan K)) :
    ι K (e K) • (Submodule.Quotient.mk 1 : UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
        Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
          ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
          {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) = 0 ∧
      ι K (h K) • (Submodule.Quotient.mk 1 : UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
        Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
          ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
          {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) =
        χ (hCartan K) • (Submodule.Quotient.mk 1 :
          UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
            Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
              ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
              {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) ∧
      Function.Bijective fun p : K[X] => aeval (ι K (f K)) p •
        (Submodule.Quotient.mk 1 : UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
          Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
            ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
            {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) := by
  obtain ⟨α, hα⟩ := exists_root_apply_two K
  have hS : ∀ s ∈ ({u | ∃ α : (cartan K).root, b.IsPos α ∧
      ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
      {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)} :
        Set (UniversalEnvelopingAlgebra K (sl (Fin 2) K))),
      vermaRep K (χ (hCartan K)) s 1 = 0 := by
    rintro s (⟨β, hβ, x, hx, rfl⟩ | ⟨x, rfl⟩)
    · exact vermaRep_ι_apply_one_of_mem_rootSpace K _ ((hb β).1 hβ) hx
    · have h1 := vermaRep_ι_sub_apply_one K (χ (hCartan K)) x
      have h2 : χ x = x.1.val 0 0 * χ (hCartan K) := by
        conv_lhs => rw [eq_smul_hCartan K x, map_smul, smul_eq_mul]
      rwa [h2]
  have he : ι K (e K) ∈ Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
      ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
      {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)}) :=
    Ideal.subset_span (Or.inl ⟨α, (hb α).2 hα, e K, e_mem_rootSpace_of_apply K hα, rfl⟩)
  have hh : ι K (h K) - algebraMap K _ (χ (hCartan K)) ∈
      Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
        ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
        {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)}) :=
    Ideal.subset_span (Or.inr ⟨hCartan K, rfl⟩)
  exact ⟨smul_mk_one_of_mem he, smul_mk_one_of_sub_mem hh, bijective_aeval_smul_mk hS he hh⟩

/-- In the setting of `highestWeight_mk_one`, the quotient by the sum of the proper submodules is
irreducible, and the class of `1` in it is a nonzero vector killed by `e` on which `h` acts by
`χ(h)`. -/
theorem simple_quotient_mk_one (b : (rootSystem (cartan K)).Base)
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (χ : Module.Dual K (cartan K)) :
    IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
        ((UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
          Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
            ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
            {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) ⧸
          sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
            (UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
              Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
                ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
                {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) |
            N ≠ ⊤}) ∧
      (Submodule.Quotient.mk (Submodule.Quotient.mk 1) :
        (UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
          Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
            ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
            {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) ⧸
          sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
            (UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
              Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
                ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
                {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) |
            N ≠ ⊤}) ≠ 0 ∧
      ι K (e K) • (Submodule.Quotient.mk (Submodule.Quotient.mk 1) :
        (UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
          Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
            ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
            {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) ⧸
          sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
            (UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
              Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
                ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
                {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) |
            N ≠ ⊤}) = 0 ∧
      ι K (h K) • (Submodule.Quotient.mk (Submodule.Quotient.mk 1) :
        (UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
          Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
            ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
            {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) ⧸
          sSup {N : Submodule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
            (UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸
              Ideal.span ({u | ∃ α : (cartan K).root, b.IsPos α ∧
                ∃ x ∈ rootSpace (cartan K) (α.1 : cartan K → K), u = ι K x} ∪
                {u | ∃ x : cartan K, u = ι K (x : sl (Fin 2) K) - algebraMap K _ (χ x)})) |
            N ≠ ⊤}) =
        algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) (χ (hCartan K)) •
          Submodule.Quotient.mk (Submodule.Quotient.mk 1) := by
  have hV := highestWeight_mk_one K b hb χ
  exact simple_highestWeight_quotient hV.1 hV.2.1 hV.2.2

/-- A vector of a module of `U(sl₂)` killed by `e` is killed by the vectors of the root space of
every root with the value `2` at `h`. -/
theorem ι_smul_eq_zero_of_mem_rootSpace {M : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] {v : M}
    (he : ι K (e K) • v = 0) {χ : cartan K → K} (hχ : χ (hCartan K) = 2) {x : sl (Fin 2) K}
    (hx : x ∈ rootSpace (cartan K) χ) : ι K x • v = 0 := by
  rw [eq_smul_e_of_mem_rootSpace K hχ hx, map_smul, Algebra.smul_def, mul_smul, he, smul_zero]

/-- On a vector of a module of `U(sl₂)` on which `h` acts by the scalar `χ(h)`, for a linear form
`χ` on the Cartan subalgebra, every element `x` of the Cartan subalgebra acts by `χ(x)`. -/
theorem ι_cartan_smul {M : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] {v : M}
    (χ : Module.Dual K (cartan K))
    (hh : ι K (h K) • v =
      algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) (χ (hCartan K)) • v)
    (x : cartan K) :
    ι K (x : sl (Fin 2) K) • v =
      algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) (χ x) • v := by
  have hx : (x : sl (Fin 2) K) = x.1.val 0 0 • h K := congrArg Subtype.val (eq_smul_hCartan K x)
  have hx2 : χ x = x.1.val 0 0 * χ (hCartan K) := by
    conv_lhs => rw [eq_smul_hCartan K x, map_smul, smul_eq_mul]
  rw [hx2]
  generalize x.1.val 0 0 = c at hx
  rw [hx, map_smul, Algebra.smul_def, mul_smul, hh, ← mul_smul, ← map_mul]

end Concrete

end Sl2Chevalley

end LieAlgebra

end

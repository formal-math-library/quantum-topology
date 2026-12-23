import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Monomials

/-!
# Coefficients in the canonical basis

The coefficients of a monomial in divided powers in the canonical basis are Laurent polynomials that
are symmetric under `q ↦ q⁻¹`.

* `FurtherTheorems.CanonicalBasis.realSeries`: Laurent expansions with real coefficients.
* `FurtherTheorems.CanonicalBasis.coeff_coord_monomial`: the symmetry.
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB
open scoped RatFunc

/-- The Laurent expansion at `q = 0`, with real coefficients. -/
noncomputable def realSeries : RatFunc ℚ →+* LaurentSeries ℝ where
  toFun a := (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).map (algebraMap ℚ ℝ)
  map_one' := HahnSeries.ext (funext fun n => by
    rw [map_one, HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one, apply_ite
      (algebraMap ℚ ℝ), map_one, map_zero])
  map_mul' a b := by
    rw [map_mul]
    exact HahnSeries.map_mul (algebraMap ℚ ℝ).toNonUnitalRingHom
  map_zero' := HahnSeries.ext (funext fun n => by
    rw [map_zero, HahnSeries.map_coeff, HahnSeries.coeff_zero, HahnSeries.coeff_zero, map_zero])
  map_add' a b := HahnSeries.ext (funext fun n => by
    rw [map_add, HahnSeries.map_coeff, HahnSeries.coeff_add, map_add]
    rfl)

theorem coeff_realSeries (a : RatFunc ℚ) (n : ℤ) :
    (realSeries a).coeff n = ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff n : ℝ) := rfl

variable {I : Type*} {C : CartanDatum I}

/-- The coefficients of an element of the integral form are Laurent polynomials. -/
theorem coord_mem_laurentSubalgebra {x : LusztigAlgebraB C} (hx : x ∈ integralForm C)
    (b : canonicalBasis C) : (basis C).coord b x ∈ laurentSubalgebra ℤ ℚ := by
  rw [← Subalgebra.mem_toSubmodule, ← (isCanonicalBasisUpToSign_canonicalBasis C).2.1] at hx
  induction hx using Submodule.span_induction with
  | mem c hc =>
    by_cases h : (⟨c, hc⟩ : canonicalBasis C) = b
    · subst h
      rw [coord_self (⟨c, hc⟩ : canonicalBasis C)]
      exact one_mem _
    · rw [not_not.1 (mt (eq_of_coord_ne_zero (c := ⟨c, hc⟩)) h)]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [show r • x = (r : RatFunc ℚ) • x from rfl, map_smul]
    exact mul_mem r.2 hx

/-- The bar involution acts on the coefficients. -/
theorem coord_bar (x : LusztigAlgebraB C) (b : canonicalBasis C) :
    (basis C).coord b (bar C x) = ratFuncBar ((basis C).coord b x) := by
  have hx : x ∈ Submodule.span (RatFunc ℚ) (canonicalBasis C) := span_canonicalBasis C ▸ trivial
  induction hx using Submodule.span_induction with
  | mem c hc =>
    rw [(isCanonicalBasisUpToSign_canonicalBasis C).2.2.1 c hc]
    by_cases h : (⟨c, hc⟩ : canonicalBasis C) = b
    · subst h
      rw [coord_self (⟨c, hc⟩ : canonicalBasis C), map_one]
    · rw [not_not.1 (mt (eq_of_coord_ne_zero (c := ⟨c, hc⟩)) h), map_zero]
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x _ hx => rw [bar_smul, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, map_mul]

/-- The monomials in divided powers lie in the integral form and are fixed by the bar
involution. -/
theorem monomial_mem_and_bar {J : Type*} (w : J → List I) (l : List J) (s : List ℕ) :
    monomial C w l s ∈ integralForm C ∧ bar C (monomial C w l s) = monomial C w l s := by
  have h : ∀ (u : List I) (n : ℕ), wordPower C u n ∈ integralForm C ∧
      bar C (wordPower C u n) = wordPower C u n := fun u n => by
    refine ⟨Subalgebra.list_prod_mem _ fun x hx => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact (dividedPower C (i, n)).2
    · rw [wordPower, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => bar_dividedPower_theta C i n)
  refine ⟨Subalgebra.list_prod_mem _ fun x hx => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact (h _ _).1
  · rw [monomial, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun p _ => (h _ _).2)

/-- The coefficients of the monomials in the canonical basis are symmetric. -/
theorem coeff_coord_monomial {J : Type*} (w : J → List I) (l : List J) (s : List ℕ)
    (b : canonicalBasis C) (n : ℤ) :
    (realSeries ((basis C).coord b (monomial C w l s))).coeff (-n) =
      (realSeries ((basis C).coord b (monomial C w l s))).coeff n := by
  have h := monomial_mem_and_bar (C := C) w l s
  rw [coeff_realSeries, coeff_realSeries, ← coeff_algebraMap_ratFuncBar
    (mem_laurentSubalgebra_rat_of_mem_int (coord_mem_laurentSubalgebra h.1 b)), ← coord_bar, h.2]

/-- A non-zero element lies in one weight space at most. -/
theorem eq_of_mem_weightSpace {x : LusztigAlgebraB C} (hx : x ≠ 0) {ν ν' : I →₀ ℕ}
    (h : x ∈ weightSpace C ν) (h' : x ∈ weightSpace C ν') : ν = ν' := by
  by_contra hne
  exact hx (((LusztigAlgebraB.iSupIndep_weightSpace C).pairwiseDisjoint hne).le_bot ⟨h, h'⟩)

/-- An element of a weight space is a combination of the elements of the canonical basis in it. -/
theorem eq_sum_coord {ν : I →₀ ℕ}
    [Fintype {b : canonicalBasis C // (b : LusztigAlgebraB C) ∈ weightSpace C ν}]
    {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C ν) :
    x = ∑ b : {b : canonicalBasis C // (b : LusztigAlgebraB C) ∈ weightSpace C ν},
      (basis C).coord b.1 x • (b.1 : LusztigAlgebraB C) := by
  refine (basis C).ext_elem fun c => ?_
  change (basis C).coord c x = (basis C).coord c _
  rw [map_sum]
  by_cases hc : (c : LusztigAlgebraB C) ∈ weightSpace C ν
  · rw [Finset.sum_eq_single_of_mem ⟨c, hc⟩ (Finset.mem_univ _) fun b _ hb => ?_, map_smul,
      coord_self, smul_eq_mul, mul_one]
    rw [map_smul, not_not.1 (mt eq_of_coord_ne_zero fun h => hb (Subtype.ext h)), smul_zero]
  · rw [Finset.sum_eq_zero fun b _ => ?_, not_not.1 (mt (mem_weightSpace_of_coord_ne_zero hx) hc)]
    rw [map_smul, not_not.1 (mt (eq_of_coord_ne_zero (b := c) (c := b.1)) fun h => hc (h ▸ b.2)),
      smul_zero]

end FurtherTheorems.CanonicalBasis

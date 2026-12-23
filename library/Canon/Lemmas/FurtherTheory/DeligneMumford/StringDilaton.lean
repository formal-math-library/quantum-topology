/-
The string and the dilaton equation for the integrals of the cotangent line classes.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaZero
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.PushPolynomial

/-!
# The string and the dilaton equation

The class `ψ_i` is the class `ψ_i` pulled back by forgetting the last point plus the class `D_i` of
the section at the `i`-th point, which kills `ψ_i`, the class at the last point and the other
`D_j`.  So a product of cotangent line classes is pushed forward to `M̄_{g,n}` by lowering one
exponent, and a product with a power of the class at the last point to a multiple of a class `κ`.

## Main results

* `FurtherTheory.isPushforward_psiProduct_snoc_zero`, `FurtherTheory.integral_psiProduct_snoc_zero`:
  the string equation.
* `FurtherTheory.isPushforward_psiProduct_snoc_succ`, `FurtherTheory.integral_psiProduct_snoc_one`:
  the dilaton equation.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset Function

noncomputable section

namespace FurtherTheory

section Algebra

variable {ι R : Type*} [CommRing R] [DecidableEq ι]

/-- Powers of elements `a_i = p_i + D_i` where `D_i` kills `a_i`. -/
theorem pow_eq_add_of_mul_eq_zero {a p D : R} (h : a = p + D) (ha : a * D = 0) (k : ℕ) :
    a ^ k = p ^ k + if k = 0 then 0 else D * p ^ (k - 1) := by
  obtain _ | k := k
  · simp
  have hk : ∀ j, a ^ (j + 1) = a * p ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 : a * a = a * p := by rw [← sub_eq_zero, ← mul_sub, h, add_sub_cancel_left, ← h, ha]
      rw [pow_succ, ih]
      linear_combination p ^ j * h2
  rw [if_neg k.succ_ne_zero, hk, Nat.add_sub_cancel, h, pow_succ]
  ring

/-- **A product of powers of elements `a_i = p_i + D_i`**, where `D_i` kills `a_i` and the other
`D_j`. -/
theorem prod_pow_eq_add_sum {a p D : ι → R} (h : ∀ i, a i = p i + D i) (ha : ∀ i, a i * D i = 0)
    (hD : ∀ i j, i ≠ j → D i * D j = 0) (k : ι → ℕ) (s : Finset ι) :
    ∏ i ∈ s, a i ^ k i = ∏ i ∈ s, p i ^ k i +
      ∑ j ∈ s, if k j = 0 then 0 else D j * ∏ i ∈ s, p i ^ update k j (k j - 1) i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h1 : ∀ j ∈ s, (if k j = 0 then 0 else
        D j * ∏ i ∈ insert x s, p i ^ update k j (k j - 1) i) =
          p x ^ k x * if k j = 0 then 0 else D j * ∏ i ∈ s, p i ^ update k j (k j - 1) i := by
      intro j hj
      split_ifs
      · simp
      · rw [prod_insert hx, update_of_ne (ne_of_mem_of_not_mem hj hx).symm]
        ring
    have h2 : ∀ j ∈ s, D x * (if k j = 0 then 0 else
        D j * ∏ i ∈ s, p i ^ update k j (k j - 1) i) = 0 := by
      intro j hj
      split_ifs
      · simp
      · rw [← mul_assoc, hD x j (ne_of_mem_of_not_mem hj hx).symm, zero_mul]
    have h3 : ∏ i ∈ insert x s, p i ^ update k x (k x - 1) i =
        p x ^ (k x - 1) * ∏ i ∈ s, p i ^ k i := by
      rw [prod_insert hx, update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by
        rw [update_of_ne (ne_of_mem_of_not_mem hi hx)])
    rw [prod_insert hx, ih, pow_eq_add_of_mul_eq_zero (h x) (ha x), prod_insert hx, sum_insert hx,
      sum_congr rfl h1, ← mul_sum, h3]
    have h4 := sum_eq_zero h2
    rw [← mul_sum] at h4
    split_ifs
    · ring
    · linear_combination p x ^ (k x - 1) * h4

end Algebra

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- The product of a family of central elements, in the centre. -/
theorem coe_prod_center {R : Type*} [Ring R] {n : ℕ} (z : Fin n → Subring.center R) :
    ((∏ i, z i : Subring.center R) : R) = (List.ofFn fun i => (z i : R)).prod := by
  rw [← List.prod_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
  rfl

/-- The product of powers for central elements of a ring that need not be commutative. -/
theorem prod_ofFn_pow_eq_add_sum {R : Type*} [Ring R] {n : ℕ} {a p D : Fin n → R}
    (hc : ∀ i, a i ∈ Subring.center R) (hp : ∀ i, p i ∈ Subring.center R)
    (h : ∀ i, a i = p i + D i) (ha : ∀ i, a i * D i = 0) (hD : ∀ i j, i ≠ j → D i * D j = 0)
    (k : Fin n → ℕ) : (List.ofFn fun i => a i ^ k i).prod = (List.ofFn fun i => p i ^ k i).prod +
      ∑ j, if k j = 0 then 0 else
        D j * (List.ofFn fun i => p i ^ update k j (k j - 1) i).prod := by
  have hDc : ∀ i, D i ∈ Subring.center R := fun i => by
    rw [← sub_eq_of_eq_add' (h i)]
    exact Subring.sub_mem _ (hc i) (hp i)
  have key := congrArg Subtype.val (prod_pow_eq_add_sum
    (a := fun i => (⟨_, hc i⟩ : Subring.center R)) (p := fun i => ⟨_, hp i⟩)
    (D := fun i => ⟨_, hDc i⟩) (fun i => Subtype.ext (h i)) (fun i => Subtype.ext (ha i))
    (fun i j hij => Subtype.ext (hD i j hij)) k univ)
  rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, coe_prod_center, coe_prod_center] at key
  refine key.trans (congrArg _ (sum_congr rfl fun j _ => ?_))
  split_ifs
  · rfl
  · rw [Subring.coe_mul, coe_prod_center]
    rfl

/-- A class of even degree is central. -/
theorem mem_center_of_isPureDegree {X : Type*} [TopologicalSpace X] {k : ℕ} (hk : Even k)
    {x : ComplexCohomology X} (hx : IsPureDegree k x) :
    x ∈ Subring.center (ComplexCohomology X) := by
  obtain ⟨a, rfl⟩ := hx
  rw [Subring.mem_center_iff, ComplexCohomology.of, DirectSum.lof_eq_of]
  exact fun y => (commute_of_even ℂ hk a y).eq.symm

variable (hM : M.IsDeligneMumford)
include hM

/-- **Cotangent line classes and forgetting a point**: a product of powers is the product pulled
back plus one term for every point, with the class of the section there. -/
theorem psiProduct_snoc_zero {m : ℕ} (h : 2 < 2 * g + (m + 1)) (pt : M.space 0 3)
    {D : Fin (m + 1) → ComplexCohomology (M.space g (m + 2))}
    (hD : ∀ i, IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1
      (D i)) (k : Fin (m + 1) → ℕ) :
    psiProduct M (g := g) (Fin.snoc k 0 : Fin (m + 2) → ℕ) =
      ComplexCohomology.pullback (M.forget h) (psiProduct M k) +
        ∑ j, if k j = 0 then 0 else
          D j * ComplexCohomology.pullback (M.forget h) (psiProduct M (update k j (k j - 1))) := by
  have := subsingleton_space_zero_three hM
  have hF := psiGluingFacts_of_isDeligneMumford hM
  have hG := forgetFacts_of_isDeligneMumford hM
  have hpair : ∀ a : ComplexCohomology (M.space g (m + 2)),
      (∀ c, M.integral g (m + 2) (a * c) = 0) → a = 0 :=
    fun a => eq_zero_of_integral_mul hM (by omega)
  -- the classes in the centre
  have hc : ∀ i : Fin (m + 1), M.psiClass (g := g) i.castSucc ∈ Subring.center _ := fun i =>
    mem_center_of_isPureDegree even_two ⟨_, rfl⟩
  have hp : ∀ i : Fin (m + 1), ComplexCohomology.pullback (M.forget h) (M.psiClass i) ∈
      Subring.center _ := fun i =>
    mem_center_of_isPureDegree even_two (IsPureDegree.pullback _ ⟨_, rfl⟩)
  have hψ : ∀ i, M.psiClass (g := g) i.castSucc =
      ComplexCohomology.pullback (M.forget h) (M.psiClass i) + D i := fun i =>
    hG.psiClass_castSucc g m h i pt (D i) (hD i)
  -- the class of a section kills the class at its point and the classes of the other sections
  have hψD : ∀ i, M.psiClass (g := g) i.castSucc * D i = 0 := fun i =>
    (psiClass_mul_eq_zero hF h hpair i pt (hD i)).1
  have hDD : ∀ i j, i ≠ j → D i * D j = 0 := fun i j hij => by
    refine mul_eq_zero_of_pullback_eq_zero hpair (hD i) ?_
    rw [← sub_eq_of_eq_add' (hψ j), map_sub, pullback_sectionMap_psiClass_of_ne hF h hij.symm,
      singularCohomologyRingMap_map, hG.forget_sectionMap, singularCohomologyRingMap_id]
    exact sub_self _
  have hpull : ∀ k : Fin (m + 1) → ℕ, ComplexCohomology.pullback (M.forget h) (psiProduct M k) =
      (List.ofFn fun i => ComplexCohomology.pullback (M.forget h) (M.psiClass i) ^ k i).prod :=
    fun k => by
      rw [psiProduct, map_list_prod, List.map_ofFn]
      exact congrArg _ (congrArg _ (funext fun i => map_pow _ _ _))
  have hL : psiProduct M (g := g) (Fin.snoc k 0 : Fin (m + 2) → ℕ) =
      (List.ofFn fun i : Fin (m + 1) => M.psiClass (g := g) i.castSucc ^ k i).prod := by
    rw [psiProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Fin.snoc_last, pow_zero, mul_one]
    exact congrArg _ (congrArg _ (funext fun i => by rw [Fin.snoc_castSucc]))
  simp only [hL, hpull]
  exact prod_ofFn_pow_eq_add_sum hc hp hψ hψD hDD k

/-- **The string equation**: forgetting the last point lowers one exponent. -/
theorem isPushforward_psiProduct_snoc_zero (h : 2 < 2 * g + n) (k : Fin n → ℕ) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (psiProduct M (Fin.snoc k 0 : Fin (n + 1) → ℕ))
      (∑ j, if k j = 0 then 0 else psiProduct M (update k j (k j - 1))) := by
  obtain _ | m := n
  · intro c
    have : psiProduct M (g := g) (Fin.snoc k 0 : Fin 1 → ℕ) = 1 := by
      simp [psiProduct, List.ofFn_succ, Fin.snoc]
    rw [univ_eq_empty, sum_empty, zero_mul, map_zero, this, one_mul, integral_pullback_forget hM h]
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  choose D hD _ using fun i => exists_sectionClass hM h i pt
  have hs := fun i => (forgetFacts_of_isDeligneMumford hM).forget_sectionMap g m h i pt
  have h0 : IsPushforward (M.forget h) (M.integral g (m + 2)) (M.integral g (m + 1))
      (ComplexCohomology.pullback (M.forget h) (psiProduct M k)) 0 := fun c => by
    rw [zero_mul, map_zero, ← map_mul, integral_pullback_forget hM h]
  have h1 := StableMappingClass.IsPushforward.add h0 (StableMappingClass.IsPushforward.sum
    (s := univ) (a := fun j => if k j = 0 then 0 else
      D j * ComplexCohomology.pullback (M.forget h) (psiProduct M (update k j (k j - 1))))
    (b := fun j => if k j = 0 then 0 else psiProduct M (update k j (k j - 1))) fun j _ => by
      split_ifs
      · exact StableMappingClass.isPushforward_zero
      · have := isPushforward_mul_section (hs j) (hD j)
          (ComplexCohomology.pullback (M.forget h) (psiProduct M (update k j (k j - 1))))
        rwa [singularCohomologyRingMap_map, hs j, singularCohomologyRingMap_id] at this)
  rwa [zero_add, ← psiProduct_snoc_zero hM h pt hD] at h1

/-- **The string equation** for the integrals. -/
theorem integral_psiProduct_snoc_zero (h : 2 < 2 * g + n) (k : Fin n → ℕ) :
    M.integral g (n + 1) (psiProduct M (Fin.snoc k 0 : Fin (n + 1) → ℕ)) =
      ∑ j, if k j = 0 then 0 else M.integral g n (psiProduct M (update k j (k j - 1))) := by
  have := isPushforward_psiProduct_snoc_zero hM h k 1
  rw [mul_one, map_one, mul_one, map_sum] at this
  rw [← this]
  exact sum_congr rfl fun j _ => by rw [apply_ite (M.integral g n), map_zero]

/-- **Forgetting a point with a power of its class**: a multiple of a class `κ`. -/
theorem isPushforward_psiProduct_snoc_succ (h : 2 < 2 * g + n) (k : Fin n → ℕ) (j : ℕ) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (psiProduct M (Fin.snoc k (j + 1) : Fin (n + 1) → ℕ))
      (kappaClass M j g n * psiProduct M k) := by
  have := subsingleton_space_zero_three hM
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  have hκ := isPushforward_kappaClass M h (exists_isPushforward_space hM h _ _
    (M.psiClass (Fin.last n) ^ (j + 1)))
  have hl : ∀ x : ComplexCohomology (M.space g (n + 1)),
      Commute (M.psiClass (Fin.last n) ^ (j + 1)) x := fun x =>
    (commute_psiClass M (Fin.last n) x).pow_left (j + 1)
  convert StableMappingClass.IsPushforward.projection hκ (psiProduct M k) using 1
  rw [psiProduct, psiProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, Fin.snoc_last, map_list_prod, List.map_ofFn, (hl _).eq]
  refine prod_ofFn_mul_congr hl fun i => ?_
  have := aeval_mul_congr (psiClass_castSucc_mul_last hM (psiGluingFacts_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM) pt (fun _ _ h _ => eq_zero_of_integral_mul hM h) h i)
    (commute_psiClass M (Fin.last n)) (Polynomial.X ^ k i)
  rw [map_pow, map_pow, Polynomial.aeval_X, Polynomial.aeval_X] at this
  rw [Fin.snoc_castSucc, pow_succ', ← mul_assoc, this, mul_assoc, Function.comp_apply, map_pow]

/-- **The dilaton equation** for the integrals. -/
theorem integral_psiProduct_snoc_one (h : 2 < 2 * g + n) (k : Fin n → ℕ) :
    M.integral g (n + 1) (psiProduct M (Fin.snoc k 1 : Fin (n + 1) → ℕ)) =
      (2 * (g : ℂ) - 2 + n) * M.integral g n (psiProduct M k) := by
  have := isPushforward_psiProduct_snoc_succ hM h k 0 1
  rwa [kappaClass_zero_eq hM (psiGluingFacts_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM) h, mul_one,
    map_one, mul_one, smul_one_mul, map_smul, smul_eq_mul, eq_comm] at this

end FurtherTheory

import Canon.Lemmas.LMOV.Expansion
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Canon.Published2.SymmetricFunction.HallProduct
import Canon.Published2.SymmetricFunction.IntegralSeries

/-!
# Products of Schur functions of several families of variables

## Main results

* `Published2.SymmetricFunction.hallProduct_schur_schur`: the products are orthonormal.
* `Published2.SymmetricFunction.mem_integralForm_iff`: a symmetric function has coefficients in `O`
  if and only if its scalar products with the products of Schur functions lie in `O`.
* `Published2.SymmetricFunction.mem_integralSeries_iff`: the same for series.
-/

noncomputable section

namespace Published2.SymmetricFunction

open Finset MvPolynomial _root_.SymmetricFunction LMOV
open scoped Nat

variable {k : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]

variable (K) in
/-- The product `∏ s_(A i)(xⁱ)` as a polynomial in the power sums. -/
def schurFamily (A : Fin k → YoungDiagram) : MvPolynomial (Fin k × ℕ) K :=
  ∏ i, specializePowerSum (fun j => X (i, j - 1)) (schur ℚ (A i))

/-- A Schur function of one family through its expansion. -/
theorem specializePowerSum_eq_rename {ι : Type*} (i : ι) (A : YoungDiagram) :
    specializePowerSum (fun j => (X (i, j - 1) : MvPolynomial (ι × ℕ) K)) (schur ℚ A) =
      rename (Prod.mk i) (map (algebraMap ℚ K) (powerSumExpansion A)) := by
  rw [specializePowerSum_eq_aeval]
  simp only [Nat.add_sub_cancel]
  induction powerSumExpansion A using MvPolynomial.induction_on with
  | C r => rw [aeval_C, map_C, rename_C, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp [ha, hb]
  | mul_X a m ha => simp [ha]

/-- The coefficients of a product of Schur functions. -/
theorem coeff_schur (A : Fin k → YoungDiagram) (n : Fin k × ℕ →₀ ℕ) :
    (schurFamily K A).coeff n = algebraMap ℚ K (tupleCoeff A n) := by
  simp only [schurFamily, specializePowerSum_eq_rename]
  rw [coeff_prod_rename, tupleCoeff, map_prod]
  exact prod_congr rfl fun i _ => coeff_map _ _ _

/-- A product of Schur functions is homogeneous in each family. -/
theorem familyDegree_eq {A : Fin k → YoungDiagram} {n : Fin k × ℕ →₀ ℕ}
    (h : (schurFamily K A).coeff n ≠ 0) : familyDegree n = fun i => (A i).card := by
  rw [coeff_schur, tupleCoeff, map_prod] at h
  refine funext fun i => weight_eq_card_of_coeff_ne_zero fun h0 => h ?_
  exact prod_eq_zero (mem_univ i) (by rw [schurCoeff, h0, map_zero])

/-- The coefficient of a product of Schur functions in a product of power sums. -/
theorem tupleExpansion_eq (n : Fin k × ℕ →₀ ℕ) (A : Fin k → YoungDiagram) :
    tupleExpansion n A = (n.prod fun p e => (p.2 + 1) ^ e * e ! : ℕ) * tupleCoeff A n := by
  have h (μ : ℕ →₀ ℕ) (B : YoungDiagram) :
      expansionCoeff μ B = cycleTypeCentralizer μ * schurCoeff B μ := by
    refine Eq.trans ?_ (schurBasis_repr_prod_powerSum μ B)
    rw [expansionCoeff, powerSumBasis, Module.Basis.map_repr]
    simp [powerSumEquiv, monomial_eq, map_finsuppProd]
  have hz : (n.prod fun p e => (p.2 + 1) ^ e * e !) = ∏ i, cycleTypeCentralizer (n.curry i) := by
    simp only [cycleTypeCentralizer, Finsupp.prod]
    rw [prod_finset_product n.support univ (fun i => (n.curry i).support) fun p => by
      simp [Finsupp.curry_apply]]
    simp [Finsupp.curry_apply]
  rw [tupleExpansion, tupleCoeff, hz, Nat.cast_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => h _ _

/-- The scalar product with a product of Schur functions. -/
theorem hallProduct_schur (A : Fin k → YoungDiagram) (G : MvPowerSeries (Fin k × ℕ) K) :
    hallProduct (schurFamily K A) G = ∑ n ∈ monomialsOfSize fun i => (A i).card,
      algebraMap ℚ K (tupleExpansion n A) * MvPowerSeries.coeff n G := by
  rw [hallProduct]
  refine (sum_subset (fun n hn => ?_) fun n _ hn => ?_).trans (sum_congr rfl fun n _ => ?_)
  · exact mem_monomialsOfSize.2 (familyDegree_eq (mem_support_iff.1 hn))
  · rw [notMem_support_iff.1 hn, zero_mul, zero_mul]
  · rw [coeff_schur, tupleExpansion_eq, map_mul, map_natCast]
    ring

/-- The products of Schur functions are orthonormal. -/
theorem hallProduct_schur_schur (A B : Fin k → YoungDiagram) [Decidable (A = B)] :
    hallProduct (schurFamily K A) (schurFamily K B : MvPowerSeries (Fin k × ℕ) K) =
      if A = B then 1 else 0 := by
  have h := congrArg (algebraMap ℚ K) (sum_schurCoeff_mul_expansion A B)
  rw [map_sum] at h
  rw [hallProduct_schur]
  refine (sum_congr rfl fun n _ => ?_).trans (h.trans (by split_ifs <;> simp))
  rw [coeff_coe, coeff_schur, ← map_mul, tupleExpansion_eq, tupleExpansion_eq]
  exact congrArg _ (by ring)

/-- A series is the sum of the products of Schur functions with its scalar products. -/
theorem coeff_sum_hallProduct (G : MvPowerSeries (Fin k × ℕ) K) (D : Finset (Fin k → ℕ))
    (m : Fin k × ℕ →₀ ℕ) [Decidable (familyDegree m ∈ D)] :
    (∑ N ∈ D, ∑ A ∈ tuplesOfSize N, C (hallProduct (schurFamily K A) G) * schurFamily K A).coeff m =
      if familyDegree m ∈ D then MvPowerSeries.coeff m G else 0 := by
  classical
  have h (N : Fin k → ℕ) :
      (∑ A ∈ tuplesOfSize N, C (hallProduct (schurFamily K A) G) * schurFamily K A).coeff m =
        if familyDegree m = N then MvPowerSeries.coeff m G else 0 := by
    rw [coeff_sum]
    split_ifs with hN
    · refine (sum_congr rfl fun A hA => ?_ : _ = ∑ A ∈ tuplesOfSize N, ∑ n ∈ monomialsOfSize N,
        MvPowerSeries.coeff n G * algebraMap ℚ K (tupleExpansion n A * tupleCoeff A m)).trans ?_
      · rw [coeff_C_mul, coeff_schur, hallProduct_schur, funext (mem_tuplesOfSize.1 hA), sum_mul]
        exact sum_congr rfl fun n _ => by rw [map_mul]; ring
      · rw [sum_comm, sum_eq_single m]
        · rw [← mul_sum, ← map_sum, ← hN, sum_expansion_mul_schurCoeff, if_pos rfl, map_one,
            mul_one]
        · intro n hn hne
          rw [← mul_sum, ← map_sum, ← mem_monomialsOfSize.1 hn, sum_expansion_mul_schurCoeff,
            if_neg hne, map_zero, mul_zero]
        · exact fun hm => absurd (mem_monomialsOfSize.2 hN) hm
    · refine sum_eq_zero fun A hA => ?_
      rw [coeff_C_mul]
      by_contra hc
      exact hN ((familyDegree_eq (right_ne_zero_of_mul hc)).trans (funext (mem_tuplesOfSize.1 hA)))
  rw [coeff_sum, sum_congr rfl fun N _ => h N, sum_ite_eq]
  split_ifs <;> rfl

/-- The change of coefficients of a Schur function. -/
theorem map_schur_intCast (A : YoungDiagram) : map (Int.castRingHom ℚ) (schur ℤ A) = schur ℚ A := by
  rw [schur, schur, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext1 i j
  simp only [Matrix.map_apply, Matrix.of_apply, complete]
  split_ifs <;> simp

variable (O : Subring K)

/-- An integral symmetric function of one family has coefficients in `O`. -/
theorem map_intCast_mem_integralForm {ι : Type*} (i : ι) (f : MvPolynomial ℕ ℤ) :
    specializePowerSum (fun j => (X (i, j - 1) : MvPolynomial (ι × ℕ) K))
      (map (Int.castRingHom ℚ) f) ∈ integralForm O := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simpa using add_mem ha hb
  | mul_X a m ha =>
    rw [map_mul, map_mul, map_X]
    refine mul_mem ha (Algebra.subset_adjoin ⟨(i, m + 1), ?_⟩)
    simp only [complete]
    rw [if_neg (by omega), if_neg (by omega)]
    simp

/-- A product of integral symmetric functions, one for each family, is a combination of products of
Schur functions. -/
theorem prod_mem_span (f : Fin k → MvPolynomial ℕ ℤ) :
    ∏ i, specializePowerSum (fun j => (X (i, j - 1) : MvPolynomial (Fin k × ℕ) K))
      (map (Int.castRingHom ℚ) (f i)) ∈
      Submodule.span O (Set.range (schurFamily (k := k) K)) := by
  have hexp (i : Fin k) : map (Int.castRingHom ℚ) (f i) =
      ∑ A ∈ ((schurBasis ℤ).repr (f i)).support, ((schurBasis ℤ).repr (f i) A) • schur ℚ A := by
    conv_lhs => rw [← (schurBasis ℤ).linearCombination_repr (f i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact sum_congr rfl fun A _ => by rw [map_zsmul, schurBasis_apply, map_schur_intCast]
  rw [prod_congr rfl fun i _ => by rw [hexp i, map_sum], prod_univ_sum]
  refine sum_mem fun A _ => ?_
  have h : schurFamily K A ∈ Submodule.span O (Set.range (schurFamily (k := k) K)) :=
    Submodule.subset_span (Set.mem_range_self A)
  rw [prod_congr rfl fun i _ => map_zsmul _ _ _, prod_smul]
  exact zsmul_mem h _

/-- The symmetric functions with coefficients in `O` are the combinations of products of Schur
functions with coefficients in `O`. -/
theorem integralForm_eq_span : Subalgebra.toSubmodule (integralForm O) =
    Submodule.span O (Set.range (schurFamily (k := k) K)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [integralForm, Algebra.adjoin_eq_span, Submodule.span_le]
    intro x hx
    suffices h : ∃ f : Fin k → MvPolynomial ℕ ℤ, x = ∏ i, specializePowerSum
        (fun j => (X (i, j - 1) : MvPolynomial (Fin k × ℕ) K)) (map (Int.castRingHom ℚ) (f i)) by
      obtain ⟨f, rfl⟩ := h
      exact prod_mem_span O f
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      refine ⟨Function.update 1 p.1 (complete ℤ p.2), ?_⟩
      rw [prod_eq_single p.1 (fun i _ hi => by rw [Function.update_of_ne hi]; simp) (by simp),
        Function.update_self]
      simp only [complete]
      split_ifs <;> simp
    | one => exact ⟨1, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := hy
      exact ⟨f * g, by simp [prod_mul_distrib]⟩
  · rintro _ ⟨A, rfl⟩
    refine (Subalgebra.mem_toSubmodule _).2 (prod_mem fun i _ => ?_)
    exact map_schur_intCast (A i) ▸ map_intCast_mem_integralForm O i _

/-- The scalar products of a symmetric function with coefficients in `O` with the products of Schur
functions lie in `O`. -/
theorem hallProduct_mem {F : MvPolynomial (Fin k × ℕ) K} (hF : F ∈ integralForm O)
    (A : Fin k → YoungDiagram) :
    hallProduct (schurFamily K A) (F : MvPowerSeries (Fin k × ℕ) K) ∈ O := by
  classical
  rw [← Subalgebra.mem_toSubmodule, integralForm_eq_span] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, rfl⟩ := hx
    rw [hallProduct_schur_schur]
    split_ifs
    exacts [one_mem O, zero_mem O]
  | zero => simp [hallProduct]
  | add x y _ _ hx hy => simpa [hallProduct, mul_add, add_mul, sum_add_distrib] using add_mem hx hy
  | smul c x _ hx =>
    convert mul_mem c.2 hx using 1
    rw [hallProduct, hallProduct, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [coeff_coe, coeff_coe, Subring.smul_def, coeff_smul, smul_eq_mul]
    ring

/-- The sum of products of Schur functions with scalar products in `O` has coefficients in `O`. -/
theorem sum_hallProduct_mem {G : MvPowerSeries (Fin k × ℕ) K}
    (hG : ∀ A : Fin k → YoungDiagram, hallProduct (schurFamily K A) G ∈ O)
    (D : Finset (Fin k → ℕ)) :
    ∑ N ∈ D, ∑ A ∈ tuplesOfSize N, C (hallProduct (schurFamily K A) G) * schurFamily K A ∈
      integralForm O := by
  refine sum_mem fun N _ => sum_mem fun A _ => ?_
  have h := (integralForm O).smul_mem (x := schurFamily K A)
    (prod_mem fun i _ => map_schur_intCast (A i) ▸ map_intCast_mem_integralForm O i _) ⟨_, hG A⟩
  rwa [Subring.smul_def, smul_eq_C_mul] at h

/-- A symmetric function has coefficients in `O` if and only if its scalar products with the
products of Schur functions lie in `O`. -/
theorem mem_integralForm_iff {F : MvPolynomial (Fin k × ℕ) K} : F ∈ integralForm O ↔
    ∀ A : Fin k → YoungDiagram,
      hallProduct (schurFamily K A) (F : MvPowerSeries (Fin k × ℕ) K) ∈ O := by
  classical
  refine ⟨hallProduct_mem O, fun h => ?_⟩
  convert sum_hallProduct_mem O h (F.support.image familyDegree) using 1
  ext m
  rw [coeff_sum_hallProduct, coeff_coe]
  split_ifs with hm
  · rfl
  · exact notMem_support_iff.1 fun h' => hm (mem_image_of_mem _ h')

/-- A symmetric series has coefficients in `O` if and only if its scalar products with the products
of Schur functions lie in `O`. -/
theorem mem_integralSeries_iff {G : MvPowerSeries (Fin k × ℕ) K} : G ∈ integralSeries O ↔
    ∀ A : Fin k → YoungDiagram, hallProduct (schurFamily K A) G ∈ O := by
  classical
  refine ⟨fun h A => ?_, fun h s => ?_⟩
  · obtain ⟨F, hF, h⟩ := h (schurFamily K A).support
    convert hallProduct_mem O hF A using 1
    exact sum_congr rfl fun n hn => by rw [coeff_coe, h n hn]
  · refine ⟨_, sum_hallProduct_mem O h (s.image familyDegree), fun m hm => ?_⟩
    rw [coeff_sum_hallProduct, if_pos (mem_image_of_mem _ hm)]

/-- The symmetric series with coefficients in `O` are the sums of products of Schur functions with
coefficients in `O`; in each monomial only finitely many terms are not zero. -/
theorem mem_integralSeries_iff_exists {G : MvPowerSeries (Fin k × ℕ) K} : G ∈ integralSeries O ↔
    ∃ c : (Fin k → YoungDiagram) → O, ∀ n, MvPowerSeries.coeff n G =
      ∑ᶠ A : Fin k → YoungDiagram, (c A : K) * (schurFamily K A).coeff n := by
  classical
  have hfin (c : (Fin k → YoungDiagram) → K) (n : Fin k × ℕ →₀ ℕ) :
      ∑ᶠ A : Fin k → YoungDiagram, c A * (schurFamily K A).coeff n =
        ∑ A ∈ tuplesOfSize (familyDegree n), c A * (schurFamily K A).coeff n := by
    refine finsum_eq_sum_of_support_subset _ fun A hA => ?_
    rw [familyDegree_eq (right_ne_zero_of_mul hA)]
    exact mem_tuplesOfSize.2 fun _ => rfl
  rw [mem_integralSeries_iff]
  refine ⟨fun h => ⟨fun A => ⟨_, h A⟩, fun n => ?_⟩, fun ⟨c, hc⟩ B => ?_⟩
  · rw [hfin]
    have h1 := coeff_sum_hallProduct G {familyDegree n} n
    rw [if_pos (mem_singleton_self _), sum_singleton, coeff_sum] at h1
    exact h1.symm.trans (sum_congr rfl fun A _ => coeff_C_mul _ _ _)
  · convert (c B).2
    have h1 : ∑ A ∈ tuplesOfSize fun i => (B i).card, (c A : K) *
        hallProduct (schurFamily K B) (schurFamily K A : MvPowerSeries (Fin k × ℕ) K) = c B := by
      simp only [hallProduct_schur_schur, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq, if_pos (mem_tuplesOfSize.2 fun _ => rfl)]
    rw [← h1]
    simp only [hallProduct, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [hc, hfin, familyDegree_eq (mem_support_iff.1 hn), mul_sum, sum_mul]
    exact sum_congr rfl fun A _ => by rw [coeff_coe]; ring

end Published2.SymmetricFunction

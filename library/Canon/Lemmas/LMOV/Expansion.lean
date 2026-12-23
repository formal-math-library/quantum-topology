/-
The expansion of the generating series of coloured invariants in power sums.
-/
import Canon.LMOV.Basic
import Canon.Lemmas.QuiverSeries.Fields
import Canon.Lemmas.SymmetricFunction.PowerSumBasis

/-!
# Expansion in power sums

The monomials in the power sums of several families of variables and the products of Schur
functions of the same degrees are related by a pair of inverse matrices with rational entries.

## Main results

* `LMOV.coeff_schurProduct_one`: the coefficients of a product of Schur functions.
* `LMOV.sum_expansion_mul_schurCoeff`, `LMOV.sum_schurCoeff_mul_expansion`: the two matrices are
  inverse to each other.
* `LMOV.partitionFunction_apply`, `LMOV.plethysticSum_apply`: the coefficients as finite sums.
-/

noncomputable section

open Finset MvPolynomial Homfly SymmetricFunction

namespace LMOV

/-- The diagrams of a size are finite in number. -/
theorem finite_setOf_card_eq (m : ℕ) : {A : YoungDiagram | A.card = m}.Finite := by
  classical
  refine Set.Finite.of_finite_image
    (f := fun A : YoungDiagram => A.cells) ?_ fun A _ B _ h => YoungDiagram.ext h
  refine ((range m ×ˢ range m).powerset).finite_toSet.subset ?_
  rintro _ ⟨A, hA, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun c hc => ?_)
  obtain ⟨i, j⟩ := c
  have hi : ((range (i + 1)).map ⟨fun x => (x, j), fun x y h => (Prod.ext_iff.1 h).1⟩).card ≤
      A.cells.card := Finset.card_le_card fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact A.up_left_mem (Nat.lt_succ_iff.1 (mem_range.1 hy)) le_rfl ((A.mem_cells _).1 hc)
  have hj : ((range (j + 1)).map ⟨fun y => (i, y), fun x y h => (Prod.ext_iff.1 h).2⟩).card ≤
      A.cells.card := Finset.card_le_card fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact A.up_left_mem le_rfl (Nat.lt_succ_iff.1 (mem_range.1 hy)) ((A.mem_cells _).1 hc)
  rw [Finset.card_map, Finset.card_range] at hi hj
  have hA' : A.cells.card = m := hA
  simp only [mem_product, mem_range]
  omega

/-- The diagrams with `m` cells. -/
def diagramsOfSize (m : ℕ) : Finset YoungDiagram :=
  (finite_setOf_card_eq m).toFinset

/-- Membership among the diagrams of a size. -/
@[simp]
theorem mem_diagramsOfSize {m : ℕ} {A : YoungDiagram} : A ∈ diagramsOfSize m ↔ A.card = m :=
  Set.Finite.mem_toFinset _

/-- The only diagram without cells is the empty one. -/
theorem card_eq_zero_iff {A : YoungDiagram} : A.card = 0 ↔ A = ⊥ := by
  refine ⟨fun h => YoungDiagram.ext ?_, fun h => h ▸ rfl⟩
  rw [Finset.card_eq_zero.1 (show A.cells.card = 0 from h)]
  rfl

/-- The coefficient of `p_μ` in `s_A`. -/
def schurCoeff (A : YoungDiagram) (μ : ℕ →₀ ℕ) : ℚ :=
  (powerSumExpansion A).coeff μ

/-- The coefficient of `s_A` in `p_μ`. -/
def expansionCoeff (μ : ℕ →₀ ℕ) (A : YoungDiagram) : ℚ :=
  powerSumBasis.repr (monomial μ 1) A

/-- The cycle types of the partitions of `m`. -/
def typesOfSize (m : ℕ) : Finset (ℕ →₀ ℕ) :=
  (diagramsOfSize m).biUnion fun A => (powerSumExpansion A).support

/-- A monomial is the sum of the Schur functions with its coefficients. -/
theorem sum_expansionCoeff_mul_schurCoeff {m : ℕ} {μ : ℕ →₀ ℕ}
    (hμ : Finsupp.weight partWeight μ = m) (ν : ℕ →₀ ℕ) :
    ∑ A ∈ diagramsOfSize m, expansionCoeff μ A * schurCoeff A ν = if μ = ν then 1 else 0 := by
  classical
  have h := powerSumBasis.linearCombination_repr (monomial μ (1 : ℚ))
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := diagramsOfSize m)
    (fun A hA => mem_diagramsOfSize.2
      ((powerSumBasis_repr_ne_zero (Finsupp.mem_support_iff.1 hA)).trans hμ))
    (fun A c => c • powerSumBasis A) (fun _ _ => zero_smul _ _)] at h
  have h' := congrArg (coeff ν) h
  rw [coeff_sum, coeff_monomial] at h'
  simpa [expansionCoeff, schurCoeff] using h'

/-- The cycle types of a size. -/
theorem mem_typesOfSize {m : ℕ} {μ : ℕ →₀ ℕ} :
    μ ∈ typesOfSize m ↔ Finsupp.weight partWeight μ = m := by
  classical
  rw [typesOfSize, mem_biUnion]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨A, hA, hμ⟩
    rw [weight_eq_card_of_coeff_ne_zero (mem_support_iff.1 hμ)]
    exact mem_diagramsOfSize.1 hA
  · by_contra hne
    push Not at hne
    have := sum_expansionCoeff_mul_schurCoeff h μ
    rw [if_pos rfl, sum_eq_zero fun A hA => ?_] at this
    · exact zero_ne_one this
    · rw [schurCoeff, notMem_support_iff.1 (hne A hA), mul_zero]

/-- A Schur function is the sum of the monomials with its coefficients. -/
theorem sum_schurCoeff_mul_expansionCoeff {m : ℕ} {A : YoungDiagram} (hA : A.card = m)
    (B : YoungDiagram) [Decidable (A = B)] :
    ∑ μ ∈ typesOfSize m, schurCoeff A μ * expansionCoeff μ B = if A = B then 1 else 0 := by
  classical
  have h : powerSumExpansion A =
      ∑ μ ∈ typesOfSize m, schurCoeff A μ • monomial μ (1 : ℚ) := by
    simp only [smul_monomial, smul_eq_mul, mul_one, schurCoeff]
    conv_lhs => rw [(powerSumExpansion A).as_sum]
    refine sum_subset (fun μ hμ => ?_) fun μ _ hμ => ?_
    · rw [mem_typesOfSize, weight_eq_card_of_coeff_ne_zero (mem_support_iff.1 hμ), hA]
    · rw [notMem_support_iff.1 hμ, map_zero]
  have h' := congrArg (fun p => powerSumBasis.repr p B) h
  rw [← powerSumBasis_apply, Module.Basis.repr_self, Finsupp.single_apply] at h'
  simpa [expansionCoeff, map_sum, Finsupp.finsetSum_apply] using h'.symm

variable {k : ℕ}

/-- The sizes of the tuples occurring in a monomial: the degree in each family. -/
def familyDegree (n : Fin k × ℕ →₀ ℕ) (i : Fin k) : ℕ :=
  Finsupp.weight partWeight (n.curry i)

/-- The tuples with given sizes. -/
def tuplesOfSize (N : Fin k → ℕ) : Finset (Fin k → YoungDiagram) :=
  Fintype.piFinset fun i => diagramsOfSize (N i)

/-- Membership among the tuples of given sizes. -/
@[simp]
theorem mem_tuplesOfSize {N : Fin k → ℕ} {A : Fin k → YoungDiagram} :
    A ∈ tuplesOfSize N ↔ ∀ i, (A i).card = N i := by
  simp [tuplesOfSize]

/-- A monomial is given by its parts in the families. -/
theorem equivFunOnFinite_symm_curry (n : Fin k × ℕ →₀ ℕ) :
    (Finsupp.equivFunOnFinite.symm fun i => n.curry i) = n.curry :=
  Finsupp.ext fun i => by simp

/-- The monomials with given degrees. -/
def monomialsOfSize (N : Fin k → ℕ) : Finset (Fin k × ℕ →₀ ℕ) :=
  (Fintype.piFinset fun i => typesOfSize (N i)).image fun t =>
    (Finsupp.equivFunOnFinite.symm t).uncurry

/-- Membership among the monomials of given degrees. -/
theorem mem_monomialsOfSize {N : Fin k → ℕ} {n : Fin k × ℕ →₀ ℕ} :
    n ∈ monomialsOfSize N ↔ familyDegree n = N := by
  simp only [monomialsOfSize, mem_image, Fintype.mem_piFinset, mem_typesOfSize]
  refine ⟨?_, fun h => ⟨fun i => n.curry i, congrFun h, ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩
    funext i
    rw [familyDegree, Finsupp.curry_uncurry]
    exact ht i
  · rw [equivFunOnFinite_symm_curry, Finsupp.uncurry_curry]

/-- The coefficient of a monomial in a product of Schur functions. -/
def tupleCoeff (A : Fin k → YoungDiagram) (n : Fin k × ℕ →₀ ℕ) : ℚ :=
  ∏ i, schurCoeff (A i) (n.curry i)

/-- The coefficient of a product of Schur functions in a monomial. -/
def tupleExpansion (n : Fin k × ℕ →₀ ℕ) (A : Fin k → YoungDiagram) : ℚ :=
  ∏ i, expansionCoeff (n.curry i) (A i)

/-- A monomial is the sum of the products of Schur functions with its coefficients. -/
theorem sum_expansion_mul_schurCoeff (n m : Fin k × ℕ →₀ ℕ) :
    ∑ A ∈ tuplesOfSize (familyDegree n), tupleExpansion n A * tupleCoeff A m =
      if n = m then 1 else 0 := by
  classical
  simp only [tupleExpansion, tupleCoeff, ← prod_mul_distrib, tuplesOfSize]
  rw [← prod_univ_sum (fun i => diagramsOfSize (familyDegree n i))
      (fun i A => expansionCoeff (n.curry i) A * schurCoeff A (m.curry i)),
    prod_congr rfl fun i _ =>
      sum_expansionCoeff_mul_schurCoeff (m := familyDegree n i) rfl (m.curry i)]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, n.curry i ≠ m.curry i := by
      by_contra hall
      push Not at hall
      exact h (by rw [← n.uncurry_curry, ← m.uncurry_curry, Finsupp.ext hall])
    exact prod_eq_zero (mem_univ i) (by rw [if_neg hi])

/-- A product of Schur functions is the sum of the monomials with its coefficients. -/
theorem sum_schurCoeff_mul_expansion (A B : Fin k → YoungDiagram) [Decidable (A = B)] :
    ∑ n ∈ monomialsOfSize (fun i => (A i).card), tupleCoeff A n * tupleExpansion n B =
      if A = B then 1 else 0 := by
  classical
  rw [monomialsOfSize, sum_image (fun t _ t' _ h => by
    simpa using congrArg (fun f : Fin k × ℕ →₀ ℕ => (f.curry : Fin k → ℕ →₀ ℕ)) h)]
  simp only [tupleExpansion, tupleCoeff, ← prod_mul_distrib, Finsupp.curry_uncurry,
    Finsupp.coe_equivFunOnFinite_symm]
  rw [← prod_univ_sum (fun i => typesOfSize (A i).card)
      (fun i t => schurCoeff (A i) t * expansionCoeff t (B i)),
    prod_congr rfl fun i _ => sum_schurCoeff_mul_expansionCoeff rfl (B i)]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, A i ≠ B i := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (by rw [if_neg hi])

/-- The specialisation by power sums factors through the expansion. -/
theorem specializePowerSum_eq_aeval {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ → K)
    (A : YoungDiagram) :
    specializePowerSum p (schur ℚ A) = aeval (fun m => p (m + 1)) (powerSumExpansion A) := by
  rw [powerSumExpansion, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun m => ?_
  rw [AlgHom.comp_apply, specializePowerSum, specializePowerSum, aeval_X, aeval_X,
    map_completeOfPowerSum]
  exact completeOfPowerSum_congr (fun j hj => by rw [aeval_X, Nat.sub_add_cancel hj]) _

/-- A product of Schur functions in the `d`-th powers has `d` times the sizes as degrees. -/
theorem eq_mul_card_of_coeff_schurProduct_ne_zero {d : ℕ} (hd : 0 < d)
    {A : Fin k → YoungDiagram} {n : Fin k × ℕ →₀ ℕ} (h : (schurProduct d A).coeff n ≠ 0)
    (i : Fin k) : familyDegree n i = d * (A i).card := by
  classical
  set v : Fin k × ℕ → ℕ := fun p => if p.1 = i then p.2 + 1 else 0 with hv
  have hw : Finsupp.weight v n = familyDegree n i := by
    rw [familyDegree, Finsupp.weight_apply, Finsupp.weight_apply,
      ← Finsupp.sum_curry_index n (fun a b c => c • v (a, b)), Finsupp.sum_fintype _ _ (by simp),
      sum_eq_single i]
    · simp [hv, partWeight]
    · intro j _ hj
      simp [hv, hj]
    · simp
  have hfac : ∀ j, IsWeightedHomogeneous v
      (specializePowerSum (fun m => (X (j, d * m - 1) : MvPolynomial (Fin k × ℕ) AQField))
        (schur ℚ (A j))) (if j = i then d * (A j).card else 0) := fun j => by
    rw [specializePowerSum_eq_aeval]
    refine isWeightedHomogeneous_aeval
      (w := fun m => if j = i then d * partWeight m else 0) (fun m => ?_) ?_
    · have hX := isWeightedHomogeneous_X AQField v (j, d * (m + 1) - 1)
      rw [hv] at hX ⊢
      simp only at hX
      convert hX using 1
      split_ifs
      · have : 0 < d * (m + 1) := Nat.mul_pos hd m.succ_pos
        simp only [partWeight]
        omega
      · rfl
    · intro e he
      have he' := isWeightedHomogeneous_powerSumExpansion (A j) he
      rw [Finsupp.weight_apply, Finsupp.sum] at he' ⊢
      split_ifs
      · rw [← he', mul_sum]
        exact sum_congr rfl fun m _ => by simp only [smul_eq_mul]; ring
      · simp
  have := IsWeightedHomogeneous.prod univ _ _ (fun j _ => hfac j) h
  rw [hw] at this
  simpa using this

/-- The coefficient of a product of polynomials in separate families of variables. -/
theorem coeff_prod_rename {R : Type*} [CommSemiring R] (p : Fin k → MvPolynomial ℕ R)
    (n : Fin k × ℕ →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (p i)).coeff n = ∏ i, (p i).coeff (n.curry i) := by
  classical
  have hexp : ∀ i, rename (Prod.mk i) (p i) =
      ∑ t ∈ (p i).support, monomial (t.mapDomain (Prod.mk i)) ((p i).coeff t) := fun i => by
    conv_lhs => rw [(p i).as_sum]
    rw [map_sum]
    exact sum_congr rfl fun t _ => rename_monomial _ _ _
  have hun : ∀ t : Fin k → ℕ →₀ ℕ, ∑ i, (t i).mapDomain (Prod.mk i) =
      (Finsupp.equivFunOnFinite.symm t).uncurry := fun t => by
    ext ⟨j, m⟩
    rw [Finsupp.finsetSum_apply, Finsupp.uncurry_apply_pair, Finsupp.coe_equivFunOnFinite_symm,
      sum_eq_single j]
    · rw [Finsupp.mapDomain_apply fun a b hab => (Prod.ext_iff.1 hab).2]
    · intro b _ hb
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨a, ha⟩
      exact hb (Prod.ext_iff.1 ha).1
    · simp
  have hmon : ∀ (t : Fin k → ℕ →₀ ℕ),
      ∏ i, monomial ((t i).mapDomain (Prod.mk i)) ((p i).coeff (t i)) =
        monomial (∑ i, (t i).mapDomain (Prod.mk i)) (∏ i, (p i).coeff (t i)) := fun t => by
    induction (univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, ih, sum_insert ha, prod_insert ha, monomial_mul]
  rw [prod_congr rfl fun i _ => hexp i, prod_univ_sum, coeff_sum,
    sum_congr rfl fun t _ => by rw [hmon t, coeff_monomial, hun]]
  rw [sum_eq_single fun i => n.curry i]
  · rw [if_pos (by rw [equivFunOnFinite_symm_curry, Finsupp.uncurry_curry])]
  · intro t _ ht
    rw [if_neg]
    intro e
    exact ht (by rw [← e, Finsupp.curry_uncurry, Finsupp.coe_equivFunOnFinite_symm])
  · intro hn
    rw [Fintype.mem_piFinset] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (notMem_support_iff.1 hi)]
    simp

/-- The coefficient of a product of Schur functions. -/
theorem coeff_schurProduct_one (A : Fin k → YoungDiagram) (n : Fin k × ℕ →₀ ℕ) :
    (schurProduct 1 A).coeff n = algebraMap ℚ AQField (tupleCoeff A n) := by
  have hfac : ∀ i, specializePowerSum
      (fun m => (X (i, 1 * m - 1) : MvPolynomial (Fin k × ℕ) AQField)) (schur ℚ (A i)) =
      rename (Prod.mk i) (map (algebraMap ℚ AQField) (powerSumExpansion (A i))) := fun i => by
    rw [specializePowerSum_eq_aeval]
    simp only [one_mul, Nat.add_sub_cancel]
    generalize powerSumExpansion (A i) = q
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a m ha => simp [ha]
  rw [schurProduct, prod_congr rfl fun i _ => hfac i, coeff_prod_rename, tupleCoeff, map_prod]
  exact prod_congr rfl fun i _ => coeff_map _ _ _

/-- The sum over all tuples of a coefficient of the generating series. -/
theorem partitionFunction_apply (W : (Fin k → YoungDiagram) → AQField) (n : Fin k × ℕ →₀ ℕ) :
    partitionFunction W n = ∑ A ∈ tuplesOfSize (familyDegree n),
      W A * algebraMap ℚ AQField (tupleCoeff A n) := by
  rw [partitionFunction, finsum_eq_sum_of_support_subset _ (s := tuplesOfSize (familyDegree n))]
  · exact sum_congr rfl fun A _ => by rw [coeff_schurProduct_one]
  · intro A hA
    simp only [Finset.mem_coe, mem_tuplesOfSize]
    intro i
    rw [eq_mul_card_of_coeff_schurProduct_ne_zero one_pos (right_ne_zero_of_mul hA) i, one_mul]

/-- The terms of the plethystic sum from the powers `d ≥ 2`. -/
def plethysticRest (f : (Fin k → YoungDiagram) → AQField) (n : Fin k × ℕ →₀ ℕ) : AQField :=
  ∑ d ∈ Icc 2 (∑ i, familyDegree n i), ∑ A ∈ tuplesOfSize fun i => familyDegree n i / d,
    (d : AQField)⁻¹ * AQField.adams d (f A) * (schurProduct d A).coeff n

/-- The coefficients of the plethystic sum. -/
theorem plethysticSum_apply {f : (Fin k → YoungDiagram) → AQField} (hf : f (fun _ => ⊥) = 0)
    (n : Fin k × ℕ →₀ ℕ) :
    plethysticSum f n = ∑ A ∈ tuplesOfSize (familyDegree n),
      f A * algebraMap ℚ AQField (tupleCoeff A n) + plethysticRest f n := by
  classical
  set T : ℕ → AQField := fun d => ∑ A ∈ tuplesOfSize fun i => familyDegree n i / d,
    (d : AQField)⁻¹ * AQField.adams d (f A) * (schurProduct d A).coeff n with hT
  have hinner : ∀ d : ℕ, (∑ᶠ A : Fin k → YoungDiagram, if d = 0 then 0 else
      (d : AQField)⁻¹ * AQField.adams d (f A) * (schurProduct d A).coeff n) = T d := fun d => by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [hT]
    simp only [if_neg hd]
    rw [finsum_eq_sum_of_support_subset _ (s := tuplesOfSize fun i => familyDegree n i / d)]
    intro A hA
    simp only [Finset.mem_coe, mem_tuplesOfSize]
    intro i
    rw [eq_mul_card_of_coeff_schurProduct_ne_zero (Nat.pos_of_ne_zero hd)
      (right_ne_zero_of_mul hA) i, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
  have hzero : ∀ d, d ≠ 1 → d ∉ Icc 2 (∑ i, familyDegree n i) → T d = 0 := by
    intro d hd1 hd
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [hT]
    refine sum_eq_zero fun A hA => ?_
    rw [mem_tuplesOfSize] at hA
    rw [mem_Icc] at hd
    have hA0 : A = fun _ => ⊥ := funext fun i => by
      refine card_eq_zero_iff.1 ?_
      rw [hA i, Nat.div_eq_of_lt]
      have := single_le_sum (fun j _ => Nat.zero_le (familyDegree n j)) (mem_univ i)
      omega
    rw [hA0, hf, map_zero, mul_zero, zero_mul]
  rw [plethysticSum, finsum_congr hinner,
    finsum_eq_sum_of_support_subset T (s := insert 1 (Icc 2 (∑ i, familyDegree n i)))]
  · rw [sum_insert (by simp), plethysticRest, hT]
    congr 1
    simp [QuiverSeries.adams_one, coeff_schurProduct_one]
  · intro d hd
    by_contra h
    simp only [coe_insert, Set.mem_insert_iff, Finset.mem_coe, not_or] at h
    exact hd (hzero d h.1 h.2)

end LMOV

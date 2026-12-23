import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Links.Proofs.Cluster.ExchangeBinomial

/-!
# The exchange pattern of a Y-seed

Every labelled Y-seed `(y, B)` with finitely many labels is the initial one of a normalized exchange
pattern: the Y-seeds at the other vertices of the tree are its mutations, and the monomials of the
pattern are `y_j / (y_j ⊕ 1) ∏ x_i ^ [b_ij]₊`. In particular every exchange binomial of a seed is an
exchange polynomial of a pattern.

## Main definition

* `Published.Links.LaurentSeed.pattern`: the exchange pattern of a Y-seed.

## Main results

* `Published.Links.LaurentSeed.pattern_coeff_div`, `pattern_exchangeMatrix`: the coefficients and
  the exchange matrices of the pattern are those of the mutated Y-seeds.
* `Published.Links.LaurentSeed.toLaurent_pattern`: the exchange binomials of a seed are the exchange
  polynomials of its pattern.
-/

namespace Published.Links.LaurentSeed

open ClusterAlgebra _root_.Cluster Published.Cluster

variable {P I : Type*} [CoefficientSemifield P] [DecidableEq I]

/-- Y-seed mutation is an involution. -/
theorem mutate_mutate (Y : YSeed P I) (k : I) : (Y.mutate k).mutate k = Y := by
  refine YSeed.ext (funext fun j => ?_) (matrixMutation_matrixMutation id Y.B k)
  have hrow : (Y.mutate k).B k j = -Y.B k j := by simp [YSeed.mutate, matrixMutation]
  have hself : (Y.mutate k).y k = (Y.y k)⁻¹ := by simp [YSeed.mutate]
  change (if j = k then ((Y.mutate k).y k)⁻¹ else (Y.mutate k).y j *
    (Y.mutate k).y k ^ max ((Y.mutate k).B k j) 0 *
    ((Y.mutate k).y k + 1) ^ (-(Y.mutate k).B k j)) = Y.y j
  by_cases hj : j = k
  · subst hj
    simp [hself]
  · rw [if_neg hj, hself, hrow, SemifieldSeed.inv_add_one, neg_neg, mul_zpow, inv_zpow, inv_zpow]
    simp only [YSeed.mutate, if_neg hj]
    have : max (Y.B k j) 0 = max (-Y.B k j) 0 + Y.B k j := by omega
    rw [this, zpow_add, zpow_neg]
    simp [mul_comm, mul_left_comm, mul_assoc]

/-- The two ends of an edge of the tree. -/
theorem step_step (i : I) (t : RegularTree I) : (t.step i).step i = t := by
  apply Subtype.ext
  obtain ⟨_ | ⟨j, _ | ⟨k, w⟩⟩, h⟩ := t
  · simp [RegularTree.step]
  · by_cases hj : j = i <;> simp [RegularTree.step, hj]
  · by_cases hj : j = i
    · have hk : k ≠ i := fun e => (List.isChain_cons_cons.1 h).1 (hj.trans e.symm)
      simp [RegularTree.step, hj, hk]
    · simp [RegularTree.step, hj]

/-- The Y-seed at a vertex of the tree, when `Y` is the one at the root. -/
def seedAt (Y : YSeed P I) (t : RegularTree I) : YSeed P I :=
  t.1.foldr (fun k Z => Z.mutate k) Y

/-- The Y-seeds at the two ends of an edge are mutations of each other. -/
theorem seedAt_step (Y : YSeed P I) (t : RegularTree I) (k : I) :
    seedAt Y (t.step k) = (seedAt Y t).mutate k := by
  obtain ⟨_ | ⟨j, w⟩, h⟩ := t
  · rfl
  · by_cases hj : j = k
    · subst hj
      simp [RegularTree.step, seedAt, mutate_mutate]
    · simp [RegularTree.step, seedAt, hj]

omit [DecidableEq I] in
/-- A skew-symmetrizable matrix has zero diagonal. -/
theorem B_self (Y : YSeed P I) (k : I) : Y.B k k = 0 := by
  obtain ⟨d, hd, h⟩ := Y.skewSymmetrizable
  exact (mul_eq_zero.1 (by linarith [h k k] : d k * Y.B k k = 0)).resolve_left (hd k).ne'

omit [DecidableEq I] in
/-- Opposite entries of a skew-symmetrizable matrix have opposite signs. -/
theorem B_pos_iff (Y : YSeed P I) (i j : I) : 0 < Y.B i j ↔ Y.B j i < 0 := by
  obtain ⟨d, hd, h⟩ := Y.skewSymmetrizable
  have h1 := h i j
  have hi := hd i
  have hj := hd j
  constructor
  · intro hb
    have : 0 < d i * Y.B i j := mul_pos hi hb
    exact neg_of_mul_neg_right (by linarith : d j * Y.B j i < 0) hj.le
  · intro hb
    have : d j * Y.B j i < 0 := mul_neg_of_pos_of_neg hj hb
    exact pos_of_mul_pos_right (by linarith : 0 < d i * Y.B i j) hi.le

/-- The coefficients and exponents of a mutation in a multiplicative form: passing to the mutation
at `j` is a substitution for the variable `x_j`. -/
theorem prod_mutate {G : Type*} [CommGroup G] [Fintype I] (x : I → G) (b b' e : I → ℤ) (j : I)
    (he : ∀ l, l ≠ j → b' l = b l + e l * b j) (hj : b' j = -b j) (ej : e j = 0) (q : G) :
    q ^ b j * ∏ l, x l ^ b' l =
      ∏ l, Function.update x j (q * (∏ l, x l ^ e l) / x j) l ^ b l := by
  have hsplit : ∀ f : I → G, ∏ l, f l = f j * ∏ l ∈ Finset.univ.erase j, f l := fun f =>
    (Finset.mul_prod_erase _ f (Finset.mem_univ j)).symm
  have h1 : ∏ l ∈ Finset.univ.erase j, x l ^ b' l =
      (∏ l ∈ Finset.univ.erase j, x l ^ b l) * (∏ l ∈ Finset.univ.erase j, x l ^ e l) ^ b j := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l hl => by
      rw [he l (Finset.ne_of_mem_erase hl), zpow_add, zpow_mul]
  have h2 : ∀ u : G, ∏ l ∈ Finset.univ.erase j, Function.update x j u l ^ b l =
      ∏ l ∈ Finset.univ.erase j, x l ^ b l := fun u =>
    Finset.prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hsplit, hsplit fun l => Function.update x j _ l ^ b l, h1, h2, hsplit fun l => x l ^ e l,
    Function.update_self, ej, hj, zpow_zero, one_mul, div_zpow, mul_zpow, zpow_neg, div_eq_mul_inv]
  simp only [mul_comm, mul_left_comm]

variable [Fintype I]

/-- The monomial `p_j ∏ x_i ^ [b_ij]₊` of a Y-seed at the label `j`, where
`p_j = y_j / (y_j ⊕ 1)`. -/
noncomputable def monomialAt (Y : YSeed P I) (j : I) : ExchangeMonomial P I where
  coeff := Y.y j * (Y.y j + 1)⁻¹
  exp := Finsupp.equivFunOnFinite.symm fun i => (Y.B i j).toNat

/-- The coefficient of the monomial at the other end of the edge. -/
theorem monomialAt_mutate_coeff (Y : YSeed P I) (j : I) :
    (monomialAt (Y.mutate j) j).coeff = (Y.y j + 1)⁻¹ := by
  have h : (Y.mutate j).y j = (Y.y j)⁻¹ := by simp [YSeed.mutate]
  rw [monomialAt, h, SemifieldSeed.inv_add_one, mul_inv_rev, inv_inv, inv_mul_cancel_left]

/-- The exponents of the monomial at the other end of the edge. -/
theorem monomialAt_mutate_exp (Y : YSeed P I) (i j : I) :
    (monomialAt (Y.mutate j) j).exp i = (-Y.B i j).toNat := by
  have h : (Y.mutate j).B i j = -Y.B i j := by simp [YSeed.mutate, matrixMutation]
  simp [monomialAt, h]

section Field

variable {K : Type*} [Field K] [Algebra (MonoidAlgebra ℤ P) K]

omit [DecidableEq I] in
/-- The value of a monomial. -/
theorem aeval_toMvPolynomial (z : I → K) (M : ExchangeMonomial P I) :
    MvPolynomial.aeval z M.toMvPolynomial = SemifieldSeed.coeff M.coeff * ∏ l, z l ^ M.exp l := by
  rw [ExchangeMonomial.toMvPolynomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp)]
  rfl

/-- The value of a monomial does not depend on a variable that does not occur. -/
theorem aeval_update_of_exp_eq_zero (z : I → K) (M : ExchangeMonomial P I) {i : I}
    (h : M.exp i = 0) (w : K) : MvPolynomial.aeval (Function.update z i w) M.toMvPolynomial =
      MvPolynomial.aeval z M.toMvPolynomial := by
  rw [aeval_toMvPolynomial, aeval_toMvPolynomial]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l = i
  · rw [hl, h, pow_zero, pow_zero]
  · rw [Function.update_of_ne hl]

/-- A monomial vanishes where one of its variables does. -/
theorem aeval_update_zero (z : I → K) (M : ExchangeMonomial P I) {i : I}
    (h : M.exp i ≠ 0) : MvPolynomial.aeval (Function.update z i 0) M.toMvPolynomial = 0 := by
  rw [aeval_toMvPolynomial, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  rw [Function.update_self, zero_pow h]

omit [DecidableEq I] in
/-- The value of a monomial at non-zero elements. -/
theorem aeval_units (z : I → Kˣ) (M : ExchangeMonomial P I) :
    MvPolynomial.aeval (fun l => (z l : K)) M.toMvPolynomial =
      ((MonoidHom.toHomUnits SemifieldSeed.coeff M.coeff * ∏ l, z l ^ M.exp l : Kˣ) : K) := by
  rw [aeval_toMvPolynomial, Units.val_mul, Units.coe_prod]
  rfl

/-- The ratio of the two monomials on an edge is `y_j ∏ x_i ^ b_ij`. -/
theorem aeval_div (z : I → Kˣ) (Y : YSeed P I) (j : I) :
    MvPolynomial.aeval (fun l => (z l : K)) (monomialAt Y j).toMvPolynomial /
      MvPolynomial.aeval (fun l => (z l : K)) (monomialAt (Y.mutate j) j).toMvPolynomial =
        ((MonoidHom.toHomUnits SemifieldSeed.coeff (Y.y j) * ∏ l, z l ^ Y.B l j : Kˣ) : K) := by
  rw [aeval_units, aeval_units, ← Units.val_div_eq_div_val, monomialAt_mutate_coeff]
  congr 1
  simp only [monomialAt_mutate_exp]
  rw [mul_div_mul_comm, ← map_div, ← Finset.prod_div_distrib]
  congr 1
  · simp [monomialAt]
  · refine Finset.prod_congr rfl fun l _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, div_eq_mul_inv, ← zpow_sub]
    congr 1
    simp only [monomialAt, Finsupp.equivFunOnFinite_symm_apply_apply]
    omega

end Field

/-- The coefficient `y'_i` and the column `i` of the mutation at `j ≠ i` come from one of the two
monomials on the edge `j`, the one that is left when `x_i` is set to zero. -/
theorem exists_mutate_eq (Z : YSeed P I) {i j : I} (hij : i ≠ j) (K : Type*) [Field K]
    [Algebra (MonoidAlgebra ℤ P) K] (x : I → K) : ∃ (q : P) (e : I → ℕ), e j = 0 ∧
      (Z.mutate j).y i = Z.y i * q ^ Z.B j i ∧
      (∀ l, l ≠ j → (Z.mutate j).B l i = Z.B l i + e l * Z.B j i) ∧
      (Z.B j i ≠ 0 → MvPolynomial.aeval (Function.update x i 0)
        ((monomialAt Z j).toMvPolynomial + (monomialAt (Z.mutate j) j).toMvPolynomial) =
          SemifieldSeed.coeff q * ∏ l, x l ^ e l) := by
  have hB : ∀ l, l ≠ j → (Z.mutate j).B l i =
      Z.B l i + max (Z.B l j) 0 * Z.B j i + Z.B l j * max (-Z.B j i) 0 := fun l hl =>
    matrixMutation_of_ne id Z.B j l i hl hij
  have hy : (Z.mutate j).y i = Z.y i * Z.y j ^ max (Z.B j i) 0 * (Z.y j + 1) ^ (-Z.B j i) :=
    if_neg hij
  by_cases hb : 0 < Z.B j i
  · have hb' := (B_pos_iff Z j i).1 hb
    refine ⟨Z.y j * (Z.y j + 1)⁻¹, fun l => (Z.B l j).toNat, by simp [B_self], ?_, fun l hl => ?_,
      fun _ => ?_⟩
    · rw [hy, max_eq_left hb.le, mul_zpow, inv_zpow, zpow_neg, mul_assoc]
    · rw [hB l hl, max_eq_right (by omega : -Z.B j i ≤ 0), mul_zero, add_zero, Int.toNat_eq_max]
    · rw [map_add, aeval_update_zero _ (monomialAt (Z.mutate j) j), add_zero,
        aeval_update_of_exp_eq_zero, aeval_toMvPolynomial]
      · rfl
      · simp only [monomialAt, Finsupp.equivFunOnFinite_symm_apply_apply]
        omega
      · rw [monomialAt_mutate_exp]
        omega
  · refine ⟨(Z.y j + 1)⁻¹, fun l => (-Z.B l j).toNat, by simp [B_self], ?_, fun l hl => ?_,
      fun h0 => ?_⟩
    · rw [hy, max_eq_right (not_lt.1 hb), inv_zpow, zpow_neg, zpow_zero, mul_one]
    · rw [hB l hl, max_eq_left (by omega : 0 ≤ -Z.B j i), Int.toNat_eq_max]
      have : max (Z.B l j) 0 = max (-Z.B l j) 0 + Z.B l j := by omega
      rw [this]
      ring
    · have hb' := (B_pos_iff Z i j).2 (by omega)
      rw [map_add, aeval_update_zero _ (monomialAt Z j), zero_add,
        aeval_update_of_exp_eq_zero, aeval_toMvPolynomial, monomialAt_mutate_coeff]
      · simp only [monomialAt_mutate_exp]
      · rw [monomialAt_mutate_exp]
        omega
      · simp only [monomialAt, Finsupp.equivFunOnFinite_symm_apply_apply]
        omega

/-- The condition on three consecutive edges `i`, `j`, `i` of an exchange pattern. -/
theorem aeval_div_mutate (Z : YSeed P I) {i j : I} (hij : i ≠ j) {K : Type*} [Field K]
    [Algebra (MonoidAlgebra ℤ P) K] (x : I → K) (hx : ∀ l, x l ≠ 0) (w : K)
    (hw : w = MvPolynomial.aeval (Function.update x i 0)
      ((monomialAt Z j).toMvPolynomial + (monomialAt (Z.mutate j) j).toMvPolynomial) / x j) :
    MvPolynomial.aeval x (monomialAt (Z.mutate j) i).toMvPolynomial /
      MvPolynomial.aeval x (monomialAt ((Z.mutate j).mutate i) i).toMvPolynomial =
    MvPolynomial.aeval (Function.update x j w) (monomialAt Z i).toMvPolynomial /
      MvPolynomial.aeval (Function.update x j w) (monomialAt (Z.mutate i) i).toMvPolynomial := by
  let u : I → Kˣ := fun l => Units.mk0 (x l) (hx l)
  obtain ⟨q, e, ej, hy, hB, hM⟩ := exists_mutate_eq Z hij K x
  let c : P →* Kˣ := MonoidHom.toHomUnits SemifieldSeed.coeff
  let v : Kˣ := c q * (∏ l, u l ^ (e l : ℤ)) / u j
  have hσ : ∀ M : ExchangeMonomial P I, (Z.B j i = 0 → M.exp j = 0) →
      MvPolynomial.aeval (Function.update x j w) M.toMvPolynomial =
        MvPolynomial.aeval (fun l => (Function.update u j v l : K)) M.toMvPolynomial := by
    intro M hMj
    have hu : (fun l => (Function.update u j v l : K)) = Function.update x j (v : K) := by
      funext l
      by_cases hl : l = j
      · subst hl
        simp
      · simp [hl, u]
    rw [hu]
    by_cases hb : Z.B j i = 0
    · rw [aeval_update_of_exp_eq_zero _ _ (hMj hb), aeval_update_of_exp_eq_zero _ _ (hMj hb)]
    · have : w = v := by
        rw [hw, hM hb]
        simp [v, u, c]
      rw [this]
  rw [hσ _ fun h => by simp [monomialAt, h], hσ _ fun h => by simp [monomialAt_mutate_exp, h],
    aeval_div]
  refine (aeval_div u (Z.mutate j) i).trans (congrArg Units.val ?_)
  rw [hy, map_mul, map_zpow, mul_assoc]
  congr 1
  exact prod_mutate u (fun l => Z.B l i) (fun l => (Z.mutate j).B l i) (fun l => e l) j hB
    (by simp [YSeed.mutate, matrixMutation]) (by simp [ej]) _

attribute [local instance] CoefficientSemifield.isDomain_groupRing

/-- The **exchange pattern** of a Y-seed: at every vertex the monomials of the mutated Y-seed. -/
noncomputable def pattern (Y : YSeed P I) : ExchangePattern P I where
  mono t j := monomialAt (seedAt Y t) j
  exp_self t j := by simp [monomialAt, B_self]
  exp_step t j i h := by
    rw [seedAt_step, monomialAt_mutate_exp]
    simp only [monomialAt, Finsupp.equivFunOnFinite_symm_apply_apply] at h
    omega
  exp_iff t i j := by
    have h := B_pos_iff (seedAt Y t) j i
    have h' : ((seedAt Y t).mutate i).B i j = -(seedAt Y t).B i j := by
      simp [YSeed.mutate, matrixMutation]
    rw [seedAt_step]
    simp only [monomialAt, Finsupp.equivFunOnFinite_symm_apply_apply, h']
    omega
  ratio t₁ i j hij := by
    have h1 : seedAt Y t₁ = (seedAt Y (t₁.step i)).mutate i := by
      rw [← seedAt_step, step_step]
    dsimp only
    rw [h1, seedAt_step Y _ i, seedAt_step Y _ j]
    exact aeval_div_mutate _ hij _ (fun l => (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (MvPolynomial.X_ne_zero l)) _ rfl

/-- The exchange pattern of a Y-seed is normalized. -/
theorem pattern_isNormalized (Y : YSeed P I) : (pattern Y).IsNormalized := by
  intro t j
  change (monomialAt (seedAt Y t) j).coeff + (monomialAt (seedAt Y (t.step j)) j).coeff = 1
  rw [seedAt_step, monomialAt_mutate_coeff]
  set p := (seedAt Y t).y j
  change p * (p + 1)⁻¹ + (p + 1)⁻¹ = 1
  have h := CoefficientSemifield.add_mul p 1 (p + 1)⁻¹
  rw [one_mul, mul_inv_cancel] at h
  exact h.symm

/-- The ratios of the coefficients of the pattern are the coefficients of the mutated Y-seeds. -/
theorem pattern_coeff_div (Y : YSeed P I) (t : RegularTree I) (k : I) :
    ((pattern Y).mono t k).coeff / ((pattern Y).mono (t.step k) k).coeff = (seedAt Y t).y k := by
  change (monomialAt (seedAt Y t) k).coeff / (monomialAt (seedAt Y (t.step k)) k).coeff = _
  rw [seedAt_step, monomialAt_mutate_coeff, monomialAt, mul_div_cancel_right]

/-- The exchange matrices of the pattern are those of the mutated Y-seeds. -/
theorem pattern_exchangeMatrix (Y : YSeed P I) (t : RegularTree I) :
    (pattern Y).exchangeMatrix t = (seedAt Y t).B := by
  ext i k
  change ((monomialAt (seedAt Y t) k).exp i : ℤ) - (monomialAt (seedAt Y (t.step k)) k).exp i = _
  rw [seedAt_step, monomialAt_mutate_exp]
  simp only [monomialAt, Finsupp.equivFunOnFinite_symm_apply_apply]
  omega

section Data

open _root_.Cluster.LaurentPhenomenon

attribute [local instance] prodSemifield

/-- The exchange binomial `Cluster.LaurentPhenomenon.binom` of the data of a seed is the exchange
polynomial `ClusterAlgebra.ExchangePattern.exchangePolynomial` of their pattern at the root. -/
theorem toLaurent_pattern {m A : Type*} [DecidableEq m] [CommRing A] (R : CoeffRule P A)
    (hR : ∀ p, R.h p = p + 1) (D : {D : Data I m P // (exchangeMatrix D).IsSkewSymmetrizable})
    (k : I) :
    toLaurent R.ψ ((pattern (dataEquiv D)).exchangePolynomial RegularTree.root k) =
      binom R (D.1.y k) (D.1.col k) := by
  rw [toLaurent_exchangePolynomial R hR _ (pattern_isNormalized _)]
  have h := pattern_coeff_div (dataEquiv D) RegularTree.root k
  have h1 : ((pattern (dataEquiv D)).mono RegularTree.root k).coeff.1 /
      ((pattern (dataEquiv D)).mono (RegularTree.root.step k) k).coeff.1 = D.1.y k :=
    congrArg Prod.fst h
  rw [h1, pattern_exchangeMatrix]
  congr 1
  funext l
  rcases l with i | l
  · rfl
  · exact congrArg Tropical.untrop (congrFun (congrArg Prod.snd h) l)

end Data

end Published.Links.LaurentSeed
